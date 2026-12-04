"""Check real input files and verified Lean bytes for reviewed generators."""
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch


TARGETS = {
    'pascal-native-divisibility': 'PrimeFactors.Generated.NativeDivisibility.common_native_divisor',
    'pascal-opposite-endings': 'PrimeFactors.Generated.opposite_endings',
    'transposed-blocks': 'PrimeFactors.Generated.factorization',
    'certified_control': 'PrimeFactors.Generated.control_checks',
    'full_width_totient_divisor': 'PrimeFactors.FullWidthTotientDivisor.checked_results',
    'rectangular_winner_receipt': 'PrimeFactors.RectangularWinners.checked',
    'trace_population_receipt': 'PrimeFactors.Generated.TracePopulation.counts',
    'intermediate_menu_receipt': 'PrimeFactors.GeneratedIntermediateMenu.checked',
    'intermediate_private_shift_receipt': 'PrimeFactors.Generated.PrivateShiftWindow.checked',
}


def capture_drivers(root, commands):
    """Run the exact entrypoints on copies. Intercept only the final call to Lean."""
    sys.path.insert(0, str(root))
    from scripts import factor
    reads = set()
    renames = []
    result = {}

    def record_io(event, args):
        if event == 'os.rename':
            source, destination = (Path(value).absolute() for value in args[:2])
            if source.is_relative_to(root/'build/site/proofs'):
                renames.append((source, destination))
            return
        if event != 'open' or not isinstance(args[0], str):
            return
        path = Path(args[0]).absolute()
        if path.is_relative_to(root):
            relative = path.relative_to(root)
            if relative.parts[0] in ('research', 'benchmarks'):
                reads.add(relative.as_posix())

    sys.addaudithook(record_io)
    for name, command in commands.items():
        reads.clear()
        renames.clear()
        verified = {}
        checked_digests = {}
        def capture(path, theorem='PrimeFactors.Generated.factorization'):
            relative = path.relative_to(root).as_posix()
            if relative in verified:
                raise AssertionError(f'repeated proof {path}')
            verified[relative] = theorem
            checked_digests[relative] = sha256(path.read_bytes()).hexdigest()
        with patch.object(factor, 'verify_file', capture), redirect_stdout(StringIO()):
            sys.argv = [name, *command[3:]]
            runpy.run_module(command[2], run_name='__main__')
        if name in ('pascal-native-divisibility', 'pascal-opposite-endings'):
            [relative] = verified
            source = root/relative
            public = root/'build/site/proofs'/source.name
            if (source.parent.parent != public.parent or renames != [(source, public)]
                    or source.exists() or sha256(public.read_bytes()).hexdigest() != checked_digests[relative]):
                raise AssertionError(f'{name} did not publish the exact kernel-checked temporary file')
            verified = {public.relative_to(root).as_posix(): verified[relative]}
        result[name] = dict(reads=sorted(reads), checked=verified)
    print(json.dumps(result))


class ReviewedPopulationReceipts(unittest.TestCase):
    def test_exact_fixtures_imports_and_proof_bytes(self):
        from scripts import verify_checks as v
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            inputs = v.Inputs(v.ROOT)
            reviews = {}
            for check in v.CHECKS:
                if check.name not in TARGETS:
                    continue
                recipe = v.REVIEWED_GENERATORS.get(check)
                if not recipe:
                    continue
                try:
                    sources = v.local_imports(v.ROOT, v.ROOT/(check.command[2].replace('.', '/')+'.py'))
                except v.UntrackedProcess:
                    continue  # This driver now requires a full replay.
                if sources is None:
                    continue
                data = [v.ROOT/name for name in check.data]
                if (dict(inputs.entries(data)) != recipe['fixtures'] or
                        v.digest(v.canonical(inputs.entries(sources))) != recipe['driver_sha256']):
                    continue  # Intentional fixture/driver changes replay without a narrow record.
                reviews[check] = recipe
                for path in [*sources, *data]:
                    destination = root/path.relative_to(v.ROOT)
                    destination.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(path, destination)
            if not reviews:
                self.skipTest('the reviewed input versions have all changed')
            commands = {c.name: c.command for c in reviews}
            worker = subprocess.run([sys.executable, '-I', '-B', str(Path(__file__).resolve()),
                                     '--capture', str(root), json.dumps(commands)],
                                    check=True, capture_output=True, text=True, cwd=root)
            report = json.loads(worker.stdout)
            self.assertEqual(set(report), set(commands))
            for check, recipe in reviews.items():
                with self.subTest(name=check.name):
                    observed = report[check.name]
                    self.assertEqual(observed['reads'], sorted(check.data))
                    if check.name == 'full_width_totient_divisor':
                        proof = 'build/FullWidthTotientDivisor.lean'
                        self.assertEqual(observed['checked'], {proof: TARGETS[check.name]})
                        self.assertEqual(recipe['output_sha256'], {})
                        imports = v.benchmark_state.project_imports((root/proof).read_text())
                        self.assertEqual(imports, set(recipe['roots']))
                        continue
                    if check.name == 'certified_control':
                        [certificate] = recipe['roots']
                        self.assertEqual(observed['checked'], {certificate: TARGETS[check.name]})
                        self.assertEqual(v.digest((root/certificate).read_bytes()), recipe['fixtures'][certificate])
                        continue
                    self.assertEqual(observed['checked'],
                                     {f'build/site/proofs/{name}': TARGETS[check.name] for name in check.outputs})
                    roots = set()
                    for name in check.outputs:
                        data = (root/'build/site/proofs'/name).read_bytes()
                        self.assertEqual(v.digest(data), recipe['output_sha256'][name])
                        roots.update(v.benchmark_state.project_imports(data.decode()))
                    self.assertEqual(roots, set(recipe['roots']))
                    if check.name == 'intermediate_private_shift_receipt':
                        for name in roots:
                            lean = root/name
                            lean.parent.mkdir(parents=True, exist_ok=True)
                            lean.write_text('example : True := trivial\n')
                        self.check_stale_witness(v, root, check)

    def check_stale_witness(self, v, root, check):
        # A previously successful record and its restored output can both still
        # exist when a witness changes. The command must get a clean output dir.
        proofs = root/'build/site/proofs'
        cache = root/'state'
        original = {name: (proofs/name).read_bytes() for name in check.outputs}
        def publish(*args, **kwargs):
            for name, data in original.items():
                (proofs/name).write_bytes(data)
        def reject(*args, **kwargs):
            self.assertTrue(all(not (proofs/name).exists() for name in check.outputs))
            raise subprocess.CalledProcessError(1, check.command)
        self.assertEqual(v.run(check, v.Inputs(root), 'review', cache, publish), 'ran')
        (root/'benchmarks/unrelated-control.json').write_text('{}')
        self.assertEqual(v.run(check, v.Inputs(root), 'review', cache, reject), 'reused')
        witness = root/check.data[0]
        data = witness.read_bytes()
        try:
            witness.write_text('{"different_witness":true}')
            with redirect_stdout(StringIO()), self.assertRaises(subprocess.CalledProcessError):
                v.run(check, v.Inputs(root), 'review', cache, reject)
        finally:
            witness.write_bytes(data)


if __name__ == '__main__' and sys.argv[1:2] == ['--capture']:
    capture_drivers(Path(sys.argv[2]), json.loads(sys.argv[3]))
