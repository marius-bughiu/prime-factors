from contextlib import redirect_stdout
from dataclasses import replace
from importlib import import_module
from io import StringIO
import json
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import Mock, patch

from scripts import verify_checks
from scripts.verify_checks import CHECKS, Check, Inputs, experiment, run


class VerifyChecksTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name) / 'repo'
        self.cache = Path(self.temp.name) / 'state'
        self.put('scripts/verify_checks.py', '# planner')
        self.put('experiments/driver.py', 'from experiments import adapter\n')
        self.put('experiments/adapter.py', 'from .shared import constant\n')
        self.put('experiments/shared.py', 'constant = 7\n')
        self.put('experiments/unrelated.py', 'print("ignored")')
        self.put('research/input.json', '1')
        self.put('research/other.json', '1')
        self.put('PrimeFactors/Theorem.lean', 'example : True := trivial')
        self.check = experiment('driver', '--check', data=('research/input.json',))

    def put(self, path, s):
        name = self.root/path
        name.parent.mkdir(parents=True, exist_ok=True)
        name.write_text(s)
        return name

    def key(self, check=None, environment='test-runtime'):
        return Inputs(self.root).fingerprint(check or self.check, environment)

    def test_local_dependency_transitivity_and_unrelated_files(self):
        original = self.key()
        self.put('experiments/unrelated.py', '# updated')
        self.put('research/other.json', '2')
        self.put('PrimeFactors/Theorem.lean', 'theorem t : True := trivial')
        self.assertEqual(self.key(), original)
        self.put('experiments/shared.py', 'constant = 42\n')
        self.assertNotEqual(self.key(), original)
        key = self.key()
        self.put('research/input.json', '2')
        self.assertNotEqual(self.key(), key)
        key = self.key()
        (self.root/'research/input.json').unlink()
        self.assertNotEqual(self.key(), key)
        self.assertNotEqual(self.key(), self.key(environment='different-interpreter'))

    def test_registering_an_independent_receipt_preserves_previous_record(self):
        source = (verify_checks.ROOT / 'scripts/verification_registry.py').read_text()
        registry = self.put('scripts/verification_registry.py', source +
                            "\nCHECKS += (experiment('driver', '--check', data=('research/input.json',)),)\n")
        def registered():
            return {check.name: check for check in runpy.run_path(str(registry))['CHECKS']}

        execute = Mock()
        def check_once(check):
            return run(check, Inputs(self.root), 'runtime', self.cache, execute)

        self.assertEqual(check_once(registered()['driver']), 'ran')
        registry.write_text(registry.read_text() +
                            "\nCHECKS += (experiment('new_receipt', data=('research/new.json',)),)\n")
        self.put('experiments/new_receipt.py', 'print("new")\n')
        self.put('research/new.json', '[]')
        checks = registered()
        self.assertEqual(check_once(checks['driver']), 'reused')
        self.assertEqual(check_once(checks['new_receipt']), 'ran')
        self.assertEqual(execute.call_count, 2)

        self.put('scripts/verify_checks.py', '# changed verification engine')
        self.assertEqual(check_once(checks['driver']), 'ran')

    def test_receipt_key_includes_its_expanded_specification(self):
        original = self.key()
        empty = self.root / 'empty'
        empty.mkdir()
        # Adding an empty input directory changes the specification while leaving
        # its list of expanded files the same.
        with_extra_group = experiment('driver', '--check', data=(*self.check.data, 'empty'))
        self.assertNotEqual(original, self.key(with_extra_group))
        self.assertNotEqual(original, self.key(experiment('driver', '--check', data=self.check.data,
                                                          proof='new-output')))
        same_files = ('PrimeFactors', 'PrimeFactors.lean')
        self.assertNotEqual(self.key(experiment('driver', data=same_files)),
                            self.key(experiment('driver', data=same_files, lean=True)))

    def test_fallback_groups_command_and_toolchain(self):
        check = experiment('driver', data=('research',), lean=True)
        previous = self.key(check)
        self.put('research/new.json', '{}')
        self.assertNotEqual(self.key(check), previous)
        previous = self.key(check)
        self.put('PrimeFactors/New.lean', '#check Nat')
        self.assertNotEqual(self.key(check), previous)
        previous = self.key(check)
        self.put('lean-toolchain', 'new pinned compiler')
        self.assertNotEqual(self.key(check), previous)
        self.assertNotEqual(self.key(check),
                            self.key(experiment('driver', '--check', data=('research',), lean=True)))
        self.put('experiments/driver.py', 'import importlib\nimportlib.import_module("plugin")\n')
        previous = self.key()
        self.put('experiments/plugin.py', 'print("new")')
        self.assertNotEqual(self.key(), previous)

    def test_unit_tests_invalidate_for_changed_tests_and_new_test(self):
        check = CHECKS[0]
        self.assertEqual(check.name, 'unit-tests')
        self.assertEqual(check.command, ('python3', '-m', 'unittest', 'discover', '-s', 'tests'))
        key = self.key(check)
        self.put('tests/test_something.py', 'import unittest')
        self.assertNotEqual(self.key(check), key)
        key = self.key(check)
        self.put('tests/test_something.py', 'import unittest\n')
        self.assertNotEqual(self.key(check), key)
        for filename in ('site/index.html', 'site/findings.json', 'scripts/render_site.py',
                         '.github/workflows/verify.yml'):
            with self.subTest(filename=filename):
                key = self.key(check)
                self.put(filename, 'changed template, fixture or workflow')
                self.assertNotEqual(self.key(check), key)

    def test_direct_lean_record_tracks_imports_and_fails_closed(self):
        source = 'benchmarks/controls/Direct.lean'
        check = Check('direct', ('lake', 'env', 'lean', source), (source,), True)
        self.put(source, 'import PrimeFactors.Theorem\n')
        self.put('PrimeFactors/Theorem.lean', 'import PrimeFactors.Helper\n')
        self.put('PrimeFactors/Helper.lean', 'example : True := trivial\n')
        execute = Mock()
        def once():
            return run(check, Inputs(self.root), 'runtime', self.cache, execute)
        self.assertEqual(once(), 'ran')
        self.put('PrimeFactors/New.lean', '#check Nat')
        self.put('PrimeFactors.lean', 'import PrimeFactors.New')
        self.assertEqual(once(), 'reused')
        self.put('PrimeFactors/Helper.lean', '#check Bool')
        self.assertEqual(once(), 'ran')
        self.put('PrimeFactors/Helper.lean', 'run_cmd do IO.println "input"')
        self.assertEqual([once(), once()], ['ran', 'ran'])
        (self.root/'PrimeFactors/Helper.lean').unlink()
        key = self.key(check)
        self.put('PrimeFactors/New.lean', '#check Int')
        self.assertNotEqual(self.key(check), key)
        self.put('PrimeFactors/Helper.lean', '#check Nat')
        extra = Check('direct', (*check.command[:3], '--deps', source), (source,), True)
        key = self.key(extra)
        self.put('PrimeFactors/New.lean', '#check Bool')
        self.assertNotEqual(self.key(extra), key)

    def reviewed_recipe(self, name):
        check = next(c for c in CHECKS if c.name == name)
        recipe = verify_checks.REVIEWED_GENERATORS[check]
        for fixture in check.data:
            self.put(fixture, json.dumps({'proof_sha256': 'a' * 64}))
        entry = self.put(check.command[2].replace('.', '/') + '.py', 'from experiments import driver\n')
        for root in recipe['roots']:
            self.put(root, 'import PrimeFactors.Theorem\n')
        sources = verify_checks.local_imports(self.root, entry)
        inputs = Inputs(self.root)
        driver = verify_checks.digest(verify_checks.canonical(inputs.entries(sources)))
        fixtures = dict(inputs.entries(self.root/fixture for fixture in check.data))
        review = {**recipe, 'driver_sha256': driver, 'fixtures': fixtures}
        if 'output_sha256' in recipe:
            review['output_sha256'] = {
                name: verify_checks.digest(self.reviewed_proof(name).encode()) for name in check.outputs
            }
        pinned = patch.dict(verify_checks.REVIEWED_GENERATORS, {check: review})
        pinned.start()
        self.addCleanup(pinned.stop)
        return check

    @staticmethod
    def reviewed_proof(name):
        return f'-- {name}\nexample : True := trivial\n'

    def publish_outputs(self, check):
        for name in check.outputs:
            self.put('build/site/proofs/' + name, self.reviewed_proof(name))

    def test_reviewed_generator_closures_reuse_and_track_opaque_and_transitive_imports(self):
        for reviewed in verify_checks.REVIEWED_GENERATORS:
            name = reviewed.name
            with self.subTest(name=name):
                check = self.reviewed_recipe(name)
                execute = Mock(side_effect=lambda *a, **kw: self.publish_outputs(check))
                def once():
                    return run(check, Inputs(self.root), 'runtime', self.cache, execute)

                self.assertEqual(once(), 'ran')
                self.put('PrimeFactors/Other.lean', f'-- unrelated to {name}')
                self.put('PrimeFactors.lean', 'import PrimeFactors.Other')
                self.put('build/ThreeTargetLimitSigned.lean', '-- disposable output from a previous run')
                self.assertEqual(once(), 'reused')
                self.put('PrimeFactors/Theorem.lean', 'example : 0=0 := rfl\n')
                self.assertEqual(once(), 'ran')
                for root in verify_checks.REVIEWED_GENERATORS[check]['roots']:
                    self.put(root, 'import PrimeFactors.Theorem\n#check Nat\n')
                    self.assertEqual(once(), 'ran')
                self.put('PrimeFactors/Theorem.lean', 'run_cmd do IO.println "external input"')
                self.assertEqual([once(), once()], ['ran', 'ran'])
                self.put('PrimeFactors/Theorem.lean', '#check Nat\n')

    def test_output_pins_guard_both_recording_and_restoration_only_for_reviewed_inputs(self):
        check = self.reviewed_recipe('opposite_scale_valuations')
        execute = Mock(side_effect=lambda *a, **kw: self.publish_outputs(check))
        def once():
            return run(check, Inputs(self.root), 'test', self.cache, execute)

        self.assertEqual(once(), 'ran')
        first, second = check.outputs
        folder = self.root/'build/site/proofs'
        (folder/first).unlink()
        (folder/second).write_text('damaged')
        self.assertEqual(once(), 'reused')
        for name in check.outputs:
            self.assertEqual((folder/name).read_text(), self.reviewed_proof(name))

        record = self.cache/'checks'/(check.name + '.json')
        data = json.loads(record.read_text())
        # Internally consistent edited bytes must also match the independent review.
        text = '-- externally changed proof\n'
        data['outputs'][first] = dict(source=text, sha256=verify_checks.digest(text.encode()))
        record.write_text(json.dumps(data))
        self.assertEqual(once(), 'ran')
        self.assertEqual((folder/first).read_text(), self.reviewed_proof(first))

        def publish_changed(*a, **kw):
            self.publish_outputs(check)
            (folder/first).write_text(text)
        execute.side_effect = publish_changed
        record.unlink()
        self.assertEqual(once(), 'ran')
        self.assertFalse(record.exists())

        # An intentional driver or fixture edit admits new kernel-checked bytes,
        # with no assumptions about what other files the new generator may read.
        fixture = self.root/check.data[0]
        original = fixture.read_bytes()
        fixture.write_text('updated fixture')
        self.assertEqual([once(), once()], ['ran', 'ran'])
        self.assertFalse(record.exists())
        execute.side_effect = lambda *a, **kw: self.put('build/site/proofs/' + first, text)
        with self.assertRaises(FileNotFoundError):
            once()  # A previous copy of the missing second artifact cannot survive.
        execute.side_effect = publish_changed
        fixture.write_bytes(original)
        module = self.root/'experiments/shared.py'
        outside = self.root.parent/'same-source-different-location.py'
        module.rename(outside)
        module.symlink_to(outside)
        self.assertEqual([once(), once()], ['ran', 'ran'])
        self.assertFalse(record.exists())

    def test_exact_planner_transition_preserves_only_unaffected_verifier_dependencies(self):
        planner = self.root/'scripts/verify_checks.py'
        old = verify_checks.digest(planner.read_bytes())
        new_source = '# exact compatible revision'
        new = verify_checks.digest(new_source.encode())
        engine_data = experiment('driver', '--check', data=('scripts/verify_checks.py',))
        published = self.reviewed_recipe('jacobi_scale_valuations')
        previous_source = '# planner that introduced output pins'
        previous = verify_checks.digest(previous_source.encode())
        with patch.object(verify_checks, 'COMPATIBLE_PLANNER', (new, previous, old)):
            unpinned_key = self.key()
            planner.write_text(previous_source)
            keys = [self.key(c) for c in (self.check, engine_data, published)]
            self.assertEqual(keys[0], unpinned_key)
            planner.write_text(new_source)
            self.assertEqual(self.key(), keys[0])
            self.assertNotEqual(self.key(engine_data), keys[1])
            self.assertEqual(self.key(published), keys[2])
            planner.write_text(new_source + ' other change')
            self.assertNotEqual(self.key(), keys[0])
            self.assertNotEqual(self.key(published), keys[2])

    def test_pinned_scale_generators_emit_exact_reviewed_proofs_and_imports(self):
        actual = verify_checks.ROOT
        from experiments import offset_winner_positions
        for check, recipe in verify_checks.REVIEWED_GENERATORS.items():
            if check.name not in ('opposite_scale_valuations', 'jacobi_scale_valuations'):
                continue
            with self.subTest(name=check.name):
                inputs = Inputs(actual)
                sources = verify_checks.local_imports(actual, actual/(check.command[2].replace('.', '/') + '.py'))
                if (dict(inputs.entries(actual/name for name in check.data)) != recipe['fixtures'] or
                        verify_checks.digest(verify_checks.canonical(inputs.entries(sources))) != recipe['driver_sha256']):
                    continue  # An edited recipe is allowed to run uncached.
                self.assertLess(len(inputs.lean_sources(check, sources)), len(inputs.group('PrimeFactors')))
                driver = import_module(check.command[2])
                for filename in check.data:
                    target = self.root/filename
                    target.parent.mkdir(parents=True, exist_ok=True)
                    target.write_bytes((actual/filename).read_bytes())
                checked = {}
                roots = set()
                reads = set()
                read_text = Path.read_text
                def read_fixture(path, *args, **kwargs):
                    reads.add(path.relative_to(self.root).as_posix())
                    return read_text(path, *args, **kwargs)
                def capture(path, theorem):
                    self.assertEqual(theorem, driver.CHECKED)
                    data = path.read_bytes()
                    self.assertEqual(path.parent, self.root/'build/site/proofs')
                    checked[path.name] = verify_checks.digest(data)
                    roots.update(verify_checks.benchmark_state.project_imports(data.decode('utf-8')))
                with patch.object(driver, 'ROOT', self.root), patch.object(driver, 'FIXTURE', self.root/check.data[0]), \
                        patch.object(offset_winner_positions, 'ROOT', self.root), \
                        patch.object(driver, 'verify_file', capture), patch('sys.argv', list(check.command[2:])), \
                        patch.object(Path, 'read_text', read_fixture), redirect_stdout(StringIO()):
                    driver.main()
                self.assertEqual(checked, recipe['output_sha256'])
                self.assertEqual(roots, set(recipe['roots']))
                self.assertEqual(reads, set(check.data))

    def test_changed_review_metadata_invalidates_only_the_affected_receipt(self):
        first = self.reviewed_recipe('negative_menu_control')
        second = self.reviewed_recipe('three_target_limits')
        execute = Mock()
        def once(check):
            return run(check, Inputs(self.root), 'runtime', self.cache, execute)
        self.assertEqual(once(first), 'ran')
        self.assertEqual(once(second), 'ran')
        recipe = verify_checks.REVIEWED_GENERATORS[second]
        # Reordering the approved roots leaves the expanded set of files identical.
        revised = {**recipe, 'roots': recipe['roots'][::-1]}
        with patch.dict(verify_checks.REVIEWED_GENERATORS, {second: revised}):
            self.assertEqual(once(first), 'reused')
            self.assertEqual(once(second), 'ran')
            self.assertEqual(once(second), 'reused')
        with patch.dict(verify_checks.REVIEWED_GENERATORS, {experiment('new_review'): revised}):
            self.assertEqual(once(first), 'reused')

    def test_unreviewed_commands_drivers_and_fixture_bytes_fall_back_to_the_library(self):
        for reviewed in verify_checks.REVIEWED_GENERATORS:
            name = reviewed.name
            with self.subTest(name=name):
                check = self.reviewed_recipe(name)
                other = self.put('PrimeFactors/Other.lean', '')

                def assert_broad(variant):
                    try:
                        key = self.key(variant)
                    except verify_checks.UntrackedProcess:
                        self.assertIn('output_sha256', verify_checks.REVIEWED_GENERATORS[check])
                    else:
                        other.write_text(other.read_text() + '-- unrelated change\n')
                        self.assertNotEqual(self.key(variant), key)

                changed = replace(check, command=(*check.command, '--different'))
                if 'output_sha256' in verify_checks.REVIEWED_GENERATORS[check]:
                    with self.assertRaises(verify_checks.UntrackedProcess):
                        self.key(changed)
                else:
                    assert_broad(changed)
                for fixture in check.data:
                    path = self.root/fixture
                    contents = path.read_bytes()
                    for changed in (contents + b' ', b'{}', b'{', b'\xff'):
                        path.write_bytes(changed)
                        assert_broad(check)
                    path.unlink()
                    assert_broad(check)
                    path.write_bytes(contents)
                if check.data:
                    receipt = self.root/check.data[0]
                    original = receipt.read_bytes()
                    data = json.loads(original)
                    data['proof_sha256'] = '0' * 64
                    receipt.write_text(json.dumps(data))
                    assert_broad(check)
                    receipt.write_bytes(original)
                else:
                    # A deterministic cohort has no receipt fixture to mutate.
                    # Adding a new input must invalidate the reviewed contract.
                    self.assertEqual(verify_checks.REVIEWED_GENERATORS[check]['fixtures'], {})
                    assert_broad(replace(check, data=('research/unreviewed.json',)))
                imported = self.root/verify_checks.REVIEWED_GENERATORS[check]['roots'][0]
                source = imported.read_text()
                imported.unlink()
                assert_broad(check)
                imported.write_text(source)
                shared = self.root/'experiments/shared.py'
                source = shared.read_text()
                shared.write_text('constant = 11\n')
                assert_broad(check)
                shared.write_text("import importlib\nimportlib.import_module('plugin')\n")
                assert_broad(check)
                shared.write_text(source)

    def test_success_only_restore_repair_and_no_cache(self):
        check = Check('fixture', ('tool', 'check'), ('research/input.json',), outputs=('a.lean',))
        record = self.cache/'checks/fixture.json'
        output = self.root/'build/site/proofs/a.lean'
        proof = 'example : True := trivial\n'
        def command(argv, *, cwd, check):
            self.assertTrue(check)
            self.assertEqual(cwd, self.root)
            self.put('build/site/proofs/a.lean', proof)
        execute = Mock(side_effect=command)
        def check_once(cache):
            return run(check, Inputs(self.root), 'runtime', cache, execute)
        self.assertEqual(check_once(self.cache), 'ran')
        output.unlink()
        self.assertEqual(check_once(self.cache), 'reused')
        self.assertEqual(output.read_text(), proof)
        self.assertEqual(execute.call_count, 1)
        damaged = json.loads(record.read_text())
        damaged['outputs']['a.lean']['source'] += '-- changed proof'
        record.write_text(json.dumps(damaged))
        self.assertEqual(check_once(self.cache), 'ran')
        record.write_text('{truncated')
        self.assertEqual(check_once(self.cache), 'ran')
        self.assertEqual(check_once(None), 'ran')
        self.assertEqual(check_once(None), 'ran')
        self.put('research/input.json', 'now different')
        previous = record.read_bytes()
        with self.assertRaises(subprocess.CalledProcessError):
            run(check, Inputs(self.root), 'runtime', self.cache,
                Mock(side_effect=subprocess.CalledProcessError(1, 'tool')))
        self.assertEqual(record.read_bytes(), previous)
        self.assertFalse(output.exists())
        with self.assertRaises(FileNotFoundError):
            run(check, Inputs(self.root), 'runtime', self.cache, Mock())
        self.assertEqual(record.read_bytes(), previous)
        self.assertEqual(check_once(self.cache), 'ran')

    def test_unknown_subprocess_runs_each_time(self):
        self.put('experiments/shared.py', 'import subprocess as child\nconstant=child.run\n')
        execute = Mock()
        for _ in range(2):
            self.assertEqual(run(self.check, Inputs(self.root), 'runtime', self.cache, execute), 'ran')
        self.assertEqual(execute.call_count, 2)
        self.assertFalse((self.cache/'checks/driver.json').exists())

    def test_only_exact_git_provenance_commands_are_classified(self):
        self.put('experiments/driver.py', 'from scripts import certificate_cache\n')
        for command in ("['git', 'status', '--porcelain']", "['git', 'rev-parse', 'HEAD']"):
            source = f'import subprocess\nsubprocess.check_output({command}, cwd=ROOT)\n'
            self.put('scripts/certificate_cache.py', source)
            self.key()
            for changed in (source.replace('], cwd', ", 'extra'], cwd"),
                            source.replace('cwd=ROOT', 'cwd=ROOT, shell=True')):
                self.put('scripts/certificate_cache.py', changed)
                with self.assertRaises(verify_checks.UntrackedProcess):
                    self.key()

    def test_registered_python_receipts_have_resolved_local_imports(self):
        for check in CHECKS:
            if check.name == 'unit-tests' or check.command[:2] != ('python3', '-m'):
                continue
            with self.subTest(check=check.name):
                entry = verify_checks.ROOT / (check.command[2].replace('.', '/') + '.py')
                sources = verify_checks.local_imports(verify_checks.ROOT, entry)
                self.assertIsNotNone(sources)
                self.assertIn(entry, sources)

    def test_concurrent_input_change_creates_no_success_record(self):
        def change(*args, **kwargs):
            self.put('research/input.json', 'edited during verification')
        with self.assertRaisesRegex(RuntimeError, 'changed during'):
            run(self.check, Inputs(self.root), 'runtime', self.cache, change)
        self.assertFalse((self.cache/'checks/driver.json').exists())

    def test_dirty_package_tree_bypasses_all_lean_records(self):
        args = ['verify_checks.py', '--cache-dir', str(self.cache), '--only', 'unit-tests',
                '--only', 'many_character_receipt', '--only', 'high_word_sum_ranking']
        with patch('sys.argv', args), patch.object(verify_checks, 'ROOT', self.root), \
                patch.object(verify_checks.benchmark_state, 'runtime_key', return_value={}), \
                patch.object(verify_checks.benchmark_state, 'clean_packages', return_value=False) as pinned, \
                patch.object(verify_checks, 'run', return_value='ran') as runner:
            verify_checks.main()
        pinned.assert_called_once_with(self.root)
        self.assertEqual([c.args[-1] for c in runner.call_args_list], [None, None, self.cache])

    def test_independent_checks_have_unique_ids_and_output_names(self):
        self.assertEqual(len({check.name for check in CHECKS}), len(CHECKS))
        outputs = [name for check in CHECKS for name in check.outputs]
        self.assertEqual(len(outputs), len(set(outputs)))
        self.assertIn('intermediate-menu-exclusion-fresh-2048.lean', outputs)
        self.assertIn('rectangular-exact-crossed-2048.lean', outputs)
