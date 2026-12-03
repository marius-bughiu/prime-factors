import PrimeFactors.CubicCyclotomicPartners
import PrimeFactors.CubicPowerPermutationProduct

/-! A product-index coefficient map is a permutation on all but an
explicitly bounded set of full-width prime products. -/
namespace PrimeFactors.CubicPermutationFrequency

open MixedPrefixSample CubicIrreducibleFamily CubicPowerPermutation CubicCyclotomicPartners
open private eligible_props prime_props from PrimeFactors.SingleBasePopulation
open private mem_primes from PrimeFactors.MixedPrefixSample
open private bad from PrimeFactors.CubicCyclotomicPartners
open scoped Classical
set_option exponentiation.threshold 8192
attribute [local irreducible] eligible primes

theorem product_criterion {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (po : 2<p) (lt : p<q) (gap : q+1<2*p) :
    Function.Bijective (coefficientMap (n:=p*q) (p*q)) ↔ ¬(p∣M q ∨ q∣M p) := by
  obtain ⟨l,r⟩:=balanced po lt gap
  rw [product_bijective lt.ne,l,r]
  tauto

/-- At least one prime component is a permutation even for an exceptional pair. -/
theorem one_bijective {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (large : 5≤p)
    (lt : p<q) (gap : q+1<2*p) :
    Function.Bijective (powerRow (p:=p) q) ∨ Function.Bijective (powerRow (p:=q) p) := by
  obtain ⟨l,r⟩:=balanced (by omega : 2<p) lt gap
  rw [l,r]
  have co:=(Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr lt.ne
  have ex:=exclusive co large lt.le (by omega)
  tauto

/-- For a short enough prime gap the map on the whole plane is a permutation. -/
theorem small_gap_permutation {p d : ℕ} [Fact p.Prime] [Fact (p+d).Prime]
    (po : 2<p) (dp : 0<d) (short : M d<p) :
    Function.Bijective (coefficientMap (n:=p*(p+d)) (p*(p+d))) := by
  have sq : 1≤d^2:=Nat.one_le_pow _ _ dp
  have gap : p+d+1<2*p:=by dsimp [M] at short;omega
  apply (product_criterion po (by omega : p<p+d) gap).mpr
  obtain ⟨a,b⟩:=small_gap short
  tauto

/-- Match the arithmetically counted subset to the actual maps. -/
theorem exceptional_iff {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (h : (p,q)∈eligible) : (p,q)∈exceptional ↔
      ¬Function.Bijective (coefficientMap (n:=p*q) (p*q)) := by
  obtain ⟨a,b,lt⟩:=eligible_props h
  have low:=(prime_props a).1
  have hi:=(mem_primes.mp b).1.2
  have base : 4<X:=by decide +kernel
  change X≤p-1 at low
  change q<2*X at hi
  change p<q at lt
  have e : (p,q)∈exceptional ↔ p∣M q ∨ q∣M p :=
    ⟨fun z=>(Finset.mem_filter.mp z).2,fun z=>Finset.mem_filter.mpr ⟨h,z⟩⟩
  rw [e,product_criterion (by omega) lt (by omega),not_not]

end PrimeFactors.CubicPermutationFrequency
