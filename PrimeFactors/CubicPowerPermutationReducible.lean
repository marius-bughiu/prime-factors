import PrimeFactors.CubicPowerPermutation
import PrimeFactors.CubicPermutationTypeCoverage

/-! A base-field root of a reducible cubic leaves only two other roots
for Frobenius to permute, including repeated-root spectra. -/
namespace PrimeFactors.CubicPowerPermutation

open CubicIrreducibleFamily CubicFixedSpectra
open scoped Classical
open private base_root from PrimeFactors.CubicPermutationTypeCoverage
open private matching Arranges fixed from PrimeFactors.CubicRootPermutation

variable {p : ℕ} [Fact p.Prime]

private theorem two_steps {T : Type*} (F : T→T) {a b c x z : T}
    (act : Arranges a b c (F a) (F b) (F c)) (zmem : (z=a ∨ z=b) ∨ z=c)
    (fix : F z=z) (xmem : (x=a ∨ x=b) ∨ x=c) : F (F x)=x := by
  unfold Arranges at act
  rcases act with k|k|k|k|k|k <;> obtain ⟨u,v,w⟩:=k
  all_goals rcases xmem with (rfl|rfl)|rfl <;> rcases zmem with (rfl|rfl)|rfl <;> cc

theorem reducible_order {r : Row p} (red : r∉family p) {x : Ext p} (mem : x∈spectrum r) :
    orderOf x∣p^2-1 := by
  obtain ⟨z,hz,zfix⟩:=base_root red
  obtain ⟨a,b,c,h,_,_,one⟩:=CubicFixedSpectra.triple r
  have fix:=own_fixed r;rw [h,fixed_iff one] at fix
  have norm : a^p*b^p*c^p=1:=by rw [←mul_pow,←mul_pow,one,one_pow]
  have cases':=matching one norm fix.1 fix.2
  have zmem : z∈spectrum r:=Multiset.mem_toFinset.mp hz
  simp only [h,CubicRootPermutation.roots,Multiset.mem_add,Multiset.mem_singleton] at mem zmem
  have xn : x≠0:=by
    rcases mem with (rfl|rfl)|rfl <;> rintro rfl <;> simp at one
  apply fixed (pow_pos (Fact.out : p.Prime).pos _) xn
  rw [sq,pow_mul]
  exact two_steps (fun t : Ext p=>t^p) cases' zmem zfix mem

end PrimeFactors.CubicPowerPermutation
