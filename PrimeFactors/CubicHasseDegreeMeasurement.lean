import PrimeFactors.CubicHasseDegreeResidues
import PrimeFactors.CubicHasseContent

/-! Read the observable order from a finite window chosen from N alone. -/
noncomputable section
namespace PrimeFactors.CubicHasseDegreeMeasurement
open Finset CubicHasseDegreeDecoder CubicHasseContent
open private partner_degree from PrimeFactors.CubicHasseDegreeDecoder

def measured (n : ℕ) (c : ℤ) :=
  ((range (cutoff n+1)).filter (fun j=>(observation n j c:ZMod n)≠0)).sup id

theorem exact_order {p q a k : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p=6*a+5)
    (hq : q=2*k+1) (split : q%3=1) (band : p<2*q) (c : ℤ) :
    measured (p*q) c=order p q := by
  have short : 3*a+2<q:=by omega
  have D:=peak hp hq split short c
  have cap:=cross_degree (p:=q) (q:=p) (k:=3*a+2) (by omega) (by omega) band
    (G:=CubicHasseSextic.model (1:ZMod q)) (by unfold CubicHasseSextic.model;compute_degree)
  rw [partner_degree hp split short,Nat.mul_comm q p] at cap
  unfold measured
  apply le_antisymm
  · apply Finset.sup_le;intro i hi
    change i≤order p q
    by_contra! beyond
    exact (mem_filter.mp hi).2 (D.2 i beyond)
  · apply le_sup (f:=id) (b:=order p q)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),D.1⟩

/-- The measured degree and product identify a list of at most three
integer candidates for the inert prime. -/
theorem recover {p q a k : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p=6*a+5)
    (hq : q=2*k+1) (split : q%6=1) (band : p<2*q) (c : ℤ) :
    p∈candidates (p*q) (measured (p*q) c) := by
  rw [exact_order hp hq (by omega) band];exact decode hp split band

end PrimeFactors.CubicHasseDegreeMeasurement
