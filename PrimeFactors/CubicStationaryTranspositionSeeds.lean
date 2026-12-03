import PrimeFactors.CubicFixedSpectra
import PrimeFactors.CubicIrreducibleFamilyCount

/-! Moved roots of a transposition at the product exponent split into
two disjoint populations according to which prime exponent fixes the root. -/
namespace PrimeFactors.CubicStationaryTranspositionSeeds

open Finset Polynomial CubicIrreducibleFamily
open scoped Classical
open private cyclic_size from PrimeFactors.LucasNormExactCount
open private diff from PrimeFactors.CubicIrreducibleFamilyCount

variable {p a b : ℕ} [Fact p.Prime]

def period (a b : ℕ) := (a-1).gcd (b^2-1)
def common (a b : ℕ) := (a-1).gcd (b-1)

private theorem divides (b : ℕ) (bp : 0<b) : b-1 ∣ b^2-1 := by
  obtain ⟨k,e⟩:=Nat.exists_eq_succ_of_ne_zero bp.ne'
  rw [e,Nat.succ_sub_one]
  refine ⟨k+2,Nat.sub_eq_of_eq_add ?_⟩
  simp only [Nat.succ_eq_add_one];ring

private theorem smaller (a b : ℕ) (bp : 0<b) : common a b∣period a b :=
  Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((Nat.gcd_dvd_right ..).trans (divides b bp))

noncomputable def side (p a b : ℕ) [Fact p.Prime] : Finset (Ext p) :=
  nthRootsFinset (period a b) 1 \ nthRootsFinset (common a b) 1

def Moves {K : Type*} [Field K] (a b : ℕ) (x : K) : Prop :=
  x≠0 ∧ x^a=x ∧ (x^b)^b=x ∧ x^b≠x

private theorem period_iff {K : Type*} [Field K] {x : K} {e : ℕ} (nz : x≠0) (pos : 0<e) :
    x^(e-1)=1 ↔ x^e=x := by simpa only [pow_one] using (diff nz (show 1≤e from pos))

private theorem gcd_power {K : Type*} [Field K] (x : K) (j k : ℕ) :
    x^(j.gcd k)=1 ↔ x^j=1 ∧ x^k=1 := by
  simp only [←orderOf_dvd_iff_pow_eq_one,Nat.dvd_gcd_iff]

theorem side_iff (ap : 1<a) (bp : 1<b) (x : Ext p) : x∈side p a b ↔ Moves a b x := by
  have pos : 0<period a b:=Nat.gcd_pos_of_pos_left _ (by omega)
  have cp : 0<common a b:=Nat.gcd_pos_of_pos_left _ (by omega)
  rw [side,mem_sdiff,mem_nthRootsFinset pos,mem_nthRootsFinset cp]
  by_cases nz : x=0
  · simp [nz,zero_pow pos.ne',Moves]
  · have square : x^(b^2-1)=1 ↔ (x^b)^b=x:=by
      rw [period_iff nz (pow_pos (by omega : 0<b) 2),sq,pow_mul]
    simp only [period,common,gcd_power,period_iff nz (by omega : 0<a),
      period_iff nz (by omega : 0<b),square,Moves]
    tauto

theorem side_count (ap : 1<a) (bp : 1<b) (good : ¬p∣period a b) :
    (side p a b).card=period a b-common a b := by
  have pos : 0<period a b:=Nat.gcd_pos_of_pos_left _ (by omega)
  have cp : 0<common a b:=Nat.gcd_pos_of_pos_left _ (by omega)
  have div:=smaller a b (by omega)
  have sub : nthRootsFinset (common a b) (1:Ext p) ⊆ nthRootsFinset (period a b) 1:=by
    intro x h
    obtain ⟨k,e⟩:=div
    apply (mem_nthRootsFinset pos _).mpr
    rw [e,pow_mul,(mem_nthRootsFinset cp _).mp h,one_pow]
  rw [side,card_sdiff sub,cyclic_size good,cyclic_size (fun h=>good (h.trans div))]

noncomputable def seeds (p q : ℕ) [Fact p.Prime] := side p p q ∪ side p q p

theorem count {q : ℕ} (qp : 1<q) :
    (seeds p q).card+2*common p q=period p q+period q p := by
  have pp:=(Fact.out : p.Prime).one_lt
  have p1 : ¬p∣p-1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have p2 : ¬p∣p^2-1 := by
    intro h
    have d:=Nat.dvd_sub (dvd_pow_self p (by decide : 2≠0)) h
    have low:=Nat.one_le_pow 2 p (by omega)
    rw [show p^2-(p^2-1)=1 by omega] at d
    exact (Fact.out : p.Prime).not_dvd_one d
  have a:=side_count (p:=p) pp qp (fun h=>p1 (h.trans (Nat.gcd_dvd_left ..)))
  have b:=side_count (p:=p) qp pp (fun h=>p2 (h.trans (Nat.gcd_dvd_right ..)))
  have d : Disjoint (side p p q) (side p q p):=by
    apply disjoint_left.mpr
    intro x l r
    exact ((side_iff pp qp x).mp l).2.2.2 ((side_iff qp pp x).mp r).2.1
  have apos : 0<period p q:=Nat.gcd_pos_of_pos_left _ (by omega)
  have bpos : 0<period q p:=Nat.gcd_pos_of_pos_left _ (by omega)
  have al:=Nat.le_of_dvd apos (smaller p q (by omega))
  have bl:=Nat.le_of_dvd bpos (smaller q p (by omega))
  have sym : common q p=common p q:=Nat.gcd_comm ..
  rw [seeds,card_union_of_disjoint d,a,b,sym]
  omega

end PrimeFactors.CubicStationaryTranspositionSeeds
