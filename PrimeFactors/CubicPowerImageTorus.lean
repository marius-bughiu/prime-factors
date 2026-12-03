import PrimeFactors.CubicFixedSpectra
import PrimeFactors.CubicIrreducibleFamilyCount

/-! Counting Frobenius orbits of length three after taking a power on
the cubic norm-one group. -/
namespace PrimeFactors.CubicPowerImageTorus

open Finset Polynomial CubicIrreducibleFamily CubicIrreducibleFamilyCount CubicFixedSpectra
open scoped Classical
open private base_free frob_mem from PrimeFactors.CubicIrreducibleFamily
open private base_iff mpos bpos bdiv cop counted count_sdiff from PrimeFactors.CubicIrreducibleFamilyCount
open private PrimeFactors.LucasNormExactCount.cyclic_size from PrimeFactors.LucasNormExactCount

variable {p : ℕ} [Fact p.Prime]

/-- Irreducible coefficient rows with one (and hence all three) roots
of orders dividing d. -/
noncomputable def subsetRows (p d : ℕ) [Fact p.Prime] :=
  (family p).filter fun r=>∃x∈CubicIrreducibleFamily.roots r, x^d=1

theorem all_orders {r : Row p} {d : ℕ} (hr : r∈subsetRows p d) {x : Ext p} (hx : x∈roots r) :
    x^d=1 := by
  obtain ⟨irr,y,hy,yd⟩:=mem_filter.mp hr
  rw [(orbit irr hy).1] at hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact yd
  · rw [←pow_mul,Nat.mul_comm,pow_mul,yd,one_pow]
  · have step : (y^p)^d=1:=by rw [←pow_mul,Nat.mul_comm,pow_mul,yd,one_pow]
    rw [←pow_mul,Nat.mul_comm,pow_mul,step,one_pow]

theorem subset_count {d : ℕ} (dp : 0<d) (dm : d∣M p) (bd : baseSize p∣d) :
    3*(subsetRows p d).card=d-baseSize p := by
  have eq : (subsetRows p d).biUnion roots=
      nthRootsFinset d (1:Ext p) \ nthRootsFinset (baseSize p) (1:Ext p):=by
    ext x;rw [mem_biUnion,mem_sdiff,mem_nthRootsFinset dp,mem_nthRootsFinset (bpos p)]
    constructor
    · rintro ⟨r,h,hx⟩
      have irr := (mem_filter.mp h).1
      exact ⟨all_orders h hx,fun e=>base_free irr hx ((base_iff (parameters irr hx).2.2).mp e)⟩
    · rintro ⟨xd,nb⟩
      have xm : x^(M p)=1:=by obtain ⟨k,eq⟩:=dm;rw [eq,pow_mul,xd,one_pow]
      obtain ⟨r,ir,hx⟩:=realization xm (fun h=>nb ((base_iff xm).mpr h))
      exact ⟨r,mem_filter.mpr ⟨ir,x,hx,xd⟩,hx⟩
  rw [←counted (S:=subsetRows p d) (filter_subset _ _),eq]
  exact count_sdiff dp (bpos _) bd dm

/-- The order of the scalar cube roots of unity divides M/q even when q² divides M. -/
theorem base_div_quotient {q : ℕ} (qp : q.Prime) (large : 3<q) (qm : q∣M p) :
    baseSize p∣M p/q := by
  have g : baseSize p≤3:=Nat.gcd_le_left _ (by decide)
  have co : (baseSize p).Coprime q:= (qp.coprime_iff_not_dvd.mpr
    (fun h=>by have :=Nat.le_of_dvd (bpos _) h;omega)).symm
  have d:=bdiv p (Fact.out : p.Prime).pos
  rw [←Nat.div_mul_cancel qm] at d
  exact co.dvd_of_dvd_mul_right d

theorem roots_of_power {q : ℕ} (qm : q∣M p) {x : Ext p} (nz : x≠0) :
    (nthRootsFinset q x).card=q := by
  have nd : ¬p∣q:=fun h=>cop (h.trans qm)
  let F : (Ext p)[X]:=X^q-C x
  have sep : F.Separable:=separable_X_pow_sub_C' p q x nd nz
  have spl : F.Splits (RingHom.id _) := IsAlgClosed.splits_domain F
  change F.roots.toFinset.card=q
  rw [Multiset.toFinset_card_of_nodup (nodup_roots sep)]
  have card:=natDegree_eq_card_roots' spl;rw [map_id] at card
  exact card.symm.trans natDegree_X_pow_sub_C

theorem divides_scalar {x : Ext p} (xm : x^(M p)=1) (xb : x^p=x) :
    x^(baseSize p)=1 := (base_iff xm).mpr xb

theorem fixes_scalar {x : Ext p} (xm : x^(M p)=1) (xb : x^(baseSize p)=1) :
    x^p=x := (base_iff xm).mp xb

end PrimeFactors.CubicPowerImageTorus
