import PrimeFactors.CubicHasseCMCoverage

/-! Integer translations test the own Hasse invariant over any extension
field of the residue characteristic. Frobenius twists the partner value. -/
noncomputable section
namespace PrimeFactors.CubicHasseQuadraticCMField

open Polynomial CubicHasseCoefficient
open scoped Polynomial
open private extract from PrimeFactors.TranslatedHasse
open private power_degree from PrimeFactors.CubicHasseCoefficient
open private boundary from PrimeFactors.CubicHasseContent

variable {K : Type*} [Field K] {p h : ℕ} [Fact p.Prime] [CharP K p]

private theorem own_eq (hp : p=2*h+1) {F : K[X]} (deg : F.natDegree≤3) :
    shift F h=C ((F^h).coeff (2*h)) := by
  ext j
  by_cases z:j=0
  · subst j; simp [shift,hasseDeriv_coeff]
  rw [coeff_C,if_neg z]
  by_cases high : h<j
  · exact coeff_eq_zero_of_natDegree_lt ((degree deg h).trans_lt high)
  rw [shift,hasseDeriv_coeff]
  have dvd:=(Fact.out : p.Prime).dvd_choose (a:=2*h) (b:=j+2*h) (by omega) (by omega) (by omega)
  rw [(CharP.cast_eq_zero_iff K p _).mpr dvd,zero_mul]

/-- Over extension fields the partner is raised to p even at integer sites. -/
theorem value_product (hp : p=2*h+1) {F : K[X]} (deg : F.natDegree≤3) (k : ℕ) (c : K) :
    value F (h+p*k) c=(F^h).coeff (2*h)*(value F k c)^p := by
  let G:=F.comp (X+C c)
  have dn : G.natDegree≤3 := by
    have d : (X+C c).natDegree≤1 := by compute_degree
    exact natDegree_comp_le.trans ((Nat.mul_le_mul deg d).trans (by decide))
  have own : value F h c=(F^h).coeff (2*h) := by rw [←shift_eval,own_eq hp deg,eval_C]
  rw [←own]
  change (G^(h+p*k)).coeff (2*(h+p*k))=(G^h).coeff (2*h)*((G^k).coeff (2*k))^p
  rw [show 2*(h+p*k)=2*h+p*(2*k) by ring,pow_add,mul_comm p k,pow_mul,
    ←Polynomial.expand_char (R:=K) p,Polynomial.map_expand,extract hp _ _ (power_degree dn h),
    coeff_map,frobenius_def]

private theorem carry (F : K[X]) (k : ℕ) (width : F.natDegree<k+p) :
    (hasseDeriv k F).natDegree≤p-1-k%p := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j beyond
  rw [hasseDeriv_coeff]
  by_cases active : j+k≤F.natDegree
  · have pp:=(Fact.out : p.Prime).pos
    have range:=Nat.mod_lt k pp
    have small : j<p := by omega
    have over : p≤j+k%p := by omega
    have reduced : (j+k)%p<k%p := by
      rw [Nat.add_mod,Nat.mod_eq_of_lt small,Nat.mod_eq_sub_mod over,
        Nat.mod_eq_of_lt (show j+k%p-p<p by omega)]
      omega
    have e:=Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=j+k) (k:=k) (p:=p)
    rw [Nat.choose_eq_zero_of_lt reduced,zero_mul,Nat.modEq_zero_iff_dvd] at e
    rw [(CharP.cast_eq_zero_iff K p _).mpr e,zero_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge active),mul_zero]

/-- The same integer translation window as over the prime field. -/
theorem local_window {q k : ℕ} [Fact q.Prime] (hp : p=2*h+1) (hq : q=2*k+1)
    (diff : p≠q) (band : q<2*p) {F : K[X]} (deg : F.natDegree=3) (sep : F.Separable)
    (start : ℤ) {last : ℕ} (long : CubicHasseContent.cutoff (p*q)≤last) :
    (∀j≤last,value F (h+p*k) ((start:K)+(j:ℕ))=0) ↔ (F^h).coeff (2*h)=0 := by
  let G:=shift F k
  have basic : G.natDegree≤k := degree deg.le k
  have wide : 3*G.natDegree+1≤2*p := by
    rcases lt_or_gt_of_ne diff with lt|gt
    · have power:=power_degree deg.le k
      have cap:=carry (p:=p) (F^k) (2*k) (by omega)
      rw [Nat.mod_eq_sub_mod (by omega : p≤2*k),Nat.mod_eq_of_lt (by omega)] at cap
      change G.natDegree≤p-1-(2*k-p) at cap
      omega
    · omega
  have len:= (boundary (N:=p*q) rfl wide (show 2*G.natDegree+1≤q by omega)).trans long
  have nz : G≠0 := by
    have qp:=(Fact.out:q.Prime)
    have no : ¬p∣q := fun d=>diff ((Nat.prime_dvd_prime_iff_eq (Fact.out:p.Prime) qp).mp d)
    exact CubicHasseTranslationObstruction.separable_shift (by have:=qp.one_lt;omega)
      (by omega) (hq ▸ no) deg sep
  simp only [value_product hp deg.le,←shift_eval F k]
  constructor
  · intro all
    by_contra own
    apply nz
    let pos (i : Fin (G.natDegree+1)) := (start:K)+(i.val:K)
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero G (f:=pos)
    · intro i j e
      apply Fin.ext
      apply CharP.natCast_injOn_Iio K p (show i.val<p by omega) (show j.val<p by omega)
      exact add_left_cancel e
    · intro i
      by_contra active
      exact pow_ne_zero p active ((mul_eq_zero.mp (all i.val (by omega))).resolve_left own)
    · simp
  · intro z j _;rw [z,zero_mul]

end PrimeFactors.CubicHasseQuadraticCMField
