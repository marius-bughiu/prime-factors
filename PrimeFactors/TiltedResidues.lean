import PrimeFactors.TiltedTraceBand
import Mathlib.Data.Nat.Squarefree

/-! Collapse repeated stationary rows before choosing the common sieve shift.
All records are counted from the public coefficients and the public modulus. -/
namespace PrimeFactors.TiltedResidues
open Finset TraceFoldedRight

/-- At a prime dividing both coefficients, strip the content and keep the
image of the *whole* local unit group. No assumption on which slopes were
chosen in the other lanes is needed. -/
noncomputable def values (r : ℕ) [NeZero r] (u v : ZMod r) : Finset (ZMod r) :=
  univ.image fun j : (ZMod r)ˣ => u * (j : ZMod r) + v * (↑j⁻¹ : ZMod r)

theorem local_count {r : ℕ} [Fact r.Prime] (u v : ZMod r) :
    (values r u v).card ≤ if u*v=0 then r-1 else (r+1)/2 := by
  classical
  have hp := Fact.out (p := r.Prime)
  have size : (univ : Finset (ZMod r)ˣ).card = r-1 := by
    rw [card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  split
  · unfold values
    exact card_image_le.trans_eq size
  next nz =>
    let U := Units.mk0 u (left_ne_zero_of_mul nz)
    let V := Units.mk0 v (right_ne_zero_of_mul nz)
    let b := V / U
    let mate (j : (ZMod r)ˣ) := b / j
    let S : Finset (ZMod r)ˣ := univ
    letI : LinearOrder (ZMod r)ˣ :=
      LinearOrder.lift' (fun j => (j : ZMod r).val) fun _ _ h => Units.ext (ZMod.val_injective r h)
    have stable (j) (_ : j ∈ S) : mate j ∈ S := mem_univ _
    have inv (j) (_ : j ∈ S) : mate (mate j)=j := div_div_cancel b j
    let key (j : (ZMod r)ˣ) := u * (j : ZMod r) + v * (↑j⁻¹ : ZMod r)
    have same (j) (_ : j ∈ S) : key (mate j)=key j := by
      have h : U * mate j = V * j⁻¹ := by
        rw [show mate j = V / U * j⁻¹ from div_eq_mul_inv .., ←mul_assoc, mul_div_cancel]
      have g : V * (mate j)⁻¹ = U * j := by
        rw [show mate j = V / U / j from rfl, inv_div, ←mul_div_assoc, mul_div_div_cancel, mul_comm]
      change ((↑(U * mate j) : ZMod r) + ↑(V * (mate j)⁻¹)) = ↑(U * j) + ↑(V * j⁻¹)
      rw [h,g,add_comm]
    let fixed := S.filter fun j => j = mate j
    have cap : fixed.card ≤ 2 := by
      rcases fixed.eq_empty_or_nonempty with h|⟨z,hz⟩
      · simp [h]
      have sq (j) (hj : j ∈ fixed) : (j : ZMod r)^2 = ↑b := by
        have h : j*j=b := by
          have hh : j=b/j := (mem_filter.mp hj).2
          nth_rw 1 [hh]
          exact div_mul_cancel b j
        rw [pow_two,←Units.val_mul,h]
      have sub : fixed ⊆ {z,-z} := by
        intro j hj
        have h := sq_eq_sq_iff_eq_or_eq_neg.mp ((sq j hj).trans (sq z hz).symm)
        simp only [mem_insert,mem_singleton]
        exact h.imp (fun e => Units.ext e) (fun e => Units.ext e)
      exact (card_le_card sub).trans (card_insert_le .. |>.trans_eq (by simp))
    have cnt := orbit_count S mate stable inv
    have bound : (values r u v).card ≤ (representatives S mate).card := by
      change (S.image key).card ≤ _
      rw [← image_keys S mate key stable inv same]
      exact card_image_le
    have eq : 2*(representatives S mate).card = S.card + fixed.card := by
      refine cnt.trans ?_
      congr 2
      ext i
      simp [fixed]
    change S.card = r-1 at size
    have := hp.two_le
    omega

/-- Local capacity, with the full unit count at a zero reduced coefficient. -/
def cap (u v : ℤ) (r : ℕ) := if (r : ℤ) ∣ u*v then r-1 else (r+1)/2

/-- Each normalized trace lies in the local image. Here v includes N.
The actual lane j need not be a factor of the product. -/
theorem local_value {r : ℕ} [Fact r.Prime] {C d u v j : ℤ}
    (unit : (j : ZMod r) ≠ 0) (div : d ∣ C) (dn : d ≠ 0)
    (lane : d*r ∣ C*j-d*(u*j^2+v)) :
    ((C/d : ℤ) : ZMod r) ∈ values r u v := by
  let J := Units.mk0 _ unit
  refine mem_image.mpr ⟨J, mem_univ _, ?_⟩
  have clear : (r:ℤ) ∣ C/d*j-(u*j^2+v) := by
    apply (mul_dvd_mul_iff_left dn).mp
    rw [mul_sub, ←mul_assoc, Int.mul_ediv_cancel' div]
    exact lane
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr clear
  push_cast at e
  apply mul_right_cancel₀ unit
  change (_ + v * (↑J⁻¹ : ZMod r)) * (J:ZMod r) = _
  rw [add_mul, mul_assoc (v:ZMod r), Units.inv_mul, mul_one]
  change ((u:ZMod r) * j) * j + v = _
  linear_combination -e

/-- One public record per distinct residue C in a fixed class modulo B.
In the squarefree application B = 24(m/d)². -/
theorem records {d : ℕ} (sq : Squarefree d) {B C₀ u v : ℤ}
    (cop : IsCoprime B (d:ℤ)) (R : Finset ℤ)
    (bounds : ∀ C ∈ R, 0 ≤ C ∧ C < B*d^2)
    (common : ∀ C ∈ R, (d:ℤ) ∣ C ∧ B ∣ C-C₀)
    (admit : ∀ C ∈ R, ∀ r ∈ d.primeFactors, ∃ j : ℤ,
      (j : ZMod r) ≠ 0 ∧ (d:ℤ)*r ∣ C*j-d*(u*j^2+v)) :
    R.card ≤ ∏ r ∈ d.primeFactors, cap u v r := by
  classical
  letI fact (i : ↥d.primeFactors) : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
  let Y (i : ↥d.primeFactors) := values i.val u v
  have dn : (d:ℤ) ≠ 0 := by exact_mod_cast sq.ne_zero
  have mem (C : ↥R) (i : ↥d.primeFactors) : ((C.val/d:ℤ) : ZMod i.val) ∈ Y i := by
    obtain ⟨j,hj,h⟩ := admit C.val C.property i.val i.property
    exact local_value hj (common _ C.property).1 dn h
  let code (C : ↥R) (i : ↥d.primeFactors) : ↥(Y i) := ⟨_,mem C i⟩
  have inj : Function.Injective code := by
    intro x y he
    have div : (d : ℤ) ∣ y.val/d-x.val/d := by
      nth_rw 1 [←Nat.prod_primeFactors_of_squarefree sq]
      rw [Nat.cast_prod]
      apply prod_dvd_of_coprime
      · intro l hl k hk ne
        exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hl)
          (Nat.prime_of_mem_primeFactors hk)).mpr ne).isCoprime
      · intro r hr
        have h : ((x.val/d:ℤ) : ZMod r) = ((y.val/d:ℤ) : ZMod r) :=
          congrArg Subtype.val (congrFun he ⟨r,hr⟩)
        exact Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp h)
    have hx := common x x.property
    have hy := common y y.property
    have eq : x.val ≡ y.val [ZMOD B*d^2] := by
      apply Int.modEq_iff_dvd.mpr
      apply cop.pow_right.mul_dvd
      · convert hy.2.sub hx.2 using 1; ring
      · have dbl := mul_dvd_mul_left (d:ℤ) div
        rwa [←pow_two, mul_sub, Int.mul_ediv_cancel' hy.1, Int.mul_ediv_cancel' hx.1] at dbl
    apply Subtype.ext
    unfold Int.ModEq at eq
    rwa [Int.emod_eq_of_lt (bounds _ x.property).1 (bounds _ x.property).2,
         Int.emod_eq_of_lt (bounds _ y.property).1 (bounds _ y.property).2] at eq
  have cnt := Fintype.card_le_of_injective code inj
  rw [Fintype.card_coe,Fintype.card_pi] at cnt
  apply cnt.trans
  rw [←prod_attach d.primeFactors]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro i _
  rw [Fintype.card_coe]
  have h := local_count (r:=i.val) (u:ZMod i.val) v
  simpa only [cap, ←Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd] using h

/-- No factor is needed for either the discriminant quotient or the
linear coefficient. The hypotheses are two public lane congruences. -/
theorem public_data {C m a t j N : ℤ} (cop : IsCoprime m j)
    (stationary : m ∣ t*N-a*j^2) (row : m^2 ∣ C*j-(a*j^2+t*N)) :
    m ∣ C-2*a*j ∧ m^2 ∣ C^2-4*a*t*N := by
  have diff : m ∣ C-2*a*j := by
    apply cop.dvd_of_dvd_mul_right
    have low := dvd_trans (dvd_pow_self m (by decide : 2 ≠ 0)) row
    convert low.add stationary using 1; ring
  refine ⟨diff,?_⟩
  have e := (pow_dvd_pow_of_dvd diff 2).add (dvd_mul_of_dvd_right row (4*a))
  convert e using 1; ring

/-- At the true label the weighted difference contains a full factor m. -/
theorem difference {p q a t N m j x : ℤ} (prod : N=p*q) (lane : p=j+m*x)
    (cop : IsCoprime m p) (stationary : m ∣ t*N-a*j^2) :
    m ∣ a*p-t*q := by
  apply cop.dvd_of_dvd_mul_right
  obtain ⟨k,h⟩ := stationary
  refine ⟨a*x*(p+j)-k,?_⟩
  linear_combination a*(p+j)*lane + t*prod - h

/-- Shift the *unsigned* index i using only public C and D. The supplied
offset η selects a common translate for the square class of (48 C)⁻¹.
Consequently duplicate records never need separate sieve translations. -/
theorem shifted {r : ℕ} [Fact r.Prime] {m a t p q N C D i : ℤ}
    (mn : m ≠ 0) (rm : (r:ℤ) ∣ m) (prod : N=p*q)
    (label : a*p+t*q = C+24*m^2*i) (diff : m ∣ a*p-t*q)
    (disc : C^2-4*a*t*N = m^2*D) (nz : (48:ZMod r)*C ≠ 0) (η : ZMod r) :
    ∃ y : ZMod r, (i:ZMod r) + (D / (48*(C:ZMod r)) + η) =
      (48*(C:ZMod r))⁻¹ * y^2 + η := by
  obtain ⟨z,hz⟩ := diff
  have eq : z^2 = D + 48*C*i + 24^2*m^2*i^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 mn)
    linear_combination (a*p+t*q+C+24*m^2*i)*label -
      (a*p-t*q+m*z)*hz + 4*a*t*prod + disc
  have red := congrArg (fun w : ℤ => (w:ZMod r)) eq
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd m r).mpr rm
  push_cast at red
  rw [zero,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero] at red
  refine ⟨z,?_⟩
  rw [red]
  field_simp
  ring

/-- If two unit lanes agree modulo the complementary factor M, their
stationary trace labels agree modulo M². Together with the common class
modulo 24 this supplies B in records. -/
theorem same_class {a t j k N M C F : ℤ} (unit : IsCoprime M (j*k))
    (same : M ∣ j-k) (stationary : M ∣ t*N-a*j^2)
    (left : M^2 ∣ C*j-(a*j^2+t*N)) (right : M^2 ∣ F*k-(a*k^2+t*N)) :
    M^2 ∣ C-F := by
  have second : M ∣ t*N-a*j*k := by
    convert stationary.add (dvd_mul_of_dvd_right same (a*j)) using 1; ring
  apply unit.pow_left.dvd_of_dvd_mul_right
  have dv := (dvd_mul_of_dvd_right left k).sub (dvd_mul_of_dvd_right right j)
  convert dv.sub (show M^2 ∣ (j-k)*(t*N-a*j*k) by
    rw [pow_two]; exact mul_dvd_mul same second) using 1
  ring

/-- Two different public residues have the same record, even though
the weights are unequal and the second residue is neither factor. -/
theorem control :
    let N : ℤ := 100000949779
    let C : ℤ := 27040320
    let a : ℤ := 55
    let t : ℤ := 35
    let m : ℤ := 65
    N=250013*399983 ∧ (250013:ℤ)%m=23 ∧ (399983:ℤ)%m=38 ∧
    (∀ j ∈ ([23,36] : List ℤ), m ∣ t*N-a*j^2 ∧ m^2 ∣ C*j-(a*j^2+t*N)) ∧
    24 ∣ C-(a+t*N) ∧ C^2-4*a*t*N=m^2*(-9190155644) ∧
    a*250013+t*399983=C+24*m^2*7 ∧ a*250013-t*399983=m*(-3826) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  norm_num

end PrimeFactors.TiltedResidues
