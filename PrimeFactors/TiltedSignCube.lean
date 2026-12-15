import PrimeFactors.TiltedSwap
import Mathlib.Algebra.Polynomial.Roots

/-! A multiplicative distance bound for sign-related giant powers. -/
namespace PrimeFactors.TiltedSignCube
open Finset

variable {ι κ : Type*}

private theorem disagree [DecidableEq ι] (S : Finset ι) (bit : ι → Bool) {k : ℕ}
    (size : S.card = 2*k+1) :
    (S.offDiag.filter fun z => bit z.1 ≠ bit z.2).card ≤ (k+1)*(2*k) := by
  let L := S.filter fun i => bit i = true
  let R := S.filter fun i => ¬ bit i = true
  have split : L.card+R.card=2*k+1 :=
    (filter_card_add_filter_neg_card_eq_card (s:=S) (fun i => bit i = true)).trans size
  have sub : (S.offDiag.filter fun z => bit z.1 ≠ bit z.2) ⊆ (L ×ˢ R) ∪ (R ×ˢ L) := by
    rintro ⟨i,j⟩ h
    obtain ⟨off,diff⟩ := mem_filter.mp h
    obtain ⟨hi,hj,_⟩ := mem_offDiag.mp off
    cases a : bit i <;> cases b : bit j <;> simp_all [L,R]
  apply (card_le_card sub).trans
  apply (card_union_le ..).trans
  rw [card_product,card_product]
  have prod : L.card*R.card ≤ k*(k+1) := by
    have sp : (L.card:ℤ)+R.card=2*k+1 := by exact_mod_cast split
    have le : 4*(L.card:ℤ)*R.card ≤ 4*((k:ℤ)*(k+1))+1 := by
      nlinarith only [sq_nonneg ((L.card:ℤ)-R.card),congrArg (fun x : ℤ => x^2) sp]
    have h : (L.card:ℤ)*R.card ≤ k*((k:ℤ)+1) := by
      rw [mul_assoc] at le
      omega
    exact_mod_cast h
  nlinarith only [prod]

/-- Product of the local radices where the two signs disagree. -/
noncomputable def distance (T : Finset κ) (w : κ → ℕ) (bits : ι → κ → Bool) (x y : ι) :=
  ∏ r ∈ T, if bits x r ≠ bits y r then w r else 1

/-- A weighted Plotkin bound without logarithms. A group of 2k+1 rows
has at most 2k(k+1) ordered disagreements at any one coordinate. -/
theorem multiplicity (S : Finset ι) (T : Finset κ) (w : κ → ℕ)
    (bits : ι → κ → Bool) {H B k : ℕ} (kp : 0 < k)
    (pos : ∀ r ∈ T, 0 < w r)
    (price : B^(2*k+1) * (∏ r ∈ T, w r)^(k+1) < H^(2*k+1))
    (far : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → H ≤ B * distance T w bits x y) :
    S.card ≤ 2*k := by
  classical
  by_contra! h
  obtain ⟨U,sub,size⟩ := exists_subset_card_eq (show 2*k+1 ≤ S.card by omega)
  have pairs : U.offDiag.card = (2*k+1)*(2*k) := by
    rw [offDiag_card,size,Nat.add_mul,one_mul,Nat.add_sub_cancel,mul_comm]
  have row : (∏ z ∈ U.offDiag, distance T w bits z.1 z.2) ≤
      (∏ r ∈ T, w r)^((k+1)*(2*k)) := by
    unfold distance
    rw [prod_comm,←prod_pow]
    refine prod_le_prod' ?_
    intro r hr
    rw [←prod_filter (fun z : ι × ι => bits z.1 r ≠ bits z.2 r) (fun _ => w r),prod_const]
    exact Nat.pow_le_pow_right (pos r hr) (disagree U (fun x => bits x r) size)
  have lower : (∏ _z ∈ U.offDiag, H) ≤
      ∏ z ∈ U.offDiag, B * distance T w bits z.1 z.2 := by
    refine prod_le_prod' ?_
    intro z hz
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hz
    exact far z.1 (sub hx) z.2 (sub hy) ne
  rw [prod_const,prod_mul_distrib,prod_const,pairs] at lower
  have upper := lower.trans (Nat.mul_le_mul_left _ row)
  have strict := Nat.pow_lt_pow_left price (show 2*k ≠ 0 by omega)
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul] at strict
  exact not_lt_of_ge upper strict

/-- The order check for the stride turns a repeated power into a lower
bound on the number of possible quotients left by common coordinates. -/
theorem power_gap {G : Type*} [Group G] {g : G} {L d x y : ℤ} {Q H : ℕ}
    (dp : 0 < d) (stride : L = d*Q) (div : d ∣ x-y) (ne : x ≠ y)
    (span : |x-y| < L) (repeatKey : g^x=g^y)
    (guard : ∀ h : ℕ, 0 < h → h ≤ H → (g^L)^h ≠ 1) : H < Q := by
  obtain ⟨z,hz⟩ := div
  have pos : 0 < z.natAbs := by
    apply Int.natAbs_pos.mpr
    intro eq
    rw [eq,mul_zero] at hz
    exact ne (sub_eq_zero.mp hz)
  have short : z.natAbs < Q := by
    rw [hz,abs_mul,abs_of_pos dp,stride] at span
    have h := lt_of_mul_lt_mul_left span dp.le
    rw [←Int.natCast_natAbs] at h
    exact_mod_cast h
  have kill : (g^L)^z=1 := by
    rw [←zpow_mul,show L*z = (x-y)*Q by rw [stride,hz];ring,zpow_mul,zpow_sub,
      repeatKey,mul_inv_cancel,one_zpow]
  have ret : (g^L)^z.natAbs=1 := by
    rw [←zpow_natCast,Int.natCast_natAbs]
    rcases le_total 0 z with p|p
    · rwa [abs_of_nonneg p]
    · rw [abs_of_nonpos p,zpow_neg,kill,inv_one]
  exact lt_of_not_ge (fun e => guard z.natAbs pos (short.le.trans e) ret)

/-- At each unchanged bit, supply its common residue. The joint
congruence at base is separate (24 in the application). -/
theorem code_gap {G : Type*} [Group G] (T : Finset κ) (w : κ → ℕ)
    (bits : ι → κ → Bool) {g : G} {x y : ι} {X Y base L : ℤ} {B H : ℕ}
    (pos : ∀ r ∈ T, 0 < w r) (bp : 0 < base)
    (cop : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → IsCoprime (w i:ℤ) (w j:ℤ))
    (cp : ∀ i ∈ T, IsCoprime base (w i:ℤ))
    (stride : L = base * ((B:ℤ)*∏ r ∈ T, (w r:ℤ)))
    (signs : ∀ r ∈ T, bits x r = bits y r → (w r:ℤ) ∣ X-Y)
    (common : base ∣ X-Y) (ne : X ≠ Y) (span : |X-Y| < L)
    (repeatKey : g^X=g^Y)
    (guard : ∀ h : ℕ, 0 < h → h ≤ H → (g^L)^h ≠ 1) :
    H < B * distance T w bits x y := by
  classical
  let A := T.filter fun r => bits x r = bits y r
  let U := ∏ r ∈ A, (w r:ℤ)
  have up : 0 < U := by
    exact prod_pos fun r hr => by exact_mod_cast pos r (mem_filter.mp hr).1
  have div : U ∣ X-Y := by
    apply prod_dvd_of_coprime
    · exact fun i hi j hj ne => cop i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 ne
    · exact fun r hr => signs r (mem_filter.mp hr).1 (mem_filter.mp hr).2
  have bc : IsCoprime base U := IsCoprime.prod_right (fun r hr => cp r (mem_filter.mp hr).1)
  apply power_gap (mul_pos bp up) _ (bc.mul_dvd common div) ne span repeatKey guard
  have factor : U*(distance T w bits x y:ℤ) = ∏ r ∈ T, (w r:ℤ) := by
    unfold distance
    rw [←prod_filter (fun r => bits x r ≠ bits y r),Nat.cast_prod]
    exact prod_filter_mul_prod_filter_not T (fun r => bits x r = bits y r) _
  rw [stride,Nat.cast_mul,←factor]
  ring

/-- The selected translation adjusts the square relation by a term
that is fixed for the same local sign and the same orientation. -/
theorem lifted {r m C K δ s η : ℤ} (rm : r ∣ m) (disc : C^2-K=m^2*δ)
    (move : r ∣ δ-48*C*(s-η)) :
    r^3 ∣ (C-24*m^2*s)^2-K+48*m^2*η*(C-24*m^2*s) := by
  obtain ⟨h,h₁⟩ := rm
  obtain ⟨u,h₂⟩ := move
  subst m
  refine ⟨h^2*(u+24^2*r*h^2*s*(s-2*η)),?_⟩
  linear_combination disc + (r*h)^2*h₂

/-- Two translated bottoms F and G with one common good local sign
agree to the third power. The public η is the same at that prime. -/
theorem cube {r m F G K η : ℤ} (rm : r ∣ m) (same : r ∣ F-G)
    (good : IsCoprime r (2*F))
    (left : r^3 ∣ F^2-K+48*m^2*η*F)
    (right : r^3 ∣ G^2-K+48*m^2*η*G) :
    r^3 ∣ F-G := by
  have adj : r ∣ F+G+48*m^2*η-2*F := by
    convert (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (rm.trans (dvd_pow_self m (by decide : 2 ≠ 0))) 48) η).sub same using 1
    ring
  have cop : IsCoprime r (F+G+48*m^2*η) := by
    obtain ⟨v,hv⟩ := adj
    obtain ⟨x,y,h⟩ := good
    exact ⟨x-y*v,y,by linear_combination h + y*hv⟩
  apply cop.pow_left.dvd_of_dvd_mul_right
  convert left.sub right using 1
  ring

/-- Combine the coordinate congruences, the order check and the
binary disagreement bound for one fiber of the giant-power map. -/
theorem fiber {G : Type*} [Group G] (S : Finset ι) (T : Finset κ)
    (w : κ → ℕ) (bits : ι → κ → Bool) (X : ι → ℤ)
    {g : G} {base L : ℤ} {B H k : ℕ} (kp : 0 < k)
    (pos : ∀ r ∈ T, 0 < w r) (bp : 0 < base)
    (cop : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → IsCoprime (w i:ℤ) (w j:ℤ))
    (cp : ∀ i ∈ T, IsCoprime base (w i:ℤ))
    (stride : L = base * ((B:ℤ)*∏ r ∈ T, (w r:ℤ)))
    (signs : ∀ x ∈ S, ∀ y ∈ S, ∀ r ∈ T, bits x r = bits y r → (w r:ℤ) ∣ X x-X y)
    (common : ∀ x ∈ S, ∀ y ∈ S, base ∣ X x-X y)
    (ne : Set.InjOn X ↑S) (span : ∀ x ∈ S, ∀ y ∈ S, |X x-X y| < L)
    (repeatKey : ∀ x ∈ S, ∀ y ∈ S, g^(X x)=g^(X y))
    (guard : ∀ h : ℕ, 0 < h → h ≤ H → (g^L)^h ≠ 1)
    (price : B^(2*k+1) * (∏ r ∈ T, w r)^(k+1) < H^(2*k+1)) :
    S.card ≤ 2*k := by
  apply multiplicity S T w bits kp pos price
  intro x hx y hy diff
  exact (code_gap T w bits pos bp cop cp stride (signs x hx y hy) (common x hx y hy)
    (fun eq => diff (ne hx hy eq)) (span x hx y hy) (repeatKey x hx y hy) guard).le

/-- The factor B collects any radices not controlled by an equal sign.
Only its upper bound and the entire period Q need to be priced. -/
theorem price_from_total {B W Q A H k : ℕ} (tot : B*W=Q) (bound : B ≤ A)
    (test : A^k*Q^(k+1) < H^(2*k+1)) :
    B^(2*k+1)*W^(k+1) < H^(2*k+1) := by
  calc
    _ = B^k*Q^(k+1) := by
      rw [←tot,mul_pow,←mul_assoc,←pow_add,show 2*k+1=k+(k+1) by omega]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bound _)
    _ < _ := test

set_option exponentiation.threshold 4096

/-- Use exactly the modulus, selected period and weight cap of the search. -/
abbrev modulus := TiltedSwap.modulus
abbrev period := TiltedSwap.period

theorem prices :
    period * (5*7*11*13) = modulus ∧ 24*TiltedSwap.radius < 2^206 ∧
    (modulus^2)^24 < ((2:ℕ)^413)^47 ∧
    ((modulus/311)^2)^13 < ((2:ℕ)^413)^25 ∧
    (2:ℕ)^54*24 < (2:ℕ)^59 ∧
    (modulus^2)^2 < ((2:ℕ)^540)^3 ∧
    (modulus^2*period)^3 < ((2:ℕ)^760)^5 ∧
    (2^206)^4*(modulus^2*period)^5 < ((2:ℕ)^760)^9 ∧
    450*(2^380+2^380) < (2:ℕ)^390 ∧ 450*2^380 < (2:ℕ)^389 := by
  decide +kernel

/-- A nonzero polynomial representation containing all these powers as
roots pays for the distinct field values. This is a degree statement,
not a lower bound for arbitrary arithmetic circuits. -/
theorem degree_floor {F : Type*} [Field F] [DecidableEq F] (S : Finset ι)
    (key : ι → F) (f : Polynomial F) (nz : f ≠ 0)
    (roots : ∀ i ∈ S, f.eval (key i) = 0)
    {A : ℕ} (limit : ∀ z ∈ S.image key, (S.filter fun i => key i = z).card ≤ A) :
    S.card ≤ A*f.natDegree := by
  have bound : S.card ≤ A*(S.image key).card :=
    card_le_mul_card_image_of_maps_to (fun i hi => mem_image_of_mem key hi) A limit
  have sub : S.image key ⊆ f.roots.toFinset := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr (roots i hi))
  exact bound.trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans
    (f.roots.toFinset_card_le.trans f.card_roots')))

/-- For a fixed slope the factor digits tie exactly where the square
equals the product. At the first other prime the smaller digit fixes
one of the two signs throughout the oriented class. -/
theorem first_digit {r : ℕ} [Fact r.Prime] {j k u v : ZMod r}
    (unit : j*k ≠ 0) (prod : j*k = u*v) (same : j^2 = u^2)
    (lt : j.val < k.val) (other : u.val < v.val) : j = u := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp same.symm with eq|neg
  · exact eq.symm
  have jn := left_ne_zero_of_mul unit
  have kn := right_ne_zero_of_mul unit
  have vn : v = -k := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr jn)
    rw [neg_mul_neg,prod,neg]
  letI : NeZero j := ⟨jn⟩
  letI : NeZero k := ⟨kn⟩
  rw [neg,vn,ZMod.val_neg_of_ne_zero,ZMod.val_neg_of_ne_zero] at other
  omega

end PrimeFactors.TiltedSignCube
