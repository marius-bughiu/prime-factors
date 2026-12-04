import PrimeFactors.QuadraticCollisionRows
import PrimeFactors.MaskedRelations
import Mathlib.RingTheory.Coprime.Lemmas

/-! Local signs of stationary quadratic-row intercepts lift from a modulus to
its square. Chinese remaindering reconstructs any signed lane's intercept up
to an integral translation of the paired baby exponent. -/

namespace PrimeFactors.CollisionInterceptSigns

open QuadraticCollisionRows

/-- Here `d=t*N` for a collision row with public slope `t`. -/
def InterceptAt (r a d j B : ℤ) : Prop := r^2 ∣ j*B+a*j^2+d

theorem of_row {N m j a b c t : ℤ} (row : Encodes N m j a b c t) :
    InterceptAt m a (t*N) j (intercept m j a b) := by
  refine ⟨c,?_⟩
  unfold Encodes at row
  unfold intercept
  linear_combination -row

theorem restrict {r m a d j B : ℤ} (divides : r ∣ m) (h : InterceptAt m a d j B) :
    InterceptAt r a d j B := (pow_dvd_pow_of_dvd divides 2).trans h

/-- The derivative `B+2aj` vanishes modulo `r`. This is the reason the
intercept stays fixed modulo the square when a lane moves by a multiple of r. -/
theorem derivative {r a d j B : ℤ} (unit : IsCoprime r j) (slope : r ∣ d-a*j^2)
    (ref : InterceptAt r a d j B) : r ∣ B+2*a*j := by
  obtain ⟨x,hx⟩ := ref
  obtain ⟨y,hy⟩ := slope
  exact unit.dvd_of_dvd_mul_left ⟨r*x-y,by linear_combination hx-hy⟩

theorem same {r a d j k B C : ℤ} (unit : IsCoprime r j) (slope : r ∣ d-a*j^2)
    (ref : InterceptAt r a d j B) (other : InterceptAt r a d k C)
    (lane : j ≡ k [ZMOD r]) : B ≡ C [ZMOD r^2] := by
  obtain ⟨w,rfl⟩ := Int.modEq_iff_add_fac.mp lane
  obtain ⟨v,hv⟩ := derivative unit slope ref
  obtain ⟨x,hx⟩ := ref
  obtain ⟨y,hy⟩ := other
  apply Int.modEq_of_dvd
  apply (show IsCoprime (r^2) (j+r*w) from (unit.add_mul_left_right w).pow_left).dvd_of_dvd_mul_left
  exact ⟨y-x-w*(v+a*w),by linear_combination hy-hx-r*w*hv⟩

/-- Reversing the lane sign reverses its intercept at the squared modulus. -/
theorem signed {r a d j k B C e : ℤ} (sign : e=1 ∨ e= -1) (unit : IsCoprime r j)
    (slope : r ∣ d-a*j^2) (ref : InterceptAt r a d j B) (other : InterceptAt r a d k C)
    (lane : e*j ≡ k [ZMOD r]) : e*B ≡ C [ZMOD r^2] := by
  rcases sign with rfl|rfl
  · simpa only [one_mul] using same unit slope ref other (by simpa only [one_mul] using lane)
  · simp only [neg_one_mul] at lane ⊢
    apply same unit.neg_right (by simpa only [neg_sq] using slope) _ other lane
    simpa only [InterceptAt,neg_mul_neg,neg_sq] using ref

/-- CRT support means a component has value B on its own squared modulus
and zero on every other squared modulus. -/
def Supported {ι : Type*} [DecidableEq ι] (r C : ι → ℤ) (B : ℤ) : Prop :=
  ∀ i j, C j ≡ (if i=j then B else 0) [ZMOD (r i)^2]

/-- Using Bézout with the product of the other components constructs such
pieces for every reference intercept. -/
theorem exists_supported {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℤ}
    (cop : Pairwise fun i j => IsCoprime (r i) (r j)) (B : ℤ) :
    ∃ C, Supported r C B := by
  classical
  let P (i : ι) := ∏ k ∈ Finset.univ.erase i, (r k)^2
  have bez (i : ι) : IsCoprime ((r i)^2) (P i) :=
    IsCoprime.prod_right fun j hj => ((cop (Finset.ne_of_mem_erase hj).symm).pow_left).pow_right
  choose x y eq using bez
  refine ⟨fun j => B*y j*P j,?_⟩
  intro i j
  by_cases sameIndex : i=j
  · subst j
    rw [if_pos rfl,Int.modEq_iff_dvd]
    exact ⟨B*x i,by linear_combination -B*(eq i)⟩
  · rw [if_neg sameIndex,Int.modEq_zero_iff_dvd]
    exact (Finset.dvd_prod_of_mem (fun k => (r k)^2)
      (Finset.mem_erase.mpr ⟨sameIndex,Finset.mem_univ _⟩)).trans (dvd_mul_left _ _)

private theorem sum_congr_mod {ι : Type*} (I : Finset ι) (m : ℤ) (f g : ι → ℤ)
    (h : ∀ i ∈ I, f i ≡ g i [ZMOD m]) :
    (∑ i ∈ I, f i) ≡ (∑ i ∈ I, g i) [ZMOD m] := by
  rw [Int.modEq_iff_dvd,←Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i hi => (h i hi).dvd

/-- CRT reassembly determines the shift exactly over the integers. -/
theorem assemble {ι : Type*} [Fintype ι] [DecidableEq ι] {r C : ι → ℤ} {B B' m : ℤ}
    (product : m=∏ i, r i) (cop : Pairwise fun i j => IsCoprime (r i) (r j))
    (pieces : Supported r C B) (e : ι → ℤ)
    (locals : ∀ i, e i*B ≡ B' [ZMOD (r i)^2]) :
    ∃ z : ℤ, (∑ i, e i*C i)-B'=m^2*z := by
  have onComponent (i : ι) : (r i)^2 ∣ (∑ j, e j*C j)-B' := by
    have totals := sum_congr_mod Finset.univ ((r i)^2) _ _
      (fun j _ => (pieces i j).mul_left (e j))
    simp [mul_ite] at totals
    exact (totals.trans (locals i)).symm.dvd
  rw [product,←Finset.prod_pow]
  exact Fintype.prod_dvd_of_coprime (fun i j ne => ((cop ne).pow_left).pow_right) onComponent

/-- Combine actual encoded rows, sharing `a,t`, with local lane signs. -/
theorem signed_rows {ι : Type*} [Fintype ι] [DecidableEq ι] {r C e : ι → ℤ}
    {N m j k a b c b' c' t : ℤ} (product : m=∏ i, r i)
    (cop : Pairwise fun i j => IsCoprime (r i) (r j)) (unit : ∀ i, IsCoprime (r i) j)
    (ref : Encodes N m j a b c t) (other : Encodes N m k a b' c' t)
    (pieces : Supported r C (intercept m j a b)) (sign : ∀ i, e i=1 ∨ e i= -1)
    (lane : ∀ i, e i*j ≡ k [ZMOD r i]) :
    ∃ z : ℤ, (∑ i, e i*C i)-intercept m k a b'=m^2*z := by
  have divides (i : ι) : r i ∣ m := product ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  apply assemble product cop pieces
  intro i
  have slope : m ∣ t*N-a*j^2 := ⟨m*c-j*b,by unfold Encodes at ref; linear_combination -ref⟩
  exact signed (sign i) (unit i) ((divides i).trans slope)
    (restrict (divides i) (of_row ref)) (restrict (divides i) (of_row other)) (lane i)

/-- Exponentiating the supported intercept components once allows a signed
combination to use ordinary products of their powers or inverses. -/
theorem signed_power {ι G : Type*} [CommGroup G] (I : Finset ι) (g : G) (L : ℤ)
    (e C : ι → ℤ) :
    g^(L+∑ i ∈ I, e i*C i)=g^L*∏ i ∈ I, (g^(C i))^(e i) := by
  classical
  rw [zpow_add]
  congr 1
  induction I using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    rw [Finset.sum_insert hj,Finset.prod_insert hj,zpow_add,ih,mul_comm (e j),zpow_mul]

/-- At nonzero modulus the shift is the ordinary integer quotient. -/
theorem translation {S B m z : ℤ} (nonzero : m≠0) (shift : S-B=m^2*z) :
    (S-B)/m^2=z := by
  rw [shift,Int.mul_ediv_cancel_left _ (pow_ne_zero 2 nonzero)]

/-- The signed sum S replaces the chosen intercept B. Adding the translation
to the baby index preserves the giant-to-baby group element exactly. -/
theorem translated_ratio {G : Type*} [Group G] (g : G) {S B m z : ℤ}
    (shift : S-B=m^2*z) (L i : ℤ) :
    g^(L+S) / g^(m^2*(i+z)) = g^(L+B) / g^(m^2*i) := by
  rw [div_eq_mul_inv,div_eq_mul_inv,←zpow_sub,←zpow_sub]
  congr 1
  linear_combination shift

theorem translated_gcd {n : ℕ} [NeZero n] (g : (ZMod n)ˣ) {S B m z : ℤ}
    (shift : S-B=m^2*z) (L i : ℤ) :
    Nat.gcd ((↑(g^(L+S)) - ↑(g^(m^2*(i+z))) : ZMod n).val) n =
      Nat.gcd ((↑(g^(L+B)) - ↑(g^(m^2*i)) : ZMod n).val) n := by
  have left : g^(L+S)=g^(m^2*z)*g^(L+B) := by
    rw [← zpow_add]
    congr 1
    omega
  have right : g^(m^2*(i+z))=g^(m^2*z)*g^(m^2*i) := by
    rw [←zpow_add]
    congr 1
    ring
  rw [left,right,Units.val_mul,Units.val_mul]
  exact maskedRelations_unit_gcd _ _ _

/-- At scale X=6 the centered row has (b,c)=(2,27), while the canonical
intercept 23 moves the giant at base two from 60 to 120 modulo 221. The
paired baby changes from 8 to 16 and both differences reveal 13. -/
theorem control : Encodes 221 5 3 2 2 27 3 ∧ Encodes 221 5 3 2 7 30 3 ∧
    2*|3*27+5*2*(6:ℤ)^2| < 3^2+5^2*6^2 ∧
    intercept 5 3 2 2= -2 ∧ intercept 5 3 2 7=23 ∧
    (2:ZMod 221)^663=60 ∧ (2:ZMod 221)^688=120 ∧
    (2:ZMod 221)^75=8 ∧ (2:ZMod 221)^100=16 ∧
    Nat.gcd (60-8) 221=13 ∧ Nat.gcd (120-16) 221=13 := by
  unfold Encodes intercept
  decide +kernel

end PrimeFactors.CollisionInterceptSigns
