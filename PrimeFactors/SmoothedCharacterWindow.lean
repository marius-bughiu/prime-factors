import PrimeFactors.JacobiEnergy
import PrimeFactors.SquarefreeCharacter
import PrimeFactors.SmoothedJacobi
import PrimeFactors.CharacterWindowRate

/-! A smooth majorant for many simultaneous positive Jacobi readings.
Every original hit has B different representatives in the rectangle.
Neither squarefree decompositions nor character sums are inputs. -/
namespace PrimeFactors.SmoothedCharacterWindow
open Finset CharacterWindowMoment ReciprocalSumCharacter

private def arg (s : ℤ) (step : ℕ) (z : ℕ × ℕ) : ℤ :=
  s + step*((z.1:ℤ)+z.2)

private theorem bill {d r A B C step : ℕ} (s : ℤ) (big : 1 < d)
    (odd : Odd d) (sf : Squarefree d) (stride : step.Coprime d)
    (rad : d ≤ r^2) (fit : A ≤ C^2*B) :
    ∑ z ∈ range A ×ˢ range B, jacobiSym (arg s step z) d ≤ (C:ℤ)*r*B := by
  letI : NeZero d := ⟨by omega⟩
  have good := JacobiEnergy.squarefree big odd sf
  have bound := SmoothedJacobi.box sign good.1 good.2 (s : ZMod d) (step : ZMod d)
    ((ZMod.isUnit_iff_coprime step d).mpr stride) A B
  have eq (x y : ℕ) : jacobiSym (arg s step (x,y)) d =
      sign ((s : ZMod d)+(step:ZMod d)*((x:ZMod d)+(y:ZMod d))) := by
    rw [←sign_cast]
    simp [arg]
  rw [sum_product]
  simp_rw [eq]
  have estimate : (d:ℤ)*A*B ≤ ((C:ℤ)*r*B)^2 := by
    have h := Nat.mul_le_mul_right B (Nat.mul_le_mul rad fit)
    have h' : d*A*B ≤ (C*r*B)^2 := h.trans_eq (by ring)
    exact_mod_cast h'
  exact le_of_sq_le_sq (bound.trans estimate) (by positivity)

private theorem covered {k : ℕ} (D : Fin k → ℕ) {first step len A B : ℕ}
    (pad : len+B ≤ A) :
    (hits D first step len).card * B ≤
      (survivors (range A ×ˢ range B) (fun i z =>
        jacobiSym (arg ((first:ℤ)-step*B) step z) (D i))).card := by
  classical
  rw [←card_range B,←card_product]
  simp only [card_range]
  apply card_le_card_of_injOn (fun z : ℕ×ℕ => (z.1+B-z.2,z.2))
  · rintro ⟨x,y⟩ mem
    obtain ⟨hx,hy⟩ := mem_product.mp mem
    obtain ⟨h,pass⟩ := mem_filter.mp hx
    have xl : x < len := mem_range.mp h
    have yl : y < B := mem_range.mp hy
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),hy⟩,?_⟩
    intro i
    have eq : arg ((first:ℤ)-step*B) step (x+B-y,y) = ((first+step*x:ℕ):ℤ) := by
      simp only [arg,Nat.cast_sub (show y ≤ x+B by omega),Nat.cast_add,Nat.cast_mul]
      ring
    dsimp only
    rw [eq]
    exact pass i
  rintro ⟨x,y⟩ hx ⟨u,v⟩ hu eq
  have yl : y < B := mem_range.mp (mem_product.mp hx).2
  have vl : v < B := mem_range.mp (mem_product.mp hu).2
  simp only [Prod.mk.injEq] at eq ⊢
  omega

/-- Only the coefficients of the padded rectangle, a common square-root
cap for each modulus, and the original period tests have to be checked. -/
theorem row {k : ℕ} (D r : Fin k → ℕ) (first step len A B C : ℕ)
    (three : ∀ i, D i % 4 = 3) (cop : Pairwise fun i j => (D i).Coprime (D j))
    (stride : ∀ i, step.Coprime (D i)) (rad : ∀ i, D i ≤ (r i)^2)
    (bp : 0 < B) (pad : len+B ≤ A) (fit : A ≤ C^2*B) :
    ((hits D first step len).card:ℤ)*(1+(k:ℤ))^2 ≤
      (1+(k:ℤ))*A + C*(2*(∑ i, (r i:ℤ)) +
        (∑ i, (r i:ℤ))^2 - ∑ i, (r i:ℤ)^2) := by
  classical
  obtain ⟨Q,hq,dv,sf,co,sub⟩ := SquarefreeCharacter.family D three cop
  let s : ℤ := first-(step:ℤ)*B
  let W := range A ×ˢ range B
  let f (i : Fin k) (z : ℕ×ℕ) := jacobiSym (arg s step z) (Q i)
  have size (i) : Q i ≤ (r i)^2 :=
    (Nat.le_of_dvd (show 0 < D i by have := three i; omega) (dv i)).trans (rad i)
  have one (i) : 1 < Q i := by have := hq i; omega
  have odd (i) : Odd (Q i) := Nat.odd_iff.mpr (by have := hq i; omega)
  have unit (i) := (stride i).of_dvd_right (dv i)
  have diag (i) (z) (_ : z ∈ W) : (f i z)^2 ≤ 1 := by
    unfold f
    rcases jacobiSym.trichotomy (arg s step z) (Q i) with h|h|h <;> rw [h] <;> decide
  have single (i) : ∑ z ∈ W, f i z ≤ (C:ℤ)*r i*B :=
    bill s (one i) (odd i) (sf i) (unit i) (size i) fit
  have pair (i j) (ne : i ≠ j) : ∑ z ∈ W, f i z*f j z ≤ (C:ℤ)*(r i*r j:ℤ)*B := by
    have sq := (Nat.squarefree_mul (co ne)).mpr ⟨sf i,sf j⟩
    have both : 1 < Q i*Q j := one_lt_mul_of_lt_of_le (one i) (one j).le
    have rad2 : Q i*Q j ≤ (r i*r j)^2 := by rw [mul_pow]; exact Nat.mul_le_mul (size i) (size j)
    simpa only [W,f,jacobiSym.mul_right' _ (by have := one i; omega : Q i ≠ 0)
      (by have := one j; omega : Q j ≠ 0),Nat.cast_mul] using
      bill s both ((odd i).mul (odd j)) sq (Nat.coprime_mul_iff_right.mpr ⟨unit i,unit j⟩) rad2 fit
  have core := finite W f 1 (fun i => (C:ℤ)*r i*B) (fun i j => (C:ℤ)*(r i*r j:ℤ)*B)
    diag single pair
  have counts : ((hits D first step len).card:ℤ)*B ≤ (survivors W f).card := by
    rw [← Nat.cast_mul]
    exact Int.ofNat_le.mpr ((Nat.mul_le_mul_right B (card_le_card (sub first step len))).trans
      (covered Q pad))
  apply le_of_mul_le_mul_right _ (show (0:ℤ)<B by exact_mod_cast bp)
  calc
    _ = ((hits D first step len).card:ℤ)*B*(1+(k:ℤ))^2 := by ring
    _ ≤ (survivors W f).card*(1+(k:ℤ))^2 :=
      mul_le_mul_of_nonneg_right counts (sq_nonneg _)
    _ ≤ _ := core
    _ = _ := by
      rw [square_sum k (fun i => (r i:ℤ))]
      simp only [W,card_product,card_range,Nat.cast_mul,Nat.cast_one,←sum_mul,←mul_sum]
      ring

open TwoCharacterWindow CharacterWindowRate

/-- A single integer comparison controls all sixteen unit lanes, including
their incomplete tails. No published character-sum estimate is assumed. -/
theorem window {k : ℕ} (D r : Fin k → ℕ) (lo hi L A B C scale cap : ℕ)
    (three : ∀ i, D i%4=3) (cop : Pairwise fun i j => (D i).Coprime (D j))
    (stride : ∀ i, Nat.Coprime 60 (D i)) (rad : ∀ i, D i≤(r i)^2)
    (nonempty : lo≤hi) (length : (hi-lo+1)/60=L) (bp : 0 < B)
    (pad : L+1+B ≤ A) (fit : A ≤ C^2*B)
    (numeric : (scale:ℤ)*((1+(k:ℤ))*A + C*(2*(∑ i, (r i:ℤ)) +
      (∑ i, (r i:ℤ))^2 - ∑ i, (r i:ℤ)^2)) ≤ (cap:ℤ)*L*(1+(k:ℤ))^2) :
    scale*passes D lo hi ≤ cap*positions lo hi := by
  rw [passes,positions,Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro w _
  have lens := lengths (r:=w) nonempty
  rw [length] at lens
  have bound := row D r (rowStart lo w) 60 (rowLength lo hi w) A B C
    three cop stride rad bp (by omega) fit
  have low : (L:ℤ) ≤ rowLength lo hi w := by exact_mod_cast lens.1
  have priced := (mul_le_mul_of_nonneg_left bound (show (0:ℤ)≤scale by positivity)).trans numeric
  rw [← mul_assoc] at priced
  have cmp := priced.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left low (show (0:ℤ)≤cap by positivity)) (sq_nonneg _))
  exact_mod_cast le_of_mul_le_mul_right cmp (by positivity : 0 < (1+(k:ℤ))^2)

/-- Integers in the physical interval surviving both the original wheel
and every character. The proof counts an enclosing pair of longer lanes. -/
noncomputable def candidates {k : ℕ} (D : Fin k → ℕ) (lo hi : ℕ) : Finset ℕ := by
  classical
  exact (Icc lo hi).filter fun f => f.Coprime 60 ∧ ∀ i, TwoCharacterWindow.char (D i) f = 1

/-- Inclusion of the unknown smaller factor only requires the checked
negative square witnesses and the ordinary upper factor bound. -/
theorem keep {k n p q M : ℕ} (D : Fin k → ℕ) (eq : n=p*q)
    (pos : 0 < p) (ord : p≤q) (cap : q≤M) (unit : n.Coprime 60)
    (three : ∀ i, D i%4=3) (cop : ∀ i, n.Coprime (D i))
    (root : ∀ i, IsSquare (-(D i : ZMod n))) :
    p ∈ candidates D (lower n M) n.sqrt := by
  have div : p ∣ n := eq ▸ dvd_mul_right p q
  have cp := unit.of_dvd_left div
  have odd := Nat.coprime_two_right.mp (cp.of_dvd_right (by decide : 2 ∣ 60))
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,cp,fun i => ?_⟩
  · have mp := (pos.trans_le ord).trans_le cap
    apply (Nat.div_lt_iff_lt_mul mp).mpr
    rw [eq]
    exact (Nat.sub_lt (Nat.mul_pos pos (pos.trans_le ord)) (by decide)).trans_le
      (Nat.mul_le_mul_left _ cap)
  · rw [eq]
    exact Nat.le_sqrt.mpr (Nat.mul_le_mul_left p ord)
  exact ReciprocalDivisorClasses.divisor (three i) odd div ((cop i).of_dvd_left div).symm (root i)

private def start (lo a : ℕ) := lo+(a+6-lo%6)%6

private theorem split_six {k : ℕ} (D : Fin k → ℕ) (lo hi len : ℕ)
    (enough : (hi-lo)/6 < len) :
    (candidates D lo hi).card ≤
      (CharacterWindowMoment.hits D (start lo 1) 6 len).card +
      (CharacterWindowMoment.hits D (start lo 5) 6 len).card := by
  classical
  let lane (a : ℕ) := (CharacterWindowMoment.hits D (start lo a) 6 len).image
    (fun j => start lo a + 6*j)
  have sub : candidates D lo hi ⊆ lane 1 ∪ lane 5 := by
    intro x hx
    obtain ⟨h,unit,pass⟩ := mem_filter.mp hx
    obtain ⟨below,above⟩ := mem_Icc.mp h
    have cp := unit.of_dvd_right (by decide : 6 ∣ 60)
    have small : (x%6).Coprime 6 := by
      show (x%6).gcd 6 = 1
      rw [←Nat.gcd_rec,Nat.gcd_comm]
      exact cp
    have choices : ∀ t : Fin 6, t.val.Coprime 6 → t.val = 1 ∨ t.val = 5 := by decide
    have locate (a : ℕ) (ha : x%6=a) : x ∈ lane a := by
      have eq : start lo a + 6*((x-lo)/6) = x := by unfold start; omega
      refine mem_image.mpr ⟨(x-lo)/6,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,eq⟩
      intro i
      change TwoCharacterWindow.char (D i) (start lo a + 6*((x-lo)/6)) = 1
      rw [eq]
      exact pass i
    exact mem_union.mpr ((choices ⟨x%6,by omega⟩ small).imp (locate 1) (locate 5))
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))

/-- Discard the condition at five when estimating the numerator only.
Two longer progressions can cost less total correlation error than sixteen
short ones. The denominator remains the original unit positions mod 60. -/
theorem two_lanes {k : ℕ} (D r : Fin k → ℕ) (lo hi len A B C scale cap : ℕ)
    (three : ∀ i, D i%4=3) (cop : Pairwise fun i j => (D i).Coprime (D j))
    (stride : ∀ i, Nat.Coprime 6 (D i)) (rad : ∀ i, D i≤(r i)^2)
    (enough : (hi-lo)/6 < len) (bp : 0 < B) (pad : len+B ≤ A) (fit : A ≤ C^2*B)
    (numeric : (scale:ℤ)*(2*((1+(k:ℤ))*A + C*(2*(∑ i, (r i:ℤ)) +
      (∑ i, (r i:ℤ))^2 - ∑ i, (r i:ℤ)^2))) ≤
        (cap:ℤ)*positions lo hi*(1+(k:ℤ))^2) :
    scale*(candidates D lo hi).card ≤ cap*positions lo hi := by
  have outer := split_six D lo hi len enough
  have upper := (Nat.cast_le (α:=ℤ)).mpr outer
  rw [Nat.cast_add] at upper
  have budget := mul_le_mul_of_nonneg_right upper (sq_nonneg (1+(k:ℤ)))
  rw [add_mul] at budget
  have left := row D r (start lo 1) 6 len A B C three cop stride rad bp pad fit
  have right := row D r (start lo 5) 6 len A B C three cop stride rad bp pad fit
  have both := budget.trans (add_le_add left right)
  rw [←two_mul] at both
  have priced := (mul_le_mul_of_nonneg_left both (show (0:ℤ)≤scale by positivity)).trans numeric
  rw [←mul_assoc] at priced
  exact_mod_cast le_of_mul_le_mul_right priced (by positivity : 0 < (1+(k:ℤ))^2)

end PrimeFactors.SmoothedCharacterWindow
