import PrimeFactors.FixedRatioDyadicExample
import PrimeFactors.WeightedEndpointOtherAllocations

/-!
# Best possible straight-line prediction on three certified 2,048-bit inputs

For three increasing abscissas, the optimum maximum vertical error is half
the absolute residual at the middle point above the chord through the outer
points. The certificate below checks all 64 choices of proper multiplier-six
labels on the three existing public inputs, with their original decimal products.
-/
namespace PrimeFactors.AffineProductControls
open FixedRatioDyadicExample
open Finset
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

def determinant (x y z a b c : ℝ) := (z-x)*b-(z-y)*a-(y-x)*c

/-- Any radius enclosing all three errors also encloses half the middle chord residual. -/
theorem necessary {x y z a b c α β R : ℝ} (xy : x≤y) (yz : y≤z)
    (e₀ : |a-(α*x+β)|≤R) (e₁ : |b-(α*y+β)|≤R) (e₂ : |c-(α*z+β)|≤R) :
    |determinant x y z a b c|≤2*(z-x)*R := by
  have d : determinant x y z a b c =
      (z-x)*(b-(α*y+β))+(-((z-y)*(a-(α*x+β))) - (y-x)*(c-(α*z+β))) := by
    unfold determinant; ring
  have n1 : 0≤z-x := sub_nonneg.mpr (xy.trans yz)
  have n2 : 0≤z-y := sub_nonneg.mpr yz
  have n3 : 0≤y-x := sub_nonneg.mpr xy
  have sides := abs_sub (-((z-y)*(a-(α*x+β)))) ((y-x)*(c-(α*z+β)))
  rw [abs_neg] at sides
  rw [d]
  calc _ ≤ |(z-x)*(b-(α*y+β))|+(|(z-y)*(a-(α*x+β))|+|(y-x)*(c-(α*z+β))|) := by
         exact (abs_add_le ..).trans (add_le_add_left sides _)
       _ ≤ (z-x)*R+((z-y)*R+(y-x)*R) := by
         rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg n1,abs_of_nonneg n2,abs_of_nonneg n3]
         exact add_le_add (mul_le_mul_of_nonneg_left e₁ n1)
           (add_le_add (mul_le_mul_of_nonneg_left e₀ n2) (mul_le_mul_of_nonneg_left e₂ n3))
       _ = _ := by ring

/-- Translate the chord through the outside points by half the middle residual.
All three absolute errors then equal the sharp lower bound. -/
theorem attainable {x y z a b c : ℝ} (xz : x<z) :
    let R := |determinant x y z a b c|/(2*(z-x))
    ∃ α β : ℝ, |a-(α*x+β)|=R ∧ |b-(α*y+β)|=R ∧ |c-(α*z+β)|=R := by
  let m := (c-a)/(z-x)
  let e := determinant x y z a b c/(2*(z-x))
  have non : z-x≠0 := (sub_pos.mpr xz).ne'
  have magnitude : |e|=|determinant x y z a b c|/(2*(z-x)) := by
    rw [abs_div,abs_of_pos (mul_pos (by norm_num) (sub_pos.mpr xz))]
  refine ⟨m,a-m*x+e,?_,?_,?_⟩
  · rw [show a-(m*x+(a-m*x+e))= -e by ring,abs_neg,magnitude]
  · rw [show b-(m*y+(a-m*x+e))=e by dsimp [m,e,determinant]; field_simp; ring,magnitude]
  · rw [show c-(m*z+(a-m*x+e))= -e by dsimp only [m]; field_simp; ring,abs_neg,magnitude]

/-- The first input has the originally certified row hit, the middle input the
nonsquare endpoint, and the last input the second correct endpoint decode. -/
private theorem order : supplied<missInput ∧ missInput<sameInput := by decide +kernel

private def contrast (a b c : ℕ) : ℤ :=
  ((sameInput:ℤ)-supplied)*b-((sameInput:ℤ)-missInput)*a-((missInput:ℤ)-supplied)*c

private def twiceWidth : ℤ := 2*((sameInput:ℤ)-supplied)

private theorem real_contrast (a b c : ℕ) :
    (contrast a b c:ℝ)=determinant supplied missInput sameInput a b c := by
  simp only [contrast,determinant,Int.cast_sub,Int.cast_mul,Int.cast_natCast]

/-- The four alternative sums arising from proper factorizations of 6pq. -/
noncomputable def labels (p q : ℕ) : Finset ℕ := {3*p+2*q,2*p+3*q,6*p+q,p+6*q}

theorem label_of_proper {p q x y : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (prod : x*y=6*(p*q)) (nontrivial : 1<(p*q).gcd x) (proper : (p*q).gcd x<p*q) :
    x+y∈labels p q := by
  obtain h|⟨a,b,alt,h⟩ := WeightedEndpointOtherAllocations.proper_allocations pp qp ne prod nontrivial proper
  · simp [labels,h]
  rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [labels,h]

/-- Integer certificate covering every one of the 4 × 4 × 4 choices. -/
theorem all_allocations :
    ∀ a∈labels p q, ∀ b∈labels missP missQ, ∀ c∈labels sameP q,
      twiceWidth*2^1016 < |contrast a b c| := by decide +kernel

private theorem ordinary_certificate :
    twiceWidth*2^1017 < |contrast (p+q) (missP+missQ) (sameP+q)| ∧
      |contrast (p+q) (missP+missQ) (sameP+q)| < twiceWidth*2^1018 := by decide +kernel

private theorem oriented_certificate :
    |contrast (3*p+2*q) (3*missP+2*missQ) (3*sameP+2*q)| < twiceWidth*2^1017 := by decide +kernel

private theorem misses {k a b c : ℕ} (area : twiceWidth*2^k < |contrast a b c|) (α β : ℝ) :
    (2:ℝ)^k < |a-(α*supplied+β)| ∨ (2:ℝ)^k < |b-(α*missInput+β)| ∨ (2:ℝ)^k < |c-(α*sameInput+β)| := by
  by_contra! fit
  have cap := necessary (by exact_mod_cast order.1.le) (by exact_mod_cast order.2.le) fit.1 fit.2.1 fit.2.2
  rw [←real_contrast] at cap
  have integer : |contrast a b c| ≤ twiceWidth*2^k := by
    dsimp only [twiceWidth]
    exact_mod_cast cap
  exact (not_le_of_gt area) integer

/-- Even after choosing the best allocation separately on each input,
a single line misses at least one true splitting label by more than 2^1016. -/
theorem proper_misses (α β : ℝ) {a b c : ℕ} (ha : a∈labels p q) (hb : b∈labels missP missQ)
    (hc : c∈labels sameP q) :
    (2:ℝ)^1016 < |a-(α*supplied+β)| ∨ (2:ℝ)^1016 < |b-(α*missInput+β)| ∨
      (2:ℝ)^1016 < |c-(α*sameInput+β)| := misses (all_allocations a ha b hb c hc) α β

/-- For the ordinary sum the obstruction is larger. -/
theorem ordinary_misses (α β : ℝ) :
    (2:ℝ)^1017 < |((p+q:ℕ):ℝ)-(α*supplied+β)| ∨
    (2:ℝ)^1017 < |((missP+missQ:ℕ):ℝ)-(α*missInput+β)| ∨
    (2:ℝ)^1017 < |((sameP+q:ℕ):ℝ)-(α*sameInput+β)| := misses ordinary_certificate.1 α β

private theorem achievable {k a b c : ℕ} (area : |contrast a b c|<twiceWidth*2^k) :
    ∃ α β : ℝ, |a-(α*supplied+β)|<2^k ∧ |b-(α*missInput+β)|<2^k ∧ |c-(α*sameInput+β)|<2^k := by
  have xz : (supplied:ℝ)<sameInput := by exact_mod_cast order.1.trans order.2
  obtain ⟨α,β,e₀,e₁,e₂⟩ := attainable (y:=(missInput:ℝ)) (a:=(a:ℝ)) (b:=(b:ℝ)) (c:=(c:ℝ)) xz
  refine ⟨α,β,e₀.trans_lt ?_,e₁.trans_lt ?_,e₂.trans_lt ?_⟩
  all_goals
    apply (div_lt_iff₀ (mul_pos (by norm_num) (sub_pos.mpr xz))).mpr
    rw [←real_contrast,mul_comm ((2:ℝ)^k)]
    dsimp only [twiceWidth] at area
    exact_mod_cast area

theorem ordinary_attainable : ∃ α β : ℝ,
    |((p+q:ℕ):ℝ)-(α*supplied+β)|<2^1018 ∧ |((missP+missQ:ℕ):ℝ)-(α*missInput+β)|<2^1018 ∧
    |((sameP+q:ℕ):ℝ)-(α*sameInput+β)|<2^1018 := achievable ordinary_certificate.2

theorem oriented_attainable : ∃ α β : ℝ,
    |((3*p+2*q:ℕ):ℝ)-(α*supplied+β)|<2^1017 ∧ |((3*missP+2*missQ:ℕ):ℝ)-(α*missInput+β)|<2^1017 ∧
    |((3*sameP+2*q:ℕ):ℝ)-(α*sameInput+β)|<2^1017 := achievable oriented_certificate

end PrimeFactors.AffineProductControls
