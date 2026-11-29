import PrimeFactors.DivisorGridControls
import Mathlib.NumberTheory.Primorial

/-! Bounding the true divisor-sum mass of numbers whose cofactor, after
removing all powers of two and three, is one or a prime. -/
namespace PrimeFactors.WheelKnownDivisorMass
open Finset DivisorGridControls
open ArithmeticFunction (sigma)
set_option exponentiation.threshold 8192
noncomputable section
open scoped Classical

/-- Total divisor sums of the degrees certified by the two-prime wheel. -/
def known (D : ℕ) : ℕ := ∑ n ∈ (Icc 1 D).filter wheel23, sigma 1 n

private def cores (Y : ℕ) := (Icc 1 Y).filter (fun q => q.Coprime 6 ∧ (q=1 ∨ q.Prime))
private def primeMass (Y : ℕ) : ℕ := ∑ q ∈ cores Y, (q+1)

private theorem primeMass_easy (Y : ℕ) : primeMass Y ≤ 2*Y^2 := by
  have count : (cores Y).card ≤ Y :=
    (card_le_card (filter_subset ..)).trans_eq (by simp)
  have bd : primeMass Y ≤ ∑ _q ∈ cores Y, (Y+1) := by
    apply sum_le_sum
    intro q hq
    exact Nat.succ_le_succ (mem_Icc.mp (mem_filter.mp hq).1).2
  by_cases z : Y=0
  · simp [z,primeMass,cores]
  simp only [sum_const,nsmul_eq_mul] at bd
  exact bd.trans ((Nat.mul_le_mul_right _ count).trans (by nlinarith [Nat.one_le_iff_ne_zero.mpr z]))

/-- Counting primes above 2^1920 by their product costs at most Y/960
such primes. The sum of every smaller candidate contributes at most 2^3840. -/
private theorem primeMass_large {Y : ℕ} (large : 2^1985 ≤ Y) :
    950 * primeMass Y ≤ Y^2 := by
  let Q := (cores Y).filter (fun q => 2^1920 ≤ q)
  have sub : Q ⊆ (range (Y+1)).filter Nat.Prime := by
    intro q hq
    obtain ⟨hq,lower⟩ := mem_filter.mp hq
    obtain ⟨band,_,h|h⟩ := mem_filter.mp hq
    · omega
    · exact mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp band).2; omega),h⟩
  have product : (2^1920)^Q.card ≤ primorial Y := by
    calc
      _ = ∏ _q ∈ Q, 2^1920 := by simp
      _ ≤ ∏ q ∈ Q, q := prod_le_prod' (fun q hq => (mem_filter.mp hq).2)
      _ ≤ primorial Y := prod_le_prod_of_subset_of_one_le' sub
        (fun q hq _ => (mem_filter.mp hq).2.one_lt.le)
  have pw := product.trans (primorial_le_4_pow Y)
  rw [←pow_mul,show 4^Y = 2^(2*Y) by rw [pow_mul]; norm_num] at pw
  have card := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp pw
  let lower := (cores Y).filter (fun q => ¬2^1920 ≤ q)
  have short : lower ⊆ range (2^1920) :=
    fun q hq => mem_range.mpr (lt_of_not_ge (mem_filter.mp hq).2)
  have hsmall : ∑ q ∈ lower, (q+1) ≤ (2^1920)^2 := by
    have h := sum_le_sum (s:=lower) (g:=fun _ => 2^1920)
      (fun q hq => Nat.succ_le_of_lt (mem_range.mp (short hq)))
    simpa [pow_two] using h.trans ((by simp : (∑ _q ∈ lower, 2^1920) = lower.card*(2^1920)).le.trans
      (Nat.mul_le_mul_right _ ((card_le_card short).trans_eq (card_range _))))
  have big : ∑ q ∈ Q, (q+1) ≤ Q.card*(Y+1) := by
    simpa using sum_le_sum (s:=Q) (g:=fun _ => Y+1) (fun q hq =>
      Nat.succ_le_succ ((mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).2))
  have parts := (cores Y).sum_filter_add_sum_filter_not (fun q => 2^1920 ≤ q) (fun q => q+1)
  change (∑ q ∈ Q,(q+1)) + (∑ q ∈ lower,(q+1)) = primeMass Y at parts
  have ce : 960*Q.card ≤ Y := by omega
  have highprod := Nat.mul_le_mul_right (Y+1) ce
  have tiny : 950*960*((2^1920)^2) ≤ Y^2 := (by decide +kernel :
    950*960*((2^1920)^2) ≤ (2^1985)^2).trans (Nat.pow_le_pow_left large _)
  have dim : 950*Y ≤ 9*Y^2 := by nlinarith [Nat.mul_le_mul_right Y large]
  nlinarith only [parts,big,hsmall,highprod,tiny,dim]

private def twoWeight (i : ℕ) : ℝ := if i=0 then 1 else 2*(1/2:ℝ)^i
private def threeWeight (j : ℕ) : ℝ := (3/2)*(1/3:ℝ)^j
private def scale (i j : ℕ) : ℕ := 2^i*3^j

private theorem geo {x : ℝ} (nn : 0≤x) (lt : x<1) (n : ℕ) :
    ∑ i ∈ range n, x^i ≤ 1/(1-x) := by
  apply (le_div_iff₀ (by linarith)).mpr
  nlinarith only [geom_sum_mul x n,pow_nonneg nn n]

private theorem geom_tail {x : ℝ} (nn : 0≤x) (lt : x<1) (n cutoff : ℕ) :
    ∑ i ∈ range n, (if cutoff ≤ i then x^i else 0) ≤ x^cutoff/(1-x) := by
  rw [←sum_filter,show (range n).filter (fun i => cutoff ≤ i)=Ico cutoff n by ext; simp [and_comm]]
  rw [sum_Ico_eq_sum_range]
  simp_rw [pow_add,←mul_sum]
  simpa [div_eq_mul_inv,mul_assoc] using
    mul_le_mul_of_nonneg_left (geo nn lt (n-cutoff)) (pow_nonneg nn cutoff)

private theorem two_sum (n : ℕ) : ∑ i ∈ range n, twoWeight i ≤ 3 := by
  cases n with
  | zero => norm_num
  | succ n =>
    rw [sum_range_succ']
    have h : ∀ j, twoWeight (j+1)=(1/2:ℝ)^j := by
      intro j
      simp only [twoWeight,Nat.add_one_ne_zero,if_false,pow_succ]
      ring
    simp_rw [h]
    have := geo (by norm_num : (0:ℝ)≤1/2) (by norm_num) n
    norm_num [twoWeight] at this ⊢
    linarith

private theorem three_sum (n : ℕ) : ∑ j ∈ range n, threeWeight j ≤ 9/4 := by
  simp only [threeWeight,←mul_sum]
  have := geo (by norm_num : (0:ℝ)≤1/3) (by norm_num) n
  norm_num at this ⊢
  linarith

private theorem sigma_power (p e : ℕ) (hp : p.Prime) :
    (sigma 1 (p^e) : ℝ) * (p-1) ≤ p*(p:ℝ)^e := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  push_cast
  have id := geom_sum_mul (p:ℝ) (e+1)
  rw [pow_succ] at id
  nlinarith only [id]

/-- Normalize the wheel weights by the square of the smooth multiplier.
At the zero exponent of two its exact weight one improves the bound. -/
private theorem sigma_weights (i j : ℕ) :
    (sigma 1 (scale i j) : ℝ) ≤ twoWeight i * threeWeight j * (scale i j : ℝ)^2 := by
  have co : (2^i).Coprime (3^j) := ((by decide : Nat.Coprime 2 3).pow_left i).pow_right j
  have reciprocal (c x : ℝ) (hx : x ≠ 0) : c*x = c*(1/x)*x^2 := by field_simp; ring
  have si : (sigma 1 (2^i) : ℝ) ≤ twoWeight i * ((2:ℝ)^i)^2 := by
    by_cases z : i=0
    · simp [z,twoWeight,ArithmeticFunction.sigma_one_apply]
    · have h := sigma_power 2 i (by decide)
      calc
        _ ≤ 2*(2:ℝ)^i := by norm_num at h; exact h
        _ = _ := by
          simp only [twoWeight,if_neg z,div_pow,one_pow]
          exact reciprocal _ _ (by positivity)
  have sj : (sigma 1 (3^j) : ℝ) ≤ threeWeight j * ((3:ℝ)^j)^2 := by
    have h := sigma_power 3 j (by decide)
    calc
      _ ≤ (3/2)*(3:ℝ)^j := by norm_num at h; linarith only [h]
      _ = _ := by
        simp only [threeWeight,div_pow,one_pow]
        exact reciprocal _ _ (by positivity)
  simp only [scale,ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime co,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  calc _ ≤ _ := mul_le_mul si sj (by positivity) ((Nat.cast_nonneg _).trans si)
       _ = _ := by ring

private def g2 (i : ℕ) : ℝ := (1/2)^i
private def g3 (j : ℕ) : ℝ := (1/3)^j
private def t2 (i : ℕ) : ℝ := if 32 ≤ i then g2 i else 0
private def t3 (j : ℕ) : ℝ := if 20 ≤ j then g3 j else 0

private def cost (i j : ℕ) : ℝ :=
  (twoWeight i * threeWeight j)*(1/950) + (t2 i*g3 j)*6 + (g2 i*t3 j)*6

/-- Below both exponent thresholds the remaining degree reaches 2^1985,
where the primorial bound applies. The two geometric tails cover every
other exponent pair using the elementary bound on the sum of all integers. -/
private theorem pointwise {D : ℕ} (large : 2^2049 ≤ D) (i j : ℕ) :
    (sigma 1 (scale i j) : ℝ) * (primeMass (D / scale i j) : ℝ) ≤
      (D:ℝ)^2 * cost i j := by
  let k := scale i j
  let Y := D/k
  let W := twoWeight i * threeWeight j
  have gn2 : 0 ≤ g2 i := by dsimp [g2]; positivity
  have gn3 : 0 ≤ g3 j := by dsimp [g3]; positivity
  have tn2 : 0 ≤ t2 i := by unfold t2; split <;> positivity
  have tn3 : 0 ≤ t3 j := by unfold t3; split <;> positivity
  have tw : 0 ≤ twoWeight i := by unfold twoWeight; split <;> positivity
  have th : 0 ≤ threeWeight j := by dsimp [threeWeight]; positivity
  have wpos : 0 ≤ W := mul_nonneg tw th
  have yk : (Y:ℝ)*k ≤ D := by exact_mod_cast Nat.div_mul_le_self D k
  have area : (sigma 1 k : ℝ)*(Y:ℝ)^2 ≤ W*(D:ℝ)^2 := calc
    _ ≤ (W*(k:ℝ)^2)*(Y:ℝ)^2 := mul_le_mul_of_nonneg_right (sigma_weights i j) (sq_nonneg _)
    _ = W*((Y:ℝ)*k)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) yk _) wpos
  have wbd : W ≤ 3*g2 i*g3 j := by
    have two : twoWeight i ≤ 2*g2 i := by
      by_cases z : i=0 <;> simp [twoWeight,g2,z]
    calc W ≤ (2*g2 i)*threeWeight j := mul_le_mul_of_nonneg_right two th
         _ = _ := by dsimp [threeWeight,g3]; ring
  have coarse : (sigma 1 k : ℝ)*(primeMass Y : ℝ) ≤ (D:ℝ)^2*(2*W) := calc
    _ ≤ (sigma 1 k : ℝ)*(2*Y^2) := mul_le_mul_of_nonneg_left (by exact_mod_cast primeMass_easy Y) (by positivity)
    _ ≤ _ := by linarith only [area]
  by_cases small : i < 32 ∧ j < 20
  · have kb : k ≤ 2^64 := (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : i ≤ 31))
      (Nat.pow_le_pow_right (by decide : 0<3) (by omega : j ≤ 19))).trans (by decide +kernel)
    have yp : 2^1985 ≤ Y := (Nat.le_div_iff_mul_le (by dsimp [k,scale]; positivity)).mpr
      (((Nat.mul_le_mul_left (2^1985) kb).trans_eq (by decide +kernel : 2^1985*2^64=2^2049)).trans large)
    have good : 950*(primeMass Y : ℝ) ≤ (Y:ℝ)^2 := by exact_mod_cast primeMass_large yp
    have mul := mul_le_mul_of_nonneg_left good (by positivity : (0:ℝ)≤sigma 1 k)
    have zero2 : t2 i = 0 := if_neg (not_le.mpr small.1)
    have zero3 : t3 j = 0 := if_neg (not_le.mpr small.2)
    change (sigma 1 k : ℝ)*(primeMass Y : ℝ) ≤ _
    simp only [cost,zero2,zero3,zero_mul,mul_zero,add_zero]
    change _ ≤ (D:ℝ)^2*(W*(1/950))
    linarith only [mul,area]
  · apply coarse.trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    change 2*W ≤ W*(1/950) + t2 i*g3 j*6 + g2 i*t3 j*6
    rcases le_or_gt 32 i with h|h
    · rw [show t2 i = g2 i from if_pos h]
      nlinarith only [wbd,wpos,mul_nonneg gn2 tn3]
    · rw [show t3 j = g3 j from if_pos (by omega)]
      nlinarith only [wbd,wpos,mul_nonneg tn2 gn3]

private theorem tensor (n : ℕ) (f g : ℕ → ℝ) (c : ℝ) :
    ∑ i ∈ range n, ∑ j ∈ range n, (f i*g j)*c =
      ((∑ i ∈ range n, f i)*(∑ j ∈ range n, g j))*c := by
  simp_rw [←sum_mul,←mul_sum,←sum_mul]

private theorem cost_sum (n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range n, cost i j < 1/128 := by
  simp only [cost,sum_add_distrib,tensor]
  have lo2 : 0 ≤ ∑ i ∈ range n, twoWeight i := sum_nonneg (fun i _ => by unfold twoWeight; split <;> positivity)
  have lo3 : 0 ≤ ∑ j ∈ range n, threeWeight j := sum_nonneg (fun j _ => by dsimp [threeWeight]; positivity)
  have lg2 : 0 ≤ ∑ i ∈ range n, g2 i := sum_nonneg (fun i _ => by dsimp [g2]; positivity)
  have lg3 : 0 ≤ ∑ j ∈ range n, g3 j := sum_nonneg (fun j _ => by dsimp [g3]; positivity)
  have lt2 : 0 ≤ ∑ i ∈ range n, t2 i := sum_nonneg (fun i _ => by unfold t2; split <;> first | positivity | (dsimp [g2]; positivity))
  have lt3 : 0 ≤ ∑ j ∈ range n, t3 j := sum_nonneg (fun j _ => by unfold t3; split <;> first | positivity | (dsimp [g3]; positivity))
  have h2 := geo (by norm_num : (0:ℝ)≤1/2) (by norm_num) n
  have h3 := geo (by norm_num : (0:ℝ)≤1/3) (by norm_num) n
  have t2bd := geom_tail (by norm_num : (0:ℝ)≤1/2) (by norm_num) n 32
  have t3bd := geom_tail (by norm_num : (0:ℝ)≤1/3) (by norm_num) n 20
  have main := mul_le_mul (two_sum n) (three_sum n) lo3 (by norm_num)
  have tail2 := mul_le_mul t2bd h3 lg3 (by positivity)
  have tail3 := mul_le_mul h2 t3bd lt3 (by norm_num)
  change (∑ i ∈ range n, t2 i)*(∑ i ∈ range n, g3 i) ≤ _ at tail2
  change (∑ i ∈ range n, g2 i)*(∑ i ∈ range n, t3 i) ≤ _ at tail3
  norm_num at main tail2 tail3
  linarith only [main,tail2,tail3]

private theorem cover_sum (T : ℕ) (f : ℕ → Finset ℕ) (w : ℕ → ℕ) :
    (∑ n ∈ (range T).biUnion f, w n) ≤ ∑ i ∈ range T, ∑ n ∈ f i, w n := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [range_succ,biUnion_insert,sum_insert (not_mem_range_self)]
    have h := sum_union_inter (s₁:=f T) (s₂:=(range T).biUnion f) (f:=w)
    omega

/-- Removing the powers of two and then three puts each admitted degree in
one of the finite rows. Within a row its divisor sum factors by coprimality. -/
private theorem known_cover (D : ℕ) :
    known D ≤ ∑ i ∈ range (D+1), ∑ j ∈ range (D+1),
      sigma 1 (scale i j) * primeMass (D/scale i j) := by
  let row (i j : ℕ) := (cores (D/scale i j)).image (fun q => scale i j*q)
  let T := D+1
  let all := (range T).biUnion (fun i => (range T).biUnion (row i))
  have sub : (Icc 1 D).filter wheel23 ⊆ all := by
    intro n hn
    obtain ⟨hn,hw⟩ := mem_filter.mp hn
    obtain ⟨np,upper⟩ := mem_Icc.mp hn
    let i := n.factorization 2
    let n' := n / 2^i
    let j := n'.factorization 3
    let q := n' / 3^j
    have np' : 0 < n' := Nat.ordCompl_pos 2 (by omega : n ≠ 0)
    have qp : 0 < q := Nat.ordCompl_pos 3 np'.ne'
    have two := Nat.coprime_ordCompl Nat.prime_two (by omega : n ≠ 0)
    have c2 : Nat.Coprime 2 q := Nat.Coprime.of_dvd_right (Nat.ordCompl_dvd n' 3) two
    have c3 : Nat.Coprime 3 q := Nat.coprime_ordCompl Nat.prime_three np'.ne'
    have c6 : q.Coprime 6 := c2.symm.mul_right c3.symm
    have prod : scale i j*q=n := by
      dsimp only [scale]; rw [Nat.mul_assoc,Nat.ordProj_mul_ordCompl_eq_self n' 3]
      exact Nat.ordProj_mul_ordCompl_eq_self n 2
    have ok : q=1 ∨ q.Prime := (wheel23_iff_residual i j qp c6).mp (prod.symm ▸ hw)
    have cap : q ≤ D/scale i j := (Nat.le_div_iff_mul_le (by dsimp [scale]; positivity)).mpr
      (by rw [Nat.mul_comm,prod]; exact upper)
    have qi : q ∈ cores (D/scale i j) := mem_filter.mpr ⟨mem_Icc.mpr ⟨qp,cap⟩,c6,ok⟩
    have ismall := Nat.factorization_lt 2 (by omega : n≠0)
    have jsmall := Nat.factorization_lt 3 np'.ne'
    have nle : n' ≤ n := Nat.div_le_self ..
    exact mem_biUnion.mpr ⟨i,mem_range.mpr (by dsimp [T,i]; omega),mem_biUnion.mpr
      ⟨j,mem_range.mpr (by dsimp only [T,j]; omega),mem_image.mpr ⟨q,qi,prod⟩⟩⟩
  have row_bound (i j : ℕ) :
      (∑ n ∈ row i j, sigma 1 n) ≤ sigma 1 (scale i j)*primeMass (D/scale i j) := by
    apply (sum_image_le_of_nonneg (g:=fun q => scale i j*q) (f:=fun n => sigma 1 n)
      (s:=cores (D/scale i j)) (fun _ _ => Nat.zero_le _)).trans
    rw [primeMass,mul_sum]
    apply sum_le_sum
    intro q hq
    obtain ⟨_,c6,ok⟩ := mem_filter.mp hq
    have c2 := c6.coprime_dvd_right (by decide : 2∣6)
    have c3 := c6.coprime_dvd_right (by decide : 3∣6)
    have ck : (scale i j).Coprime q := ((c2.pow_right i).mul_right (c3.pow_right j)).symm
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime ck]
    apply Nat.mul_le_mul_left
    rcases ok with rfl|prime
    · decide +kernel
    · simp [ArithmeticFunction.sigma_one_apply,prime.divisors,prime.ne_one,Ne.symm prime.ne_one,add_comm]
  calc
    _ ≤ ∑ n ∈ all, sigma 1 n := sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
    _ ≤ _ := cover_sum T _ _
    _ ≤ _ := sum_le_sum (fun i _ => (cover_sum T (row i) _).trans (sum_le_sum (fun j _ => row_bound i j)))

/-- For full-size degree cutoffs, all 1-or-prime residuals together contribute
less than one part in 128 of the squared cutoff, even before filtering bins.
The prime-count inequality used here is the elementary primorial bound. -/
theorem known_upper {D : ℕ} (low : 2^2049 ≤ D) : (known D : ℝ) < (D:ℝ)^2/128 := by
  let T := D+1
  have table : (known D : ℝ) ≤ ∑ i ∈ range T, ∑ j ∈ range T,
      (sigma 1 (scale i j) : ℝ) * (primeMass (D/scale i j) : ℝ) := by
    exact_mod_cast known_cover D
  apply table.trans_lt
  calc
    _ ≤ ∑ i ∈ range T, ∑ j ∈ range T, (D:ℝ)^2 * cost i j :=
      sum_le_sum (fun i _ => sum_le_sum (fun j _ => pointwise low i j))
    _ = (D:ℝ)^2 * ∑ i ∈ range T, ∑ j ∈ range T, cost i j := by simp_rw [mul_sum]
    _ < _ := by
      have pos : 0 < (D:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide +kernel : 0<2^2049) low)
      simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_left (cost_sum T) (pow_pos pos 2)

end
end PrimeFactors.WheelKnownDivisorMass
