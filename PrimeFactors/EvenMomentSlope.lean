import PrimeFactors.BernoulliEighthMomentBridge
import PrimeFactors.OrderedDyadicMomentReadings
import PrimeFactors.EvenMomentNewtonReadings

/-! # The first dyadic slope of the two quadratic moment sequences

At every even order the first changing bit for a step of a given
2-adic size is determined by the first two values. At distinct prime
products the residue class of either factor determines that bit. -/

namespace PrimeFactors.EvenMomentSlope

open Finset NegativeEightTamePair PeriodicMomentRows PeriodicMomentCongruence
open QuadraticEvenMomentCongruences QuadraticMomentPolynomial
open private PrimeFactors.QuadraticMomentPolynomial.native_row
  PrimeFactors.QuadraticMomentPolynomial.p4 from PrimeFactors.QuadraticMomentPolynomial
open private PrimeFactors.EvenMomentPairBounds.basic_square PrimeFactors.EvenMomentPairBounds.characters
  from PrimeFactors.EvenMomentPairBounds

private theorem dyadic_power (u : ℤ) (s : ℕ) :
    ∃ z : ℤ, (1+8*u)^(2^s : ℕ)=1+2^s*(8*u)+(2:ℤ)^(s+5)*z := by
  induction s with
  | zero => exact ⟨0,by simp⟩
  | succ s ih =>
    obtain ⟨z,h⟩ := ih
    refine ⟨z+(2:ℤ)^s*(u+4*z)^2,?_⟩
    rw [pow_succ,pow_mul,h]
    simp only [pow_add,pow_succ]
    ring

private theorem stepped_power (u : ℤ) (s h : ℕ) :
    ∃ z : ℤ, (1+8*u)^(2^s*h)=1+2^s*h*(8*u)+(2:ℤ)^(s+5)*z := by
  obtain ⟨w,hw⟩ := dyadic_power u s
  induction h with
  | zero => exact ⟨0,by simp⟩
  | succ h ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z+w+2*(2:ℤ)^s*((h:ℤ)*u+4*z)*(u+4*w),?_⟩
    rw [Nat.mul_succ,pow_add,hz,hw]
    push_cast
    simp only [pow_add]
    ring

private theorem odd_square_slope {j : ℕ} (odd : Odd j) (a s h : ℕ) :
    (2:ℤ)^(s+5) ∣ (j:ℤ)^(2*(a+2^s*h))-(j:ℤ)^(2*a)-
      ((2:ℤ)^s*h)*((j:ℤ)^2-1) := by
  obtain ⟨u,hu⟩ := PrimeFactors.EvenMomentPairBounds.basic_square odd
  have sq : (j:ℤ)^2=1+8*u := by linarith only [hu]
  have rem : ∃ y : ℤ,(1+8*u)^a=1+8*y := by
    induction a with
    | zero => exact ⟨0,by simp⟩
    | succ a ih =>
      obtain ⟨y,hy⟩ := ih
      exact ⟨y+u+8*y*u,by rw [pow_succ,hy]; ring⟩
  obtain ⟨y,hy⟩ := rem
  obtain ⟨z,hz⟩ := stepped_power u s h
  refine ⟨(1+8*y)*z+2*(h:ℤ)*u*y,?_⟩
  rw [pow_mul,pow_mul,sq,pow_add,hy,hz]
  simp only [pow_add]
  ring

/-- Linear interpolation at indices zero and one gives the increment at
any start and any multiple of a dyadic step modulo five additional bits. -/
theorem slope {N b : ℕ} {c : ℕ → ℤ} (bp : 0<b) (odd : Odd N) (ns : ¬IsSquare N)
    (hp : Function.Periodic c b) (small : b∣8) (zero : ∀ j, Even j → c j=0)
    (a s h : ℕ) :
    let F:=values b N c
    F (a+2^s*h)-F a-(2:ℚ)^s*h*(F 1-F 0) ∈ multiples (s+5) := by
  let k := s+5
  let U := 2^k
  let w := weightAt U N
  let M (v : ℕ) : ℤ := ∑ j∈range U,c j*w j*(j:ℤ)^(2*v)
  let F := values b N c
  let d : ℕ := 2^s*h
  have row (v : ℕ) : (N:ℚ)*F v+(M v:ℚ)∈multiples k :=
    PrimeFactors.QuadraticMomentPolynomial.native_row bp odd ns hp
      (small.trans (show 2^3∣2^k from pow_dvd_pow _ (by dsimp [k]; omega))) (2*v)
  have div : (2:ℤ)^k∣M (a+d)-M a-(d:ℤ)*(M 1-M 0) := by
    dsimp only [M]
    rw [←sum_sub_distrib,←sum_sub_distrib,mul_sum,←sum_sub_distrib]
    apply dvd_sum
    intro j _
    by_cases jo : Odd j
    · have e := dvd_mul_of_dvd_right (odd_square_slope jo a s h) (c j*w j)
      convert e using 1
      dsimp [d]
      push_cast
      ring
    · simp [zero j (Nat.not_odd_iff_even.mp jo)]
  have scaled := (multiples k).zsmul_mem ((multiples k).sub_mem (row 1) (row 0)) (d:ℤ)
  rw [zsmul_eq_mul,Int.cast_natCast] at scaled
  have all := (multiples k).sub_mem
    ((multiples k).sub_mem ((multiples k).sub_mem (row (a+d)) (row a)) scaled) (of_dvd div)
  push_cast at all
  apply cancel_odd (by exact_mod_cast odd : Odd (N:ℤ))
  rw [Int.cast_natCast]
  dsimp [d] at all
  push_cast at all
  convert all using 1
  ring

theorem branches {N : ℕ} (one : N%8=1) (ns : ¬IsSquare N) (a s h : ℕ) :
    let F:=values 4 N c4
    let G:=values 8 N c8
    F (a+2^s*h)-F a-(2:ℚ)^s*h*(F 1-F 0) ∈ multiples (s+5) ∧
    G (a+2^s*h)-G a-(2:ℚ)^s*h*(G 1-G 0) ∈ multiples (s+5) := by
  have odd : Odd N := Nat.odd_iff.mpr (by omega)
  exact ⟨slope (by decide) odd ns PrimeFactors.QuadraticMomentPolynomial.p4 (by decide)
    (fun j e => ((PrimeFactors.EvenMomentPairBounds.characters j).1 e).1) a s h,
    slope (by decide) odd ns (dyadic_period (U:=8) (dvd_refl _)).2 (dvd_refl _)
    (fun j e => ((PrimeFactors.EvenMomentPairBounds.characters j).1 e).2) a s h⟩


/-- The reflected rows occur twice. Consequently the error in the linear
increment has a sixth zero bit for the two actual character branches. -/
theorem reflected_slope {N : ℕ} (one : N%8=1) (ns : ¬IsSquare N) (a s h : ℕ) :
    let F:=values 4 N c4
    let G:=values 8 N c8
    F (a+2^s*h)-F a-(2:ℚ)^s*h*(F 1-F 0) ∈ multiples (s+6) ∧
    G (a+2^s*h)-G a-(2:ℚ)^s*h*(G 1-G 0) ∈ multiples (s+6) := by
  let k:=s+6
  let d:=2^s*h
  let I:=range (2^(k-2))
  let j (i : ℕ):=N*(2*i+1)
  have jo (i : ℕ) : Odd (j i) := (Nat.odd_iff.mpr (by omega) : Odd N).mul ⟨i,rfl⟩
  let W (c : ℕ → ℤ) (i : ℕ) := c (2*i+1)*OrderedDyadicMomentReadings.orderedPrefix N (2^k) (2*i+1)
  let M (c : ℕ → ℤ) (v : ℕ) : ℤ := ∑ i∈I,W c i*(j i:ℤ)^(2*v)
  have expand (v : ℕ) (c : ℕ → ℤ) :
      M c v=(N:ℤ)^(2*v)*OrderedDyadicMomentReadings.halfSum N k v c := by
    simp only [M,I,W,j,OrderedDyadicMomentReadings.halfSum,mul_sum,Nat.cast_mul,mul_pow]
    apply sum_congr rfl
    intro i _
    ring
  have row (v : ℕ) :=
    OrderedDyadicMomentReadings.half_native one ns (show 3≤k by dsimp [k]; omega) v
  have single (F : ℕ → ℚ) (c : ℕ → ℤ) (rows : ∀ v, F v-2*(M c v:ℚ)∈multiples k) :
      F (a+d)-F a-(2:ℚ)^s*h*(F 1-F 0) ∈ multiples k := by
    have div : (2:ℤ)^(s+5)∣M c (a+d)-M c a-(d:ℤ)*(M c 1-M c 0) := by
      dsimp only [M]
      rw [←sum_sub_distrib,←sum_sub_distrib,mul_sum,←sum_sub_distrib]
      apply dvd_sum
      intro i _
      convert dvd_mul_of_dvd_right (odd_square_slope (jo i) a s h) (W c i) using 1
      dsimp only [d]
      push_cast
      ring
    obtain ⟨z,hz⟩ := div
    have twice : (2:ℤ)^k∣2*(M c (a+d)-M c a-(d:ℤ)*(M c 1-M c 0)) := by
      exact ⟨z,by rw [hz,show k=(s+5)+1 by rfl,pow_succ]; ring⟩
    have scaled := (multiples k).zsmul_mem ((multiples k).sub_mem (rows 1) (rows 0)) (d:ℤ)
    rw [zsmul_eq_mul,Int.cast_natCast] at scaled
    have eq := (multiples k).add_mem
      ((multiples k).sub_mem ((multiples k).sub_mem (rows (a+d)) (rows a)) scaled) (of_dvd twice)
    push_cast at eq
    dsimp only [d] at eq ⊢
    push_cast at eq
    convert eq using 1
    ring
  constructor
  · apply single _ c4
    intro v
    rw [expand]
    push_cast
    simpa only [mul_assoc] using (row v).1
  · apply single _ c8
    intro v
    rw [expand]
    push_cast
    simpa only [mul_assoc] using (row v).2

private theorem base_digit {F : ℕ → ℚ} {e : ℕ}
    (lin : F 4-F 0-4*(F 1-F 0)∈multiples 7)
    (bit : F 4-F 0-64*(e:ℚ)∈multiples 7) :
    F 1-F 0-16*(e:ℚ)∈multiples 5 := by
  obtain ⟨z,w,ow,equal⟩ := (multiples 7).sub_mem bit lin
  refine ⟨z,w,ow,?_⟩
  norm_num at equal ⊢
  linarith only [equal]

private theorem scaled_digit {F : ℕ → ℚ} {e : ℕ} (a s h : ℕ)
    (lin : F (a+2^s*h)-F a-(2:ℚ)^s*h*(F 1-F 0)∈multiples (s+5))
    (bit : F 1-F 0-16*(e:ℚ)∈multiples 5) :
    F (a+2^s*h)-F a-(2:ℚ)^(s+4)*h*e∈multiples (s+5) := by
  obtain ⟨z,w,ow,hw⟩ := bit
  have scaled : (2:ℚ)^s*h*(F 1-F 0-16*e)∈multiples (s+5) := by
    refine ⟨(h:ℤ)*z,w,ow,?_⟩
    push_cast
    norm_num [pow_add] at hw ⊢
    linear_combination (2:ℚ)^s*h*hw
  convert (multiples (s+5)).add_mem lin scaled using 1
  rw [pow_add]
  ring

/-- Within the four possible common prime classes, the coefficient of the
first potentially changing digit is uniform over both branches and all starts. -/
theorem prime_digit {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : Odd p) (qo : Odd q) (one : p*q%8=1) (a s h : ℕ) :
    let N:=p*q
    let e:=NegativeEightSeventhBit.residueBit p
    let F:=values 4 N c4
    let G:=values 8 N c8
    F (a+2^s*h)-F a-(2:ℚ)^(s+4)*h*e∈multiples (s+5) ∧
    G (a+2^s*h)-G a-(2:ℚ)^(s+4)*h*e∈multiples (s+5) := by
  have sf := (Nat.squarefree_mul ((Nat.coprime_primes pp qp).mpr ne)).mpr ⟨pp.squarefree,qp.squarefree⟩
  have ns : ¬IsSquare (p*q) := by
    rintro ⟨r,eq⟩
    have unit := Nat.isUnit_iff.mp (sf r ⟨1,by simp [eq]⟩)
    have bound := Nat.le_mul_of_pos_right p qp.pos
    rw [unit] at eq
    have := pp.one_lt
    omega
  obtain ⟨d4,d8⟩ := BernoulliEighthMomentBridge.native_gap_bit pp qp ne po qo one
  obtain ⟨b4,b8⟩ := branches one ns 0 2 1
  norm_num at b4 b8
  obtain ⟨a4,a8⟩ := branches one ns a s h
  exact ⟨scaled_digit a s h a4 (base_digit b4 d4),scaled_digit a s h a8 (base_digit b8 d8)⟩


private theorem odd_multiple_exact (r : ℕ) {h : ℕ} (oh : Odd h) :
    (2:ℚ)^r*h ∉ multiples (r+1) := by
  rintro ⟨z,w,ow,eq⟩
  rw [sub_zero,pow_succ] at eq
  have rational : (2:ℚ)^r*((w:ℚ)*h-2*z)=0 := by linear_combination eq
  have cancel := (mul_eq_zero.mp rational).resolve_left (by positivity)
  have ints : w*(h:ℤ)=2*z := by exact_mod_cast (sub_eq_zero.mp cancel)
  have oh' : Odd (h:ℤ) := by exact_mod_cast oh
  have bad := ow.mul oh'
  rw [ints] at bad
  obtain ⟨u,hu⟩ := bad
  omega

/-- A step which flips the first free bit cannot preserve the next one. -/
theorem exact_step {F : ℕ → ℚ} {v a s h : ℕ} (oh : Odd h)
    (digit : F (a+2^s*h)-F a-(2:ℚ)^(s+v)*h∈multiples (s+v+1)) :
    F (a+2^s*h)-F a∈multiples (s+v) ∧
    F (a+2^s*h)-F a∉multiples (s+v+1) := by
  have term : (2:ℚ)^(s+v)*h∈multiples (s+v) := ⟨h,1,by decide,by simp⟩
  constructor
  · simpa only [sub_add_cancel] using
      (multiples (s+v)).add_mem (lower (by omega) digit) term
  · intro deep
    apply odd_multiple_exact (s+v) oh
    simpa only [sub_sub_cancel] using (multiples (s+v+1)).sub_mem deep digit

/-- At a fixed product a normalized sequence with a uniform flipping bit
permutes every finite binary residue ring as the *index* varies. -/
theorem permutation {F : ℕ → ℚ} {v : ℕ}
    (digit : ∀ a s h : ℕ, F (a+2^s*h)-F a-(2:ℚ)^(s+v)*h∈multiples (s+v+1))
    (k : ℕ) : ∃ f : Fin (2^k) ≃ Fin (2^k),
      ∀ i : Fin (2^k), F i-F 0-(2:ℚ)^v*(f i).val∈multiples (k+v) := by
  classical
  have base (i : ℕ) : F i-F 0∈multiples v := by
    have a := lower (show v≤0+v+1 by omega) (digit 0 0 i)
    simp only [pow_zero,one_mul,zero_add] at a
    have term : (2:ℚ)^v*i∈multiples v := ⟨i,1,by decide,by simp⟩
    simpa only [sub_add_cancel] using (multiples v).add_mem a term
  have exists_val (i : Fin (2^k)) : ∃ y : Fin (2^k),
      F i-F 0-(2:ℚ)^v*y.val∈multiples (k+v) := by
    obtain ⟨y,hy⟩ := EvenMomentNewtonReadings.scaled_digit (k:=k+v) (base i)
    exact ⟨⟨y.val,by simpa using y.isLt⟩,hy⟩
  choose f hf using exists_val
  have sep {i j : Fin (2^k)} (lt : i<j) : f i≠f j := by
    intro same
    have dif : F j-F i∈multiples (k+v) := by
      have z := (multiples (k+v)).sub_mem (hf j) (hf i)
      rw [same] at z
      convert z using 1
      ring
    obtain ⟨s,h,oh,eq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.sub_pos_of_lt (show i.val<j.val from lt)).ne'
    have shape : j.val=i.val+2^s*h := by omega
    have sk : s<k := by
      have le := Nat.le_mul_of_pos_right (2^s) oh.pos
      have bound := j.isLt
      exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega)
    rw [shape] at dif
    exact (exact_step oh (digit i s h)).2 (lower (by omega) dif)
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (sep lt e).elim
    · exact eq
    · exact (sep gt e.symm).elim
  exact ⟨Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩,hf⟩

/-- A measured first difference of 16 modulo 32, or 32 modulo 64,
suffices to force a permutation at every precision. This test also
applies to odd nonsquare denominators without a supplied factorization. -/
theorem measured_permutation {F : ℕ → ℚ} {v : ℕ} (small : v≤5)
    (line : ∀ a s h : ℕ,F (a+2^s*h)-F a-(2:ℚ)^s*h*(F 1-F 0)∈multiples (s+6))
    (unit : F 1-F 0-(2:ℚ)^v∈multiples (v+1)) (k : ℕ) :
    ∃ f : Fin (2^k) ≃ Fin (2^k), ∀ i : Fin (2^k),
      F i-F 0-(2:ℚ)^v*(f i).val∈multiples (k+v) := by
  apply permutation
  intro a s h
  have z := lower (show s+v+1≤s+6 by omega) (line a s h)
  obtain ⟨b,w,ow,eq⟩ := unit
  have scaled : (2:ℚ)^s*h*(F 1-F 0-2^v)∈multiples (s+v+1) := by
    refine ⟨(h:ℤ)*b,w,ow,?_⟩
    push_cast
    rw [show s+v+1=s+(v+1) by omega,pow_add]
    linear_combination (2:ℚ)^s*h*eq
  convert (multiples (s+v+1)).add_mem z scaled using 1
  rw [pow_add]
  ring

/-- In common prime classes three and five modulo eight, varying the even
order visits every normalized residue exactly once per complete block. -/
theorem class_permutations {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : Odd p) (qo : Odd q) (one : p*q%8=1) (cl : p%8=3 ∨ p%8=5) (k : ℕ) :
    let F:=values 4 (p*q) c4
    let G:=values 8 (p*q) c8
    (∃ f : Fin (2^k) ≃ Fin (2^k), ∀ i : Fin (2^k),F i-F 0-16*(f i).val∈multiples (k+4)) ∧
    (∃ f : Fin (2^k) ≃ Fin (2^k), ∀ i : Fin (2^k),G i-G 0-16*(f i).val∈multiples (k+4)) := by
  have H := prime_digit pp qp ne po qo one
  have eq : NegativeEightSeventhBit.residueBit p=1 := by simp [NegativeEightSeventhBit.residueBit,cl]
  simp only [eq,Nat.cast_one,mul_one] at H
  exact ⟨by simpa using permutation (v:=4) (fun a s h => (H a s h).1) k,
    by simpa using permutation (v:=4) (fun a s h => (H a s h).2) k⟩

end PrimeFactors.EvenMomentSlope
