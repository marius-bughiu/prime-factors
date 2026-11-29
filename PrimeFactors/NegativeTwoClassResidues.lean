import PrimeFactors.NegativeEightQuarterPeriod

/-! # Low bits of the two quadratic values at minus two

All finite comparisons use the cubic Bernoulli polynomial and quadratic
Euler weight. Identifying the finite moments with ordinary field L-values
and class numbers only uses the separate classical special-value formulas. -/

namespace PrimeFactors.NegativeTwoClassResidues

open Finset EighthClassNumberTransform NegativeEightSquareReading

open private PrimeFactors.NegativeEightSquareReading.reflection
  PrimeFactors.NegativeEightSquareReading.vanishes PrimeFactors.NegativeEightSquareReading.first_period
  from PrimeFactors.NegativeEightSquareReading
open private PrimeFactors.NegativeEightTamePair.anti4 PrimeFactors.NegativeEightTamePair.anti8
  from PrimeFactors.NegativeEightTamePair
open private PrimeFactors.EighthClassNumberTransform.complete_zero
  PrimeFactors.EighthClassNumberTransform.reflect from PrimeFactors.EighthClassNumberTransform

noncomputable section

private noncomputable abbrev J (N a : ℕ) := jacobiSym (a:ℤ) N
private noncomputable abbrev c4 (s : ℤ) := ZMod.χ₄ s
private noncomputable abbrev c8 (s : ℤ) := ZMod.χ₈' s

/-- Negative twice the homogeneous third Bernoulli polynomial. -/
def cubic (d a : ℤ) := -2*a^3+3*d*a^2-d^2*a

/-- The finite formula for L(−2) is −d²/3 times the signed sum of B₃(a/d). -/
noncomputable def value (d : ℕ) (χ : ℕ → ℤ) : ℚ :=
  ((∑ a∈range d, χ a*cubic d a:ℤ):ℚ)/(6*(d:ℚ))

/-- For quarter length t, this is the homogeneous Euler weight (2t)²E₂(a/2t). -/
def weight (t : ℕ) (a : ℤ) : ℤ := a^2-2*(t:ℤ)*a

private theorem fold {t : ℕ} (χ : ℕ → ℤ) (K w : ℤ → ℤ) (scale : ℤ)
    (anti : ∀ a, χ (a+2*t)= -χ a) (reflected : ∀ a, a≤4*t → χ (4*t-a)= -χ a)
    (zero : χ 0=0) (mid : χ t=0)
    (shift : ∀ a : ℤ, K a-K (a+2*t)=scale*w a) (sym : ∀ a : ℤ, w (2*t-a)=w a) :
    ∑ a∈range (4*t), χ a*K a = (2*scale)*∑ a∈range t, χ a*w a := by
  have half : (∑ a∈range (4*t),χ a*K a) = scale*∑ a∈range (2*t),χ a*w a := by
    rw [show 4*t=2*t+2*t by omega,sum_range_add,←sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro a _
    rw [Nat.add_comm (2*t) a,anti]
    push_cast
    linear_combination (χ a)*shift (a:ℤ)
  have rev (a : ℕ) (_ : 0<a) (le : a≤t) : χ (2*t-a)*w (2*t-a:ℕ)=χ a*w a := by
    have h := reflected a (by omega)
    rw [show 4*t-a=(2*t-a)+(2*t) by omega,anti,neg_inj] at h
    rw [h,Nat.cast_sub (by omega : a≤2*t),Nat.cast_mul,Nat.cast_ofNat,sym]
  have both := NegativeEightClassResidue.sum_reflected_range (fun a => χ a*w a) t
    (by simp [zero]) (by simp [mid]) rev
  rw [half,both]; ring

/-- The cubic value and the ordinary first moment both reduce to integer
quarter sums when the character has the two indicated symmetries. -/
theorem quarter {t : ℕ} (pos : 0<t) (χ : ℕ → ℤ)
    (anti : ∀ a, χ (a+2*t)= -χ a) (reflected : ∀ a, a≤4*t → χ (4*t-a)= -χ a)
    (zero : χ 0=0) (mid : χ t=0) :
    value (4*t) χ=((∑ a∈range t,χ a*weight t a:ℤ):ℚ) ∧
    NegativeEightMoments.first (4*t) χ= -(4*(t:ℤ))*∑ a∈range t,χ a := by
  have c := fold χ (cubic (4*t)) (weight t) (12*(t:ℤ)) anti reflected zero mid
    (fun a => by unfold cubic weight; ring) (fun a => by unfold weight; ring)
  have f := fold χ (fun a => a) (fun _ => 1) (-(2*(t:ℤ))) anti reflected zero mid
    (fun a => by ring) (fun _ => rfl)
  constructor
  · unfold value
    push_cast
    push_cast at c
    have eq := congrArg (fun z : ℤ => (z:ℚ)) c
    push_cast at eq
    have nz : (t:ℚ)≠0 := by exact_mod_cast pos.ne'
    field_simp
    linear_combination eq
  · simpa only [NegativeEightMoments.first,mul_one,show 2*(-(2*(t:ℤ)))= -(4*t) by ring] using f

/-- Length of the quarter in the conductor 4N or 8N. -/
def quarterLength (N : ℕ) (b : Bool) := if b then 2*N else N

private theorem native {N : ℕ} (large : 1<N) (one : N%8=1) (b : Bool) :
    let t := quarterLength N b
    value (4*t) (twist N b)=((∑ a∈range t,twist N b a*weight t a:ℤ):ℚ) ∧
    NegativeEightMoments.first (4*t) (twist N b)= -(4*(t:ℤ))*∑ a∈range t, twist N b a := by
  apply quarter (by cases b <;> simp [quarterLength] <;> omega)
  · intro a
    have per (k : ℕ) : J N (a+k*N)=J N a :=
      jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr (by simp [Nat.ModEq]))
    cases b
    · change NegativeEightTamePair.c4 (a+2*N) * J N (a+2*N)= -(NegativeEightTamePair.c4 a*_)
      rw [PrimeFactors.NegativeEightTamePair.anti4 one a,per,neg_mul]
    · change NegativeEightTamePair.c8 (a+2*(2*N)) * J N (a+2*(2*N))= -(NegativeEightTamePair.c8 a*_)
      rw [show 2*(2*N)=4*N by ring,PrimeFactors.NegativeEightTamePair.anti8 one a,per,neg_mul]
  · cases b
    · exact PrimeFactors.NegativeEightSquareReading.reflection one false
    · simpa only [quarterLength,if_true,show 4*(2*N)=8*N by ring] using
        PrimeFactors.NegativeEightSquareReading.reflection one true
  · exact PrimeFactors.NegativeEightSquareReading.vanishes N b 0 (by decide)
  · cases b
    · change _*J N N=0
      rw [J,jacobiSym.mod_left,Int.emod_self,jacobiSym.zero_left large,mul_zero]
    · exact PrimeFactors.NegativeEightSquareReading.vanishes N true _ (even_two_mul _)

private theorem reverse_sum {N : ℕ} (f : ℕ → ℤ) (ends : f 0=f N) :
    ∑ a∈range N,f (N-a) = ∑ a∈range N,f a := by
  have h := sum_range_reflect f (N+1)
  simp only [Nat.add_sub_cancel] at h
  rw [sum_range_succ, sum_range_succ f,Nat.sub_self,ends] at h
  exact add_right_cancel h

private theorem odd_mass {N : ℕ} (large : 1<N) (one : N%8=1) (ns : ¬IsSquare N) :
    ∑ a∈range N,(if Odd a then J N a else 0)=0 := by
  let F a := if Odd a then J N a else 0
  have z : J N N=0 := by rw [J,jacobiSym.mod_left,Int.emod_self,jacobiSym.zero_left large]
  have rev := reverse_sum (N:=N) F (by simp only [F,z,ite_self]; simp)
  have pair : (∑ a∈range N,J N a)=(∑ a∈range N,F a)+(∑ a∈range N,F (N-a)) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro a ha
    have lt := mem_range.mp ha
    have opposite : Odd (N-a) ↔ ¬Odd a := by simp only [Nat.odd_iff]; omega
    simp only [F,opposite,PrimeFactors.EighthClassNumberTransform.reflect one lt.le]
    split <;> simp_all
  have zero := PrimeFactors.EighthClassNumberTransform.complete_zero (Nat.odd_iff.mpr (by omega : N%2=1)) ns
  change (∑ a∈range N,J N a)=0 at zero
  rw [rev,zero] at pair
  change (∑ a∈range N,F a)=0
  omega

private theorem twist8 (N a : ℕ) : twist N true a=c8 (a:ℤ)*J N a := by
  change ZMod.χ₈' (a:ZMod 8)*_ = _
  simp only [c8,Int.cast_natCast]

private noncomputable def A (n s : ℤ) := c4 s*(s^2-2*n*s-1)
private noncomputable def B (n s : ℤ) := c8 s*(s^2-4*n*s-1)+c8 (2*n-s)*(s^2-4*n^2-1)

/-- Both gaps use the same N positions after reflecting the second half
of the conductor-eight quarter. -/
private theorem rows {N : ℕ} (large : 1<N) (one : N%8=1) :
    (∑ a∈range N,twist N false a*(weight N a-1))=∑ a∈range N,J N a*A N a ∧
    (∑ a∈range (2*N),twist N true a*(weight (2*N) a-1))=∑ a∈range N,J N a*B N a := by
  constructor
  · apply sum_congr rfl
    intro a _
    change (c4 a*J N a)*((a:ℤ)^2-2*N*a-1)=_
    unfold A; ring
  · let F (a : ℕ) := twist N true a*(weight (2*N) a-1)
    have per (a : ℕ) : J N (a+N)=J N a :=
      jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr (by simp [Nat.ModEq]))
    have z : J N N=0 := by rw [J,jacobiSym.mod_left,Int.emod_self,jacobiSym.zero_left large]
    have rev := reverse_sum (N:=N) (fun a => F (a+N)) (by
      dsimp only [F]
      simp only [twist8]
      rw [zero_add,per,z]; ring)
    change (∑ a∈range (2*N), F a)=_
    rw [two_mul,sum_range_add,show (∑ a∈range N,F (N+a))=∑ a∈range N,F (a+N) by
      apply sum_congr rfl; intro a _; rw [Nat.add_comm],←rev,←sum_add_distrib]
    apply sum_congr rfl
    intro a ha
    have le := (mem_range.mp ha).le
    dsimp only [F]
    simp only [twist8]
    rw [per,show J N (N-a)=J N a from PrimeFactors.EighthClassNumberTransform.reflect one le]
    unfold weight B
    push_cast [Nat.cast_sub le]
    rw [show (N:ℤ)-a+N=2*N-a by ring]
    ring


private noncomputable def score (k : Fin 3) (n s : ℤ) : ℤ :=
  if k=0 then 4*A n s else if k=1 then 4*B n s else A n s+B n s

private theorem score_congr {n n' s s' : ℤ} (hn : n≡n' [ZMOD 64]) (hs : s≡s' [ZMOD 64])
    (k : Fin 3) : score k n s≡score k n' s' [ZMOD 64] := by
  have char4 {x y : ℤ} (h : x≡y [ZMOD 64]) : c4 x=c4 y :=
    congrArg ZMod.χ₄ ((ZMod.intCast_eq_intCast_iff ..).mpr (h.of_dvd (by decide)))
  have char8 {x y : ℤ} (h : x≡y [ZMOD 64]) : c8 x=c8 y :=
    congrArg ZMod.χ₈' ((ZMod.intCast_eq_intCast_iff ..).mpr (h.of_dvd (by decide)))
  have ht := (hn.mul_left 2).sub hs
  have AA : A n s≡A n' s' [ZMOD 64] := by
    unfold A; rw [char4 hs]; gcongr
  have BB : B n s≡B n' s' [ZMOD 64] := by
    unfold B; rw [char8 hs,char8 ht]; gcongr
  unfold score
  split
  · exact AA.mul_left 4
  split
  · exact BB.mul_left 4
  · exact AA.add BB

private theorem table : ∀ u : Fin 8, ∀ v : Fin 32, ∀ k : Fin 3,
    score k (8*(u.val:ℤ)+1) (2*(v.val:ℤ)+1)≡score k (8*(u.val:ℤ)+1) 1 [ZMOD 64] := by
  decide +kernel

private theorem odd_row {N s : ℕ} (one : N%8=1) (odd : Odd s) (k : Fin 3) :
    score k N s ≡ score k N 1 [ZMOD 64] := by
  let u : Fin 8 := ⟨N%64/8,by omega⟩
  let v : Fin 32 := ⟨s%64/2,by omega⟩
  have hn : (N:ℤ)≡8*(u.val:ℤ)+1 [ZMOD 64] := by
    have n : N%64=8*u.val+1 := by dsimp [u]; omega
    rw [show 8*(u.val:ℤ)+1=((N%64:ℕ):ℤ) by exact_mod_cast n.symm]
    exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq ..).symm
  have hs : (s:ℤ)≡2*(v.val:ℤ)+1 [ZMOD 64] := by
    have h := Nat.odd_iff.mp odd
    have n : s%64=2*v.val+1 := by dsimp [v]; omega
    rw [show 2*(v.val:ℤ)+1=((s%64:ℕ):ℤ) by exact_mod_cast n.symm]
    exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq ..).symm
  exact (score_congr hn hs k).trans ((table u v k).trans (score_congr hn.symm Int.ModEq.rfl k))

private theorem even_row (N : ℕ) {s : ℕ} (even : Even s) (k : Fin 3) : score k N s=0 := by
  have e : (s:ℤ)%2=0 := by exact_mod_cast (Nat.even_iff.mp even)
  have e' : (2*(N:ℤ)-s)%2=0 := by omega
  have h4 : c4 (s:ℤ)=0 := (ZMod.χ₄_int_eq_if_mod_four _).trans (if_pos e)
  have h8 : c8 (s:ℤ)=0 := (ZMod.χ₈'_int_eq_if_mod_eight _).trans (if_pos e)
  have h8' : c8 (2*(N:ℤ)-s)=0 := (ZMod.χ₈'_int_eq_if_mod_eight _).trans (if_pos e')
  simp only [score,A,B,h4,h8,h8',zero_mul,add_zero,mul_zero,ite_self]

private theorem row_gaps {N : ℕ} (large : 1<N) (one : N%8=1) (ns : ¬IsSquare N) :
    let X := ∑ s∈range N,J N s*A N s
    let Y := ∑ s∈range N,J N s*B N s
    16∣X ∧ 16∣Y ∧ 64∣X+Y := by
  have all (k : Fin 3) : 64 ∣ ∑ s∈range N,J N s*score k N s := by
    have d : 64 ∣ ∑ s∈range N,(J N s*score k N s -
        (if Odd s then J N s else 0)*score k N 1) := by
      apply dvd_sum
      intro s _
      by_cases hs : Odd s
      · rw [if_pos hs,←mul_sub]
        exact dvd_mul_of_dvd_right (odd_row one hs k).symm.dvd _
      · simp [hs,even_row N (Nat.not_odd_iff_even.mp hs) k]
    simpa only [sum_sub_distrib,←sum_mul,odd_mass large one ns,zero_mul,sub_zero] using d
  have four (f : ℕ → ℤ) : (∑ s∈range N,J N s*(4*f s))=4*∑ s∈range N,J N s*f s := by
    rw [mul_sum]; apply sum_congr rfl; intro s _; ring
  have x := all 0
  have y := all 1
  have z := all 2
  simp only [score,ite_true,show (1:Fin 3)≠0 by decide,show (2:Fin 3)≠0 by decide,
    show (2:Fin 3)≠1 by decide,if_false,if_pos rfl,mul_add,sum_add_distrib] at x y z
  rw [four (fun s => A N s)] at x
  rw [four (fun s => B N s)] at y
  dsimp only
  exact ⟨by omega,by omega,z⟩

/-- Integer representatives for the two ordinary values at minus two.
For ordinary fundamental discriminants the analytic identification is the
classical generalized Bernoulli formula. -/
noncomputable def reading (N : ℕ) (b : Bool) : ℤ :=
  ∑ a∈range (quarterLength N b),twist N b a*weight (quarterLength N b) a

theorem finite_values {N : ℕ} (large : 1<N) (one : N%8=1) :
    value (4*N) (twist N false)=(reading N false:ℚ) ∧
    value (8*N) (twist N true)=(reading N true:ℚ) := by
  refine ⟨(native large one false).1,?_⟩
  simpa only [quarterLength,if_true,show 4*(2*N)=8*N by ring] using (native large one true).1

/-- The individual integer gaps are divisible by sixteen; the sum of
the two gaps is divisible by sixty-four. Each residue mod eight follows. -/
theorem congruences {N : ℕ} (large : 1<N) (one : N%8=1) (ns : ¬IsSquare N)
    {h4 h8 : ℤ} (periods : PeriodInput N h4 h8) :
    16∣reading N false-h4 ∧ 16∣reading N true-h8 ∧
    64∣(reading N false-h4)+(reading N true-h8) := by
  have h4eq := (native large one false).2
  have h8eq := (native large one true).2
  change NegativeEightMoments.first (4*N) (twist N false)= -(4*(N:ℤ))*_ at h4eq
  change NegativeEightMoments.first (4*(2*N)) (twist N true)= -(4*((2*N:ℕ):ℤ))*_ at h8eq
  rw [show 4*(2*N)=8*N by ring] at h8eq
  have p4 := PrimeFactors.NegativeEightSquareReading.first_period N false
  have p8 := PrimeFactors.NegativeEightSquareReading.first_period N true
  change NegativeEightMoments.first (4*N) _=period4 N at p4
  change NegativeEightMoments.first (8*N) _=period8 N at p8
  rw [p4] at h4eq; rw [p8] at h8eq
  simp only [quarterLength, Bool.false_eq_true,if_false,if_true] at h4eq h8eq
  push_cast at h8eq
  have npos : 0<(N:ℤ) := by positivity
  have u : (∑ a∈range N,twist N false a)=h4 := by
    apply (mul_left_cancel₀ (b:=_) (by positivity : 4*(N:ℤ)≠0))
    linarith only [h4eq,periods.four]
  have v : (∑ a∈range (2*N),twist N true a)=h8 := by
    apply (mul_left_cancel₀ (b:=_) (by positivity : 8*(N:ℤ)≠0))
    linarith only [h8eq,periods.eight]
  have diff (b : Bool) : reading N b-∑ a∈range (quarterLength N b),twist N b a =
      ∑ a∈range (quarterLength N b),twist N b a*(weight (quarterLength N b) a-1) := by
    unfold reading
    simp only [mul_sub,mul_one,sum_sub_distrib]
  have d4 := diff false
  have d8 := diff true
  simp only [quarterLength,Bool.false_eq_true,if_false,if_true] at d4 d8
  have both := rows large one
  rw [←u,←v,d4,d8,both.1,both.2]
  exact row_gaps large one ns

/-- For two distinct odd primes, divisibility of the sum of the two
integer readings by eight decides the square question for 2. This finite
theorem requires only the indicated hypotheses on the primes. -/
theorem square_iff {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : p≠2) (qo : q≠2) (one : p*q%8=1) :
    8∣reading (p*q) false+reading (p*q) true ↔ IsSquare (2:ZMod (p*q)) := by
  have large : 1<p*q := pp.one_lt.trans_le (Nat.le_mul_of_pos_right p qp.pos)
  have sf := (Nat.squarefree_mul ((Nat.coprime_primes pp qp).mpr ne)).mpr ⟨pp.squarefree,qp.squarefree⟩
  have ns : ¬IsSquare (p*q) := by
    rintro ⟨t,e⟩
    have h := Nat.isUnit_iff.mp (sf t (e ▸ dvd_refl _))
    simp [h] at e
    omega
  obtain ⟨h4,h8,periods⟩ := integer_periods one ns
  have d := (congruences large one ns periods).2.2
  have f := from_periods large one sf periods
  rw [eighth_eq_Ioc] at f
  change h4+h8=4*JacobiEighthParity.characterSum (p*q) (p*q/8) at f
  rw [←JacobiEighthParity.even_iff_two pp qp ne po qo one,ZMod.intCast_zmod_eq_zero_iff_dvd]
  omega

private noncomputable def digit33 (s : ℕ) : ℤ :=
  (if s%3=0 then 0 else if s%3=1 then 1 else -1)*
  (if s%11=0 then 0 else if s%11=1 ∨ s%11=3 ∨ s%11=4 ∨ s%11=5 ∨ s%11=9 then 1 else -1)

private theorem symbol33 (a : ℕ) : jacobiSym a 33=digit33 (a%33) := by
  have lookup : ∀ k : Fin 33, jacobiSym k.val 33 = digit33 k.val := by
    intro k
    fin_cases k <;> norm_num [digit33,Fin.isValue]
  have per := jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr (Nat.mod_modEq a 33))
  exact per.symm.trans (lookup ⟨_,Nat.mod_lt _ (by decide)⟩)

/-- At N=33 the two congruences modulo 16 and the summed congruence
modulo 64 all fail at the next power of two. The actual signed moments
at minus two are negative. -/
theorem control_33 :
    reading 33 false= -3212 ∧ reading 33 true= -18472 ∧
    (∑ a∈range 33,twist 33 false a)=4 ∧ (∑ a∈range 66,twist 33 true a)=8 ∧
    ¬(32:ℤ)∣-3212-4 ∧ ¬(32:ℤ)∣-18472-8 ∧ ¬(128:ℤ)∣(-3212-4)+(-18472-8) := by
  unfold reading twist
  simp_rw [symbol33]
  decide +kernel

end
end PrimeFactors.NegativeTwoClassResidues
