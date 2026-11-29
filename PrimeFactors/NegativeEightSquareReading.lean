import PrimeFactors.NegativeEightClassResidue

/-! # The mod-eight character reading in two finite Bernoulli moments -/

namespace PrimeFactors.NegativeEightSquareReading

open Finset NegativeEightMoments EighthClassNumberTransform
open private PrimeFactors.EighthClassNumberTransform.blocks PrimeFactors.EighthClassNumberTransform.complete_zero
  from PrimeFactors.EighthClassNumberTransform

theorem delta_add {k : ℕ} {a b c d : ℚ} (h : Delta k a b) (g : Delta k c d) :
    Delta k (a+c) (b+d) := by
  obtain ⟨z,w,ow,h⟩ := h
  obtain ⟨v,u,ou,g⟩ := g
  refine ⟨u*z+w*v,w*u,ow.mul ou,?_⟩
  push_cast
  linear_combination (u:ℚ)*h+(w:ℚ)*g

theorem delta_trans {k : ℕ} {a b c : ℚ} (h : Delta k a b) (g : Delta k b c) :
    Delta k a c := by
  obtain ⟨z,w,ow,eq⟩ := delta_add h g
  exact ⟨z,w,ow,by linear_combination eq⟩

theorem delta_symm {k : ℕ} {a b : ℚ} (h : Delta k a b) : Delta k b a := by
  obtain ⟨z,w,ow,h⟩ := h
  exact ⟨-z,w,ow,by push_cast; linear_combination -h⟩

/-- On integers the odd-denominator congruence is ordinary divisibility. -/
theorem delta_int {k : ℕ} {a b : ℤ} :
    Delta k (a:ℚ) (b:ℚ) ↔ (2:ℤ)^k ∣ a-b := by
  constructor
  · rintro ⟨z,w,⟨v,hv⟩,h⟩
    have cop : IsCoprime (2:ℤ) w := ⟨-v,1,by linarith only [hv]⟩
    have eq : w*(a-b)=(2:ℤ)^k*z := by exact_mod_cast h
    exact cop.pow_left.dvd_of_dvd_mul_left ⟨z,eq⟩
  · rintro ⟨z,h⟩
    refine ⟨z,1,by decide,?_⟩
    simpa using (show (a:ℚ)-b=(2:ℚ)^k*z by exact_mod_cast h)

private def multiplier (eight : Bool) : ℕ := if eight then 8 else 4
private noncomputable def dyadic (eight : Bool) (a : ℕ) : ℤ := if eight then ZMod.χ₈' a else ZMod.χ₄ a

/-- The Jacobi character multiplied by the odd character at 4 or 8. -/
noncomputable def twist (N : ℕ) (eight : Bool) (a : ℕ) : ℤ := dyadic eight a * jacobiSym a N

/-- Sum of finite ninth-Bernoulli-polynomial values at their native periods. -/
noncomputable def pair (N : ℕ) : ℚ :=
  value (4*N) (twist N false) + value (8*N) (twist N true)

private theorem vanishes (N : ℕ) (eight : Bool) (a : ℕ) (ev : Even a) : twist N eight a=0 := by
  cases eight
  · change ZMod.χ₄ (a:ZMod 4)*_ = 0
    rw [ZMod.χ₄_nat_eq_if_mod_four,if_pos (Nat.even_iff.mp ev),zero_mul]
  · change ZMod.χ₈' (a:ZMod 8)*_ = 0
    rw [ZMod.χ₈'_nat_eq_if_mod_eight,if_pos (Nat.even_iff.mp ev),zero_mul]

private theorem reflection {N : ℕ} (one : N%8=1) (eight : Bool)
    (a : ℕ) (small : a≤multiplier eight*N) :
    twist N eight (multiplier eight*N-a)= -twist N eight a := by
  let b := multiplier eight
  have le : a≤b*N := small
  have evenN : Odd N := Nat.odd_iff.mpr (by omega)
  have cong : ((b*N-a:ℕ):ℤ) ≡ -(a:ℤ) [ZMOD (N:ℤ)] := by
    rw [Nat.cast_sub le,Int.modEq_iff_dvd]
    exact ⟨-(b:ℤ),by push_cast; ring⟩
  have j : jacobiSym (b*N-a:ℕ) N=jacobiSym a N := by
    rw [jacobiSym.mod_left' cong,jacobiSym.neg _ evenN,
      ZMod.χ₄_nat_one_mod_four (by omega : N%4=1),one_mul]
  have d : dyadic eight (b*N-a) = -dyadic eight a := by
    cases eight
    · have eq : ((b*N-a:ℕ):ZMod 4) = -(a:ZMod 4) := by
        rw [Nat.cast_sub le,Nat.cast_mul]; change (4:ZMod 4)*_ - _ = _
        rw [show (4:ZMod 4)=0 by decide,zero_mul,zero_sub]
      have neg : ∀ x : ZMod 4, ZMod.χ₄ (-x)= -ZMod.χ₄ x := by decide +kernel
      exact (congrArg ZMod.χ₄ eq).trans (neg _)
    · have eq : ((b*N-a:ℕ):ZMod 8) = -(a:ZMod 8) := by
        rw [Nat.cast_sub le,Nat.cast_mul]; change (8:ZMod 8)*_ - _ = _
        rw [show (8:ZMod 8)=0 by decide,zero_mul,zero_sub]
      have neg : ∀ x : ZMod 8, ZMod.χ₈' (-x)= -ZMod.χ₈' x := by decide +kernel
      exact (congrArg ZMod.χ₈' eq).trans (neg _)
  change dyadic eight (b*N-a)*jacobiSym (b*N-a:ℕ) N = -(_*_)
  rw [j,d,neg_mul]

private theorem mass_zero {d : ℕ} (dp : 0<d) (f : ℕ → ℤ) (zero : f 0=0)
    (flip : ∀ a, 0<a → a<d → f (d-a)= -f a) : ∑ a∈range d,f a=0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero dp.ne'
  rw [sum_range_succ',zero,add_zero]
  have rev := sum_range_reflect (fun a => f (a+1)) k
  have matchSum : (∑ a∈range k,f (k-1-a+1)) = -(∑ a∈range k,f (a+1)) := by
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro a ha
    have h := mem_range.mp ha
    rw [show k-1-a+1=k+1-(a+1) by omega,flip (a+1) (by omega) (by omega)]
  omega

private theorem first_period (N : ℕ) (eight : Bool) :
    first (multiplier eight*N) (twist N eight) =
      if eight then period8 N else period4 N := by
  cases eight <;> simp only [multiplier, Bool.false_eq_true, if_false, if_true,
    first,period4,period8,period,twist,dyadic]
  all_goals apply sum_congr rfl; intro a _; ring

private theorem component {N : ℕ} (one : N%8=1) {h4 h8 : ℤ}
    (periods : PeriodInput N h4 h8) (eight : Bool) :
    Delta 3 (value (multiplier eight*N) (twist N eight)) (if eight then h8 else h4 : ℤ) := by
  have oddN := Nat.odd_iff.mpr (by omega : N%2=1)
  have branch : multiplier eight=4 ∨ multiplier eight=8 := by cases eight <;> decide
  have npos := oddN.pos
  have pos : 0<multiplier eight*N := by rcases branch with e|e <;> rw [e] <;> positivity
  have reflect := fun a (_ : 0<a) (lt : a<multiplier eight*N) => reflection one eight a lt.le
  apply NegativeEightClassResidue.congruence branch oddN (twist N eight) (vanishes N eight) reflect
    (mass_zero pos _ (vanishes N eight 0 (by decide)) reflect)
  rw [first_period]
  cases eight
  · simpa [multiplier] using (show period4 N= -(4*(N:ℤ))*h4 by linarith only [periods.four])
  · simpa [multiplier] using (show period8 N= -(8*(N:ℤ))*h8 by linarith only [periods.eight])

/-- Reading modulo eight at the original two periods. The integer witnesses
need only satisfy the two complete first-moment equations. -/
theorem eighth_residue {N : ℕ} (large : 1<N) (one : N%8=1) (free : Squarefree N)
    {h4 h8 : ℤ} (periods : PeriodInput N h4 h8) :
    Delta 3 (pair N) ((4*eighth N:ℤ):ℚ) := by
  rw [←from_periods large one free periods,Int.cast_add]
  exact delta_add (component one periods false) (component one periods true)

/-- The zero residue is exactly an even first-eighth sum. An odd sum gives
the other possible residue, four. The input may be any odd, squarefree
denominator greater than one in this congruence class. -/
theorem parity {N : ℕ} (large : 1<N) (one : N%8=1) (free : Squarefree N)
    {h4 h8 : ℤ} (periods : PeriodInput N h4 h8) :
    (Delta 3 (pair N) 0 ↔ 2 ∣ eighth N) ∧
    (Delta 3 (pair N) 4 ↔ ¬2 ∣ eighth N) := by
  have base := eighth_residue large one free periods
  have shift (r : ℤ) :
      Delta 3 (pair N) (r:ℚ) ↔ (8:ℤ) ∣ 4*eighth N-r := by
    constructor
    · intro h
      exact delta_int.mp (delta_trans (delta_symm base) h)
    · intro h
      exact delta_trans base (delta_int.mpr h)
  constructor
  · exact (shift 0).trans (show (8:ℤ) ∣ 4*eighth N-0 ↔ 2 ∣ eighth N by omega)
  · have oddCase (a : ℤ) : (8:ℤ) ∣ 4*a-4 ↔ ¬2 ∣ a := by omega
    exact (shift 4).trans (oddCase _)

/-- For two distinct odd primes, the finite pair tests whether 2 is a
quadratic residue of the known product. -/
theorem square_iff {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : p≠2) (qo : q≠2) (one : p*q%8=1) {h4 h8 : ℤ}
    (periods : PeriodInput (p*q) h4 h8) :
    Delta 3 (pair (p*q)) 0 ↔ IsSquare (2:ZMod (p*q)) := by
  have large : 1<p*q := pp.one_lt.trans_le (Nat.le_mul_of_pos_right p qp.pos)
  have free := (Nat.squarefree_mul ((Nat.coprime_primes pp qp).mpr ne)).mpr ⟨pp.squarefree,qp.squarefree⟩
  rw [(parity large one free periods).1,←JacobiEighthParity.even_iff_two pp qp ne po qo one,
    ZMod.intCast_zmod_eq_zero_iff_dvd,eighth_eq_Ioc]
  rfl

private theorem dyadic_congr (eight : Bool) {a b : ℕ} (h : a≡b [MOD multiplier eight]) :
    dyadic eight a = dyadic eight b := by
  cases eight
  · exact congrArg ZMod.χ₄ ((ZMod.natCast_eq_natCast_iff ..).mpr h)
  · exact congrArg ZMod.χ₈' ((ZMod.natCast_eq_natCast_iff ..).mpr h)

private theorem zero_dyadic {N : ℕ} (one : N%8=1) (eight : Bool) (a : ℕ) :
    ∑ t∈range (multiplier eight),twist N eight (a+t*N) = 0 := by
  let i : Fin 8 := ⟨a%8,Nat.mod_lt _ (by decide)⟩
  have div : multiplier eight ∣ 8 := by cases eight <;> decide
  have per (t : ℕ) : dyadic eight (a+t*N)=dyadic eight (i.val+t) := by
    apply dyadic_congr
    apply Nat.ModEq.of_dvd div
    have n1 : N ≡ 1 [MOD 8] := one
    exact (Nat.mod_modEq a 8).symm.add (by simpa using n1.mul_left t)
  have jac (t : ℕ) : jacobiSym (a+t*N:ℕ) N = jacobiSym a N := by
    apply jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr _)
    simp [Nat.ModEq]
  have lookup : ∀ i : Fin 8, ∀ b : Bool, (∑ t∈range (multiplier b),dyadic b (i.val+t))=0 := by
    decide +kernel
  unfold twist; simp_rw [per,jac]; rw [←sum_mul,lookup,zero_mul]

private theorem zero_jacobi {N : ℕ} (odd : Odd N) (ns : ¬IsSquare N)
    (eight : Bool) (a : ℕ) (cop : N.Coprime (multiplier eight)) :
    ∑ t∈range N,twist N eight (a+t*multiplier eight) = 0 := by
  let b := multiplier eight
  have per (t : ℕ) : dyadic eight (a+t*b) = dyadic eight a := dyadic_congr _ (by simp [Nat.ModEq,b])
  let f (t : ℕ) := (a+t*b)%N
  have inj : Set.InjOn f (range N) := by
    intro j hj k hk eq
    have h : a+j*b ≡ a+k*b [MOD N] := eq
    exact (Nat.ModEq.cancel_right_of_coprime cop (h.add_left_cancel' a)).eq_of_lt_of_lt
      (mem_range.mp hj) (mem_range.mp hk)
  have cover : (range N).image f = range N := by
    apply eq_of_subset_of_card_le _ (by rw [card_image_of_injOn inj])
    intro k hk
    obtain ⟨j,_,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.mod_lt _ odd.pos)
  have reduce (t : ℕ) : jacobiSym (a+t*b:ℕ) N = jacobiSym (f t) N :=
    (jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _))).symm
  have perm := sum_image (f:=fun t : ℕ => jacobiSym t N) inj
  rw [cover] at perm
  change (∑ t∈range N,dyadic eight (a+t*b)*jacobiSym (a+t*b:ℕ) N)=0
  simp_rw [per,reduce]
  rw [←mul_sum,←perm,PrimeFactors.EighthClassNumberTransform.complete_zero odd ns,mul_zero]

/-- In each progression the constant offset drops out with the character
mass, leaving a multiple of its step. -/
private theorem divides_first {m k : ℕ} {χ : ℕ → ℤ}
    (zero : ∀ a, (∑ t∈range k,χ (a+t*m))=0) : (m:ℤ) ∣ first (m*k) χ := by
  rw [first,Nat.mul_comm m k,PrimeFactors.EighthClassNumberTransform.blocks]
  apply dvd_sum
  intro a _
  refine ⟨∑ t∈range k,χ (a+t*m)*(t:ℤ),?_⟩
  push_cast
  simp_rw [mul_add]
  rw [sum_add_distrib,←sum_mul,zero,zero_mul,zero_add,mul_sum]
  apply sum_congr rfl
  intro t _
  ring

/-- Existence of integer witnesses for the two period equations is itself
finite arithmetic. Identifying those integers with actual class numbers
is a separate classical formula. -/
theorem integer_periods {N : ℕ} (one : N%8=1) (ns : ¬IsSquare N) :
    ∃ h4 h8 : ℤ, PeriodInput N h4 h8 := by
  have odd := Nat.odd_iff.mpr (by omega : N%2=1)
  have oneBranch (b : Bool) :
      ∃ h : ℤ, (multiplier b:ℤ)*N*h = -(if b then period8 N else period4 N) := by
    have cop : N.Coprime (multiplier b) := by
      cases b
      · exact (Nat.coprime_two_right.mpr odd).pow_right 2
      · exact (Nat.coprime_two_right.mpr odd).pow_right 3
    have small := divides_first (zero_jacobi odd ns b · cop)
    have large := divides_first (zero_dyadic one b)
    rw [Nat.mul_comm N (multiplier b)] at large
    obtain ⟨z,hz⟩ := cop.symm.isCoprime.mul_dvd small large
    rw [first_period] at hz
    exact ⟨-z,by rw [hz]; ring⟩
  obtain ⟨h4,four⟩ := oneBranch false
  obtain ⟨h8,eight⟩ := oneBranch true
  exact ⟨h4,h8,four,eight⟩

/-- With arbitrary nonsquare odd part in this residue class, the raw
rational moments already determine the eighth sum modulo two. No
analytic or class-number formula is used. -/
theorem finite_eighth_residue {N : ℕ} (large : 1<N) (one : N%8=1) (ns : ¬IsSquare N) :
    Delta 3 (pair N) ((4*eighth N:ℤ):ℚ) := by
  obtain ⟨h4,h8,periods⟩ := integer_periods one ns
  have eq := period_identity large one ns
  have zero : (8*(N:ℤ))*(h4+h8-4*eighth N)=0 := by
    linear_combination 2*periods.four+periods.eight-eq
  have pos : 0<(8*(N:ℤ)) := by positivity
  have same : h4+h8=4*eighth N := by linarith only [(mul_eq_zero.mp zero).resolve_left pos.ne']
  rw [←same,Int.cast_add]
  exact delta_add (component one periods false) (component one periods true)

/-- Under the finite prime-product hypotheses alone, the raw moments have
zero as their common mod-eight sum exactly when 2 has a square root. -/
theorem finite_square_iff {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : p≠2) (qo : q≠2) (one : p*q%8=1) :
    Delta 3 (pair (p*q)) 0 ↔ IsSquare (2:ZMod (p*q)) := by
  have sf := (Nat.squarefree_mul ((Nat.coprime_primes pp qp).mpr ne)).mpr ⟨pp.squarefree,qp.squarefree⟩
  have ns : ¬IsSquare (p*q) := by
    rintro ⟨t,eq⟩
    have unit := sf t (eq ▸ dvd_refl _)
    have ht := Nat.isUnit_iff.mp unit
    have gt := pp.one_lt.trans_le (Nat.le_mul_of_pos_right p qp.pos)
    simp [ht] at eq
    omega
  obtain ⟨_,_,periods⟩ := integer_periods one ns
  exact square_iff pp qp ne po qo one periods

/-- Two unconditional finite controls with opposite readings. -/
theorem controls : Delta 3 (pair 161) 0 ∧ ¬Delta 3 (pair 209) 0 := by
  have yes := finite_square_iff (p:=7) (q:=23) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have no := finite_square_iff (p:=11) (q:=19) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ⟨yes.mpr ⟨18,by decide +kernel⟩,fun h => (by decide +kernel : ¬IsSquare (2:ZMod 209)) (no.mp h)⟩

end PrimeFactors.NegativeEightSquareReading
