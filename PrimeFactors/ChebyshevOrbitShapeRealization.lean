import PrimeFactors.Certificate
import PrimeFactors.TraceFoldedRight
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.FieldTheory.Finite.Basic

/-! Exact collision patterns for the trace map on split prime-field units,
and simultaneous realizability at two unrestricted primes. -/
namespace PrimeFactors.ChebyshevOrbitShapeRealization

open Function TraceFoldedRight

def step {R : Type*} [Ring R] (x : R) : R := x^2-2

/-- All distinct-time equality queries about this seed are determined by its
tail length and period. -/
def Shape {R : Type*} [Ring R] (x : R) (μ len : ℕ) : Prop :=
  ∀ i j : ℕ, i < j → ((step^[i] x = step^[j] x) ↔ μ ≤ i ∧ len ∣ j-i)

/-- A schedule cell uses its starting index and its positive gap. -/
theorem shape_cell {R : Type*} [Ring R] {x : R} {μ len i gap : ℕ}
    (shape : Shape x μ len) (pos : 0 < gap) :
    step^[i] x = step^[i+gap] x ↔ μ ≤ i ∧ len ∣ gap := by
  simpa only [Nat.add_sub_cancel_left] using shape i (i+gap) (by omega)

private theorem step_trace {F : Type*} [Field F] (u : Fˣ) :
    step (trace 1 u) = trace 1 (u^2) := by
  simp only [step, trace, Units.val_one, one_mul, ← inv_pow, Units.val_pow_eq_pow_val]
  linear_combination 2 * Units.mul_inv u

theorem iterate_trace {F : Type*} [Field F] (z : Fˣ) (i : ℕ) :
    step^[i] (trace 1 z) = trace 1 (z^(2^i)) := by
  induction i with
  | zero => simp
  | succ i ih => rw [iterate_succ_apply', ih, step_trace, Nat.pow_succ, pow_mul]

def Signed (d k : ℕ) : Prop := d ∣ 2^k-1 ∨ d ∣ 2^k+1

private theorem split_dvd {μ i d t : ℕ} (od : Odd d) (ot : Odd t) :
    2^μ*d ∣ 2^i*t ↔ μ ≤ i ∧ d ∣ t := by
  constructor
  · intro hit
    have left := (dvd_mul_right (2^μ) d).trans hit
    have right := (dvd_mul_left d (2^μ)).trans hit
    exact ⟨(Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp
      ((ot.coprime_two_left.pow_left μ).dvd_of_dvd_mul_right left),
      (od.coprime_two_right.pow_right i).dvd_of_dvd_mul_left right⟩
  · rintro ⟨tail,cycle⟩
    exact Nat.mul_dvd_mul (pow_dvd_pow _ tail) cycle

/-- Removing the complete 2-part leaves a signed return condition on the odd part. -/
theorem signed_collision {F : Type*} [Field F] (z : Fˣ) {μ d i k : ℕ}
    (order : orderOf z = 2^μ*d) (od : Odd d) (kp : 0 < k) :
    step^[i] (trace 1 z) = step^[i+k] (trace 1 z) ↔ μ ≤ i ∧ Signed d k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero kp.ne'
  set t := 2^(l+1)
  have et : Even t := ⟨2^l,by dsimp [t]; rw [pow_succ]; omega⟩
  have pos : 0<t := Nat.two_pow_pos _
  have minus : Odd (t-1) := by obtain ⟨h,hh⟩ := et; use h-1; omega
  have plus : Odd (t+1) := by obtain ⟨h,hh⟩ := et; use h; omega
  let w := z^(2^i)
  have sub : (w=w^t) ↔ orderOf z ∣ 2^i*(t-1) := by
    rw [orderOf_dvd_iff_pow_eq_one,pow_mul]
    change w = w^t ↔ w^(t-1) = 1
    have power : w^t = w^(t-1)*w := by rw [←pow_succ,Nat.sub_add_cancel pos]
    rw [power]
    constructor
    · intro h
      exact mul_right_cancel (show w^(t-1)*w=1*w by simpa using h.symm)
    · intro h; rw [h,one_mul]
  have add : w*w^t=1 ↔ orderOf z ∣ 2^i*(t+1) := by
    rw [orderOf_dvd_iff_pow_eq_one,pow_mul]
    change w * w^t = 1 ↔ w^(t+1) = 1
    rw [pow_succ']
  rw [iterate_trace, iterate_trace, pow_add, pow_mul, field_match]
  change w=w^t ∨ w*w^t=1 ↔ μ ≤ i ∧ Signed d (l+1)
  rw [sub,add,order,split_dvd od minus,split_dvd od plus]
  exact ⟨fun h => h.elim (fun h => ⟨h.1,Or.inl h.2⟩) (fun h => ⟨h.1,Or.inr h.2⟩),
    fun ⟨h,s⟩ => s.elim (fun c => Or.inl ⟨h,c⟩) (fun c => Or.inr ⟨h,c⟩)⟩

/-- The first positive signed return is precisely the cycle period. -/
theorem shape_of_first {F : Type*} [Field F] (z : Fˣ) {μ d len : ℕ}
    (order : orderOf z = 2^μ*d) (od : Odd d) (lp : 0 < len) (hit : Signed d len)
    (first : ∀ k, 0 < k → Signed d k → len ≤ k) : Shape (trace 1 z) μ len := by
  let x := step^[μ] (trace 1 z)
  have period (k : ℕ) (kp : 0 < k) : IsPeriodicPt step k x ↔ Signed d k := by
    change step^[k] (step^[μ] (trace 1 z)) = step^[μ] (trace 1 z) ↔ _
    rw [← iterate_add_apply, Nat.add_comm, eq_comm, signed_collision z order od kp]
    simp
  have full := (period len lp).mpr hit
  have minpos := full.minimalPeriod_pos lp
  have minEq : minimalPeriod step x = len := le_antisymm (full.minimalPeriod_le lp)
    (first _ minpos ((period _ minpos).mp (isPeriodicPt_minimalPeriod step x)))
  intro i j ij
  rw [show j=i+(j-i) by omega, signed_collision z order od (by omega : 0<j-i),
    ← period (j-i) (by omega), isPeriodicPt_iff_minimalPeriod_dvd, minEq]
  simp

/-- The small exceptional periods avoid identifying an exponent with its negative
too soon. For len≥3 the odd Mersenne modulus works without any primality assumption. -/
def oddPart (len : ℕ) : ℕ := if len=1 then 1 else if len=2 then 5 else 2^len-1

theorem oddPart_first {len : ℕ} (lp : 0 < len) :
    Odd (oddPart len) ∧ Signed (oddPart len) len ∧
      ∀ k, 0 < k → Signed (oddPart len) k → len ≤ k := by
  by_cases one : len=1
  · subst len; exact ⟨by decide,Or.inl (one_dvd _),fun k kp _ => kp⟩
  by_cases two : len=2
  · subst len
    refine ⟨by decide,Or.inr (by decide),fun k kp h => ?_⟩
    by_contra! short
    obtain rfl : k=1 := by omega
    exact (by decide : ¬ (5 ∣ 2^1-1 ∨ 5 ∣ 2^1+1)) h
  have three : 3≤len := by omega
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le three
  rw [oddPart,if_neg one,if_neg two]
  have scale : 2^(3+m)=8*2^m := by rw [pow_add]; norm_num
  have positive := Nat.two_pow_pos m
  refine ⟨⟨4*2^m-1, by omega⟩,Or.inl dvd_rfl,?_⟩
  intro k kp hk
  by_contra! short
  have bound : 2^k ≤ 2^(2+m) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at bound
  norm_num at bound
  have large : 2^1 ≤ 2^k := Nat.pow_le_pow_right (by decide) kp
  norm_num at large
  rcases hk with h|h
  · exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) h
  · exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) h

/-- The requested local orbit occurs in prime fields of unbounded characteristic. -/
theorem local_realization (B μ len : ℕ) (lp : 0 < len) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ x : ZMod p, Shape x μ len := by
  obtain ⟨odd,hit,first⟩ := oddPart_first lp
  let m := 2^μ*oddPart len
  have dp : 0 < oddPart len := by obtain ⟨t,ht⟩ := odd; omega
  have mp : 0<m := Nat.mul_pos (Nat.two_pow_pos _) dp
  obtain ⟨p,hp,big,cong⟩ := Nat.exists_prime_gt_modEq_one B mp.ne'
  letI : Fact p.Prime := ⟨hp⟩
  have div : m ∣ p-1 := (Nat.modEq_iff_dvd' hp.pos).mp cong.symm
  obtain ⟨g,gen⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at gen
  let z := g^(orderOf g/m)
  have order : orderOf z = m := orderOf_pow_orderOf_div (orderOf_pos g).ne' (gen ▸ div)
  exact ⟨p,hp,big,trace 1 z,shape_of_first z order odd lp hit first⟩

/-- A single public integer seed realizes the two specified shapes modulo
distinct primes exceeding B. The primes and seed are constructed for the shapes. -/
theorem simultaneous (B μ₁ len₁ μ₂ len₂ : ℕ) (l₁ : 0 < len₁) (l₂ : 0 < len₂) :
    ∃ p q seed : ℕ, p.Prime ∧ q.Prime ∧ B < p ∧ p < q ∧ seed < p*q ∧
      Shape (seed : ZMod p) μ₁ len₁ ∧ Shape (seed : ZMod q) μ₂ len₂ := by
  obtain ⟨p,hp,bp,x,s⟩ := local_realization B μ₁ len₁ l₁
  obtain ⟨q,hq,pq,y,t⟩ := local_realization p μ₂ len₂ l₂
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact q.Prime := ⟨hq⟩
  let cop := (Nat.coprime_primes hp hq).mpr pq.ne
  let crt := Nat.chineseRemainder cop x.val y.val
  have xp : (crt.val : ZMod p) = x := ((ZMod.natCast_eq_natCast_iff ..).mpr crt.property.1).trans
    (ZMod.natCast_zmod_val x)
  have yq : (crt.val : ZMod q) = y := ((ZMod.natCast_eq_natCast_iff ..).mpr crt.property.2).trans
    (ZMod.natCast_zmod_val y)
  exact ⟨p,q,crt.val,hp,hq,bp,pq,Nat.chineseRemainder_lt_mul cop _ _ hp.ne_zero hq.ne_zero,
    by simpa only [xp] using s,by simpa only [yq] using t⟩

set_option maxRecDepth 8192 in
/-- The same integer seed has shape (4,2) modulo 241 and (1,5) modulo 311. -/
theorem control : ExactFactorization 74951 [241,311] ∧ Shape (27888:ZMod 241) 4 2 ∧
    Shape (27888:ZMod 311) 1 5 := by
  letI : Fact (Nat.Prime 241) := ⟨by norm_num⟩
  letI : Fact (Nat.Prime 311) := ⟨by norm_num⟩
  let a : (ZMod 241)ˣ := ⟨17,156,by decide,by decide⟩
  let b : (ZMod 311)ˣ := ⟨11,198,by decide,by decide⟩
  have ao : orderOf a = 80 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
    · apply Units.ext; decide +kernel
    · intro r hr hd
      rcases hr.dvd_mul.mp (show r ∣ 2^4*5 from hd) with h|h
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 2)).mp
          (hr.dvd_of_dvd_pow h)
        decide +kernel
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp h
        decide +kernel
  have bo : orderOf b = 62 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
    · apply Units.ext; decide +kernel
    · intro r hr hd
      rcases hr.dvd_mul.mp (show r ∣ 2*31 from hd) with h|h
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 2)).mp h
        decide +kernel
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 31)).mp h
        decide +kernel
  obtain ⟨ad,ah,af⟩ := oddPart_first (len:=2) (by decide)
  obtain ⟨bd,bh,bf⟩ := oddPart_first (len:=5) (by decide)
  refine ⟨by norm_num [ExactFactorization],?_,?_⟩
  · rw [show (27888:ZMod 241)=trace 1 a by decide]
    exact shape_of_first a (μ:=4) ao ad (by decide) ah af
  · rw [show (27888:ZMod 311)=trace 1 b by decide]
    exact shape_of_first b (μ:=1) bo bd (by decide) bh bf

end PrimeFactors.ChebyshevOrbitShapeRealization
