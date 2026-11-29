import PrimeFactors.AffineNonsquareSign
import Mathlib.Tactic

/-! # From two complete quadratic character periods to the first eighth

For squarefree N > 1 congruent to 1 modulo 8, the discriminants −4N and
−8N are fundamental, both with two roots of unity. The finite Dirichlet
class-number formula expresses −|D|h(D) as the full first moment of the
Kronecker character. We use the factorization of these characters as the
Jacobi symbol with denominator N times the character of −4 or −8.
The two full-period equations are the only external inputs to
`from_periods`. The finite transform `period_identity` is unconditional.

For the full-period formula see
[Tomé, Eq. (1.2)](https://arxiv.org/abs/2307.16775).
-/

namespace PrimeFactors.EighthClassNumberTransform
open Finset

/-- Sum of the Jacobi symbol over positive t ≤ floor(N/8). -/
noncomputable def eighth (N : ℕ) : ℤ := ∑ t ∈ Icc 1 (N/8), jacobiSym t N

theorem eighth_eq_Ioc (N : ℕ) :
    eighth N = ∑ t ∈ Ioc 0 (N/8), jacobiSym t N := by
  apply sum_congr _ (fun _ _ => rfl)
  ext t
  simp only [mem_Icc, mem_Ioc]
  omega

private abbrev J (N t : ℕ) := jacobiSym (t:ℤ) N
private abbrev c4 (t : ℕ) := ZMod.χ₄ t
private abbrev c8 (t : ℕ) := ZMod.χ₈' t

/-- A complete unnormalized first moment over dN consecutive integers. -/
noncomputable def period (N d : ℕ) (c : ℕ → ℤ) : ℤ :=
  ∑ a ∈ range (d*N), (a:ℤ)*c a*J N a

noncomputable def period4 (N : ℕ) := period N 4 c4
noncomputable def period8 (N : ℕ) := period N 8 c8

private theorem blocks (d N : ℕ) (f : ℕ → ℤ) :
    ∑ a ∈ range (d*N), f a = ∑ s ∈ range N, ∑ k ∈ range d, f (s+k*N) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    simp only [sum_range_succ, sum_add_distrib, add_comm (d*N)]

private theorem period_blocks (N d : ℕ) (c : ℕ → ℤ) :
    period N d c = ∑ s ∈ range N,
      (∑ k ∈ range d, (((s:ℤ)+k*N)*c (s+k*N))) * J N s := by
  rw [period, blocks]
  apply sum_congr rfl
  intro s _
  rw [sum_mul]
  apply sum_congr rfl
  intro k _
  have eq : s+k*N ≡ s [MOD N] := by simp [Nat.ModEq]
  have same := jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr eq)
  simp only [J, Nat.cast_add, Nat.cast_mul] at same ⊢
  rw [same]

private theorem row (N s : ℕ) (one : N%8=1) :
    2*(∑ k ∈ range 4, (((s:ℤ)+k*N)*c4 (s+k*N))) +
      (∑ k ∈ range 8, (((s:ℤ)+k*N)*c8 (s+k*N))) =
      (if s%8=0 ∨ s%8=1 then -12 else 4)*(N:ℤ) := by
  let i : Fin 8 := ⟨s%8,Nat.mod_lt _ (by decide)⟩
  have clear (k : ℕ) : s+k*N ≡ i.val+k [MOD 8] := by
    have e : N ≡ 1 [MOD 8] := one
    exact (Nat.mod_modEq s 8).symm.add (by simpa using e.mul_left k)
  have mod4 (k : ℕ) : c4 (s+k*N) = c4 (i.val+k) :=
    congrArg ZMod.χ₄ ((ZMod.natCast_eq_natCast_iff ..).mpr ((clear k).of_dvd (by decide)))
  have mod8 (k : ℕ) : c8 (s+k*N) = c8 (i.val+k) :=
    congrArg ZMod.χ₈' ((ZMod.natCast_eq_natCast_iff ..).mpr (clear k))
  have table : ∀ a : Fin 8, (∑ k ∈ range 4, c4 (a.val+k))=0 ∧
      (∑ k ∈ range 8, c8 (a.val+k))=0 ∧
      2*(∑ k ∈ range 4, (k:ℤ)*c4 (a.val+k))+(∑ k ∈ range 8, (k:ℤ)*c8 (a.val+k)) =
        (if a.val=0 ∨ a.val=1 then -12 else 4) := by decide +kernel
  have expand (d : ℕ) (f : ℕ → ℤ) :
      ∑ k ∈ range d, ((s:ℤ)+k*N)*f k =
        s*(∑ k ∈ range d, f k) + N*(∑ k ∈ range d, (k:ℤ)*f k) := by
    rw [mul_sum, mul_sum, ←sum_add_distrib]
    apply sum_congr rfl
    intro k _
    ring
  obtain ⟨zero4,zero8,both⟩ := table i
  simp only [mod4,mod8]
  rw [expand 4 (fun k => c4 (i.val+k)), expand 8 (fun k => c8 (i.val+k)), zero4, zero8]
  change _ = (if i.val=0 ∨ i.val=1 then -12 else 4)*(N:ℤ)
  linear_combination (N:ℤ)*both

private theorem complete_zero {N : ℕ} (odd : Odd N) (ns : ¬IsSquare N) :
    ∑ s ∈ range N, J N s = 0 := by
  obtain ⟨a,neg⟩ := AffineNonsquareSign.nonprincipal odd ns
  have cop : N.Coprime a := by
    by_contra h
    have bad : (a:ℤ).gcd N ≠ 1 := by
      simpa only [Int.gcd_natCast_natCast, Nat.gcd_comm a N] using h
    have z := jacobiSym.eq_zero_iff.mpr ⟨odd.pos.ne',bad⟩
    omega
  let f (t : ℕ) := a*t % N
  have inj : Set.InjOn f (range N) := by
    intro x hx y hy eq
    exact (Nat.ModEq.cancel_left_of_coprime cop eq).eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  have cover : (range N).image f = range N := by
    apply eq_of_subset_of_card_le (fun x hx => ?_) (by rw [card_image_of_injOn inj])
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ odd.pos)
  have flip (t : ℕ) : J N (f t) = -J N t := by
    have same := jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr (Nat.mod_modEq (a*t) N))
    change J N (a*t%N) = _
    rw [show J N (a*t%N) = J N (a*t) from same]
    simp [J, Nat.cast_mul, jacobiSym.mul_left, neg]
  have perm := sum_image (f:=J N) inj
  rw [cover] at perm
  simp only [flip,sum_neg_distrib] at perm
  omega

private theorem symbol_eight {N : ℕ} (one : N%8=1) (t : ℕ) : J N (8*t) = J N t := by
  have odd : Odd N := Nat.odd_iff.mpr (by omega)
  have two : jacobiSym 2 N=1 := by
    rw [jacobiSym.at_two odd, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [one, Nat.odd_iff.mp odd]
  have eight : jacobiSym 8 N=1 := by
    rw [show (8:ℤ)=2^3 by decide, jacobiSym.pow_left, two, one_pow]
  simp [J, Nat.cast_mul, jacobiSym.mul_left, eight]

private theorem reflect {N s : ℕ} (one : N%8=1) (le : s≤N) :
    J N (N-s) = J N s := by
  have odd : Odd N := Nat.odd_iff.mpr (by omega)
  have four : N%4=1 := by omega
  have same : ((N-s:ℕ):ℤ) ≡ -(s:ℤ) [ZMOD N] := by
    rw [Nat.cast_sub le]
    simp [sub_eq_add_neg]
  exact (jacobiSym.mod_left' same).trans (by simp [jacobiSym.neg _ odd,ZMod.χ₄_nat_one_mod_four four])

private def lane (N r : ℕ) := (range N).filter fun s => s%8=r

private theorem lane_sums {N : ℕ} (large : 1<N) (one : N%8=1) :
    (∑ s ∈ lane N 0, J N s)=eighth N ∧ (∑ s ∈ lane N 1, J N s)=eighth N := by
  let positive := (lane N 0).erase 0
  have posmem {s : ℕ} : s ∈ positive ↔ s≠0 ∧ s<N ∧ s%8=0 := by simp [positive,lane]
  have mul8 : (∑ t ∈ Icc 1 (N/8), J N t) = ∑ s ∈ positive, J N s := by
    apply sum_bij (fun t _ => 8*t)
    · intro t ht
      obtain ⟨_,_⟩ := mem_Icc.mp ht
      rw [posmem]
      omega
    · intro a ha b hb eq
      omega
    · intro s hs
      obtain ⟨_,_,_⟩ := posmem.mp hs
      exact ⟨s/8,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro t _
      exact (symbol_eight one t).symm
  have forward : (∑ s ∈ lane N 1, J N s) = ∑ s ∈ positive, J N s := by
    apply sum_nbij' (N-·) (N-·)
    · intro s hs
      obtain ⟨lt,eq⟩ := mem_filter.mp hs
      have := mem_range.mp lt
      rw [posmem]
      omega
    · intro s hs
      obtain ⟨_,_,_⟩ := posmem.mp hs
      simp [lane]
      omega
    · intro s hs
      have := mem_range.mp (mem_filter.mp hs).1
      omega
    · intro s hs
      have := (posmem.mp hs).2.1
      omega
    · intro s hs
      exact (reflect one (mem_range.mp (mem_filter.mp hs).1).le).symm
  have zeroIn : 0∈lane N 0 := by simp [lane]; omega
  have remove := sum_erase_add (lane N 0) (J N) zeroIn
  simp only [J, Nat.cast_zero, jacobiSym.zero_left large, add_zero] at remove
  exact ⟨remove.symm.trans mul8.symm, forward.trans mul8.symm⟩

/-- Finite transform before any identification with ideal class numbers.
It also holds for nonsquare imprimitive denominators in this residue class. -/
theorem period_identity {N : ℕ} (large : 1<N) (one : N%8=1) (ns : ¬IsSquare N) :
    2*period4 N + period8 N = -32*(N:ℤ)*eighth N := by
  have odd : Odd N := Nat.odd_iff.mpr (by omega)
  obtain ⟨zero,first⟩ := lane_sums large one
  have addWeights (s : ℕ) :
      (if s%8=0 ∨ s%8=1 then -12 else 4)*(N:ℤ)*J N s =
      4*(N:ℤ)*J N s - 16*(N:ℤ)*(if s%8=0 then J N s else 0) -
        16*(N:ℤ)*(if s%8=1 then J N s else 0) := by
    by_cases h0 : s%8=0 <;> by_cases h1 : s%8=1 <;> simp_all <;> ring
  rw [period4,period8,period_blocks,period_blocks,mul_sum,←sum_add_distrib]
  calc
    _ = ∑ s ∈ range N, (if s%8=0 ∨ s%8=1 then -12 else 4)*(N:ℤ)*J N s := by
      apply sum_congr rfl
      intro s _
      linear_combination (J N s)*(row N s one)
    _ = _ := by
      simp only [addWeights, sum_sub_distrib, ←mul_sum, ←sum_filter]
      change 4*(N:ℤ)*(∑ s ∈ range N, J N s) - 16*(N:ℤ)*(∑ s ∈ lane N 0, J N s) -
        16*(N:ℤ)*(∑ s ∈ lane N 1, J N s) = _
      rw [complete_zero odd ns,zero,first]
      ring

/-- The ordinary finite Dirichlet class-number formulas for the two
negative fundamental discriminants, with the factors −4N and −8N intact. -/
structure PeriodInput (N : ℕ) (h4 h8 : ℤ) : Prop where
  four : 4*(N:ℤ)*h4 = -period4 N
  eight : 8*(N:ℤ)*h8 = -period8 N

theorem from_periods {N : ℕ} (large : 1<N) (one : N%8=1) (free : Squarefree N)
    {h4 h8 : ℤ} (periods : PeriodInput N h4 h8) : h4+h8=4*eighth N := by
  have ns : ¬IsSquare N := by
    rintro ⟨t,rfl⟩
    have unit := free t (dvd_refl _)
    have h := Nat.isUnit_iff.mp unit
    simp [h] at large
  have id := period_identity large one ns
  have cancel : (8*(N:ℤ))*(h4+h8-4*eighth N)=0 := by
    linear_combination 2*periods.four + periods.eight - id
  have nz : 8*(N:ℤ)≠0 := by positivity
  linarith only [(mul_eq_zero.mp cancel).resolve_left nz]

end PrimeFactors.EighthClassNumberTransform
