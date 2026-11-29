import PrimeFactors.DivisorPrefixModFour
import Mathlib.Data.Nat.Factorization.Root

/-! # Exact parity of a strict two-square shell

The quarter-disk formula takes Jacobi's classical counting identity as its
explicit geometric input. Its arithmetic factors and the subtraction of axes
and diagonals are checked separately.
[Jacobi's two-square identity](https://dlmf.nist.gov/27.13.E7) -/

namespace PrimeFactors.WedgeParitySupport

open Finset ArithmeticFunction DivisorPrefixModFour
open scoped ArithmeticFunction Classical

/-- At a split prime there are e+1 exponent choices. An odd exponent at
an inert prime eliminates all representations. Powers of two do not change
the count in quarter-turn normalization. -/
def localCount (p e : ℕ) : ℕ :=
  if p%4=1 then e+1 else if p=2 ∨ e%2=0 then 1 else 0

private noncomputable def chi : ArithmeticFunction ℤ :=
  ⟨fun n => ZMod.χ₄ n,by decide⟩

private theorem chi_mult : chi.IsMultiplicative :=
  ⟨by decide, fun {a b} _ => by change ZMod.χ₄ ((a*b:ℕ):ZMod 4) = _; rw [Nat.cast_mul,map_mul]; rfl⟩

private theorem local_character {p : ℕ} (hp : p.Prime) (e : ℕ) :
    characterSum (p^e) = localCount p e := by
  rw [characterSum,Nat.sum_divisors_prime_pow hp]
  simp only [Nat.cast_pow,map_pow]
  rcases hp.eq_two_or_odd with rfl | odd
  · have z : ZMod.χ₄ (2:ℕ)=0 := by decide
    rw [z,sum_range_succ']
    simp [localCount]
  · have ne : p≠2 := by omega
    rcases (by omega : p%4=1 ∨ p%4=3) with split | inert
    · rw [ZMod.χ₄_nat_one_mod_four split]
      simp [localCount,split]
    · rw [ZMod.χ₄_nat_three_mod_four inert,neg_one_geom_sum]
      simp only [localCount,inert,reduceCtorEq,if_false,ne,false_or,Nat.even_iff,Nat.cast_ite,
        Nat.cast_zero,Nat.cast_one]
      split_ifs <;> omega

theorem character_product {n : ℕ} (pos : 0<n) :
    characterSum n = (∏ p ∈ n.primeFactors, localCount p (n.factorization p) : ℕ) := by
  let f : ArithmeticFunction ℤ := (ζ : ArithmeticFunction ℤ)*chi
  have eq (x : ℕ) : f x = characterSum x := coe_zeta_mul_apply
  rw [←eq,(isMultiplicative_zeta.natCast.mul chi_mult).multiplicative_factorization f pos.ne',
    Nat.prod_factorization_eq_prod_primeFactors,Nat.cast_prod]
  apply prod_congr rfl
  intro p hp
  exact (eq _).trans (local_character (Nat.prime_of_mem_primeFactors hp) _)

/-- Exactly one axis or diagonal point can arrive at a positive boundary. -/
private theorem sqrt_jump {k n : ℕ} (kp : 0<k) (pos : 0<n) :
    let a := (n/k).sqrt
    let b := ((n-1)/k).sqrt
    b ≤ a ∧ a ≤ b+1 ∧ (b<a → n=k*a^2) := by
  let a := (n/k).sqrt
  let b := ((n-1)/k).sqrt
  have low : k*a^2 ≤ n := by
    apply (Nat.mul_comm ..).trans_le
    exact (Nat.le_div_iff_mul_le kp).mp (Nat.sqrt_le' _)
  have top : n-1 < k*(b+1)^2 := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul kp).mp (Nat.lt_succ_sqrt' _)
  have mono : b ≤ a := Nat.sqrt_le_sqrt (Nat.div_le_div_right (by omega))
  have cap : a ≤ b+1 := by
    by_contra! h
    have := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h (by decide : 2≠0)) kp
    omega
  refine ⟨mono,cap,?_⟩
  change b<a → n=k*a^2
  intro h
  have eq : a=b+1 := by omega
  rw [←eq] at top
  omega

private theorem square_ne_twice_square {a b : ℕ} (bp : b≠0) : a^2 ≠ 2*b^2 := by
  intro eq
  have z := congrArg (fun n : ℕ => n.factorization 2) eq
  simp only [Nat.factorization_mul (by decide : 2≠0) (pow_ne_zero 2 bp),
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Nat.prime_two.factorization_self] at z
  omega

/-- The half of the quarter-turn shell counts exactly the new strict points
after integer division. This includes square and twice-square boundaries. -/
theorem shell_half (jacobi : JacobiTwoSquares) {n : ℕ} (pos : 0<n) :
    ((wedge n).card : ℤ) - (wedge (n-1)).card = characterSum n / 2 := by
  have j := jacobi n pos
  rw [quarter_wedge,quarter_wedge] at j
  push_cast at j
  have u := sqrt_jump (k:=1) (by decide) pos
  simp only [Nat.div_one,one_mul] at u
  have v := sqrt_jump (k:=2) (by decide) pos
  have exclusive : ¬((n-1).sqrt<n.sqrt ∧ ((n-1)/2).sqrt<(n/2).sqrt) := by
    rintro ⟨a,b⟩
    exact square_ne_twice_square (by omega : (n/2).sqrt≠0) ((u.2.2 a).symm.trans (v.2.2 b))
  omega

/-- Two or more odd prime exponents other than the two-adic exponent cannot
contribute a first-order term. At a single such prime only the local first
order coefficient survives. -/
def gate (p e : ℕ) : ℕ := if p=2 ∨ e%2=0 then 1 else 0

def coefficient (p e : ℕ) : ℕ := if p%4=1 then (e+1)/2 else 0

private theorem local_expand (p e : ℕ) :
    localCount p e = gate p e + 2*coefficient p e := by
  simp only [localCount,gate,coefficient]
  split_ifs <;> omega

private theorem first_order {ι : Type*} [DecidableEq ι] (S : Finset ι) (a b : ι → ℕ) :
    (∏ i ∈ S, (a i+2*b i)) ≡ (∏ i ∈ S, a i) +
      2*∑ i ∈ S, b i*(∏ j ∈ S.erase i, a j) [MOD 4] := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert i s hi ih =>
    have expand (j : ι) (hj : j∈s) :
        b j*(∏ k ∈ (insert i s).erase j, a k) = a i*(b j*∏ k ∈ s.erase j, a k) := by
      have ne : j≠i := ne_of_mem_of_not_mem hj hi
      rw [erase_insert_of_ne ne.symm,prod_insert (by simp [hi])]
      ring
    rw [prod_insert hi,prod_insert hi,sum_insert hi,erase_insert hi,
      sum_congr rfl expand,←mul_sum]
    apply ((Nat.ModEq.refl (a i+2*b i)).mul ih).trans
    unfold Nat.ModEq
    ring_nf
    omega

/-- Prime-factor expression for the parity of the complete boundary. Each
term uses one split prime and checks the parity of every other odd exponent. -/
noncomputable def shellSupport (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, coefficient p (n.factorization p) *
    ∏ q ∈ n.primeFactors.erase p, gate q (n.factorization q)

private theorem gate_product_le {ι : Type*} (S : Finset ι) (f : ι → ℕ) (h : ∀ x ∈ S, f x ≤ 1) :
    ∏ x ∈ S, f x ≤ 1 := by
  simpa only [prod_const_one] using (prod_le_prod' h : (∏ x∈S,f x) ≤ ∏ _x∈S,1)

/-- A full if-and-only-if parity test for every positive integer boundary. -/
theorem shell_parity (jacobi : JacobiTwoSquares) {n : ℕ} (pos : 0<n) :
    (wedge n).card ≡ (wedge (n-1)).card + shellSupport n [MOD 2] := by
  have half := shell_half jacobi pos
  rw [character_product pos] at half
  let S := n.primeFactors
  let a := fun p => gate p (n.factorization p)
  let b := fun p => coefficient p (n.factorization p)
  have eq : (∏ p ∈ n.primeFactors, localCount p (n.factorization p)) = ∏ p∈S,(a p+2*b p) :=
    prod_congr rfl (fun p _ => local_expand ..)
  rw [eq] at half
  have expansion := first_order S a b
  have small := gate_product_le S a (fun p _ => by simp [a,gate]; split_ifs <;> omega)
  change _%4 = ((∏ p∈S,a p)+2*shellSupport n)%4 at expansion
  unfold Nat.ModEq
  omega


/-- Odd prime factors whose valuation is odd. The valuation at two is unrestricted. -/
noncomputable def oddKernel (n : ℕ) :=
  n.primeFactors.filter fun p => p≠2 ∧ n.factorization p%2=1

private theorem gates {n p : ℕ} :
    (∏ q ∈ n.primeFactors.erase p, gate q (n.factorization q)) =
      if oddKernel n ⊆ {p} then 1 else 0 := by
  simp only [gate,prod_boole]
  congr 1
  apply propext
  constructor
  · intro h q hq
    obtain ⟨mem,ne,v⟩ := mem_filter.mp hq
    by_contra! no
    have := h q (mem_erase.mpr ⟨by simpa using no,mem⟩)
    omega
  · intro h q hq
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    by_contra! no
    exact ne (mem_singleton.mp (h (mem_filter.mpr ⟨mem,no.1,by omega⟩)))

/-- For square and twice-square boundaries all split valuations are even.
Each split prime contributes half its valuation to the parity count. -/
theorem empty_kernel {n : ℕ} (h : oddKernel n = ∅) :
    shellSupport n = ∑ p ∈ n.primeFactors.filter (fun p => p%4=1), n.factorization p/2 := by
  rw [shellSupport,sum_filter]
  apply sum_congr rfl
  intro p hp
  rw [gates,h,if_pos (empty_subset _),mul_one]
  split_ifs with split
  · have no : p ∉ oddKernel n := by simp [h]
    simp only [oddKernel,mem_filter,hp,true_and,not_and] at no
    simp only [coefficient,split,if_true]
    have := no (by omega)
    omega
  · simp [coefficient,split]

/-- A single odd-valuation prime contributes precisely when it is 1 modulo
four and its own valuation is 1 modulo four. -/
theorem single_kernel {n p : ℕ} (h : oddKernel n = {p}) :
    shellSupport n%2 = if p%4=1 ∧ n.factorization p%4=1 then 1 else 0 := by
  have mem : p∈oddKernel n := by simp [h]
  obtain ⟨hp,_,e⟩ := mem_filter.mp mem
  have eq : shellSupport n = coefficient p (n.factorization p) := by
    rw [shellSupport,sum_eq_single p,gates,h,if_pos (Subset.rfl),mul_one]
    · intro q _ ne
      rw [gates,h,if_neg (by simpa using ne.symm)]
      simp
    · intro no
      exact (no hp).elim
  rw [eq,coefficient]
  split_ifs <;> omega

/-- Two different odd-valuation primes force the shell support to vanish. -/
theorem multiple_kernel {n p q : ℕ} (pMem : p∈oddKernel n) (qMem : q∈oddKernel n)
    (ne : p≠q) : shellSupport n = 0 := by
  apply sum_eq_zero
  intro r _
  rw [gates,if_neg (fun sub => ne ((mem_singleton.mp (sub pMem)).trans (mem_singleton.mp (sub qMem)).symm)),mul_zero]

/-- Every odd valuation other than possibly the one at two vanishes exactly
at the squares and twice-squares. The square factor is constructed from the
floors of the prime valuations divided by two. -/
theorem empty_kernel_iff {n : ℕ} (pos : 0<n) :
    oddKernel n = ∅ ↔ ∃ t : ℕ, n=t^2 ∨ n=2*t^2 := by
  have outside {p : ℕ} (hp : p∉n.primeFactors) : n.factorization p = 0 := by
    change p ∉ n.factorization.support at hp
    exact Finsupp.not_mem_support_iff.mp hp
  constructor
  · intro h
    let t := Nat.floorRoot 2 n
    let e := n.factorization 2%2
    have tn : t≠0 := Nat.floorRoot_ne_zero.mpr ⟨by decide,pos.ne'⟩
    have build : n = 2^e*t^2 := by
      apply Nat.eq_of_factorization_eq pos.ne' (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ tn))
      intro p
      simp only [t,Nat.factorization_mul (pow_ne_zero e (by decide : 2≠0)) (pow_ne_zero 2 tn),
        Nat.prime_two.factorization_pow,Nat.factorization_pow,Finsupp.add_apply,
        Finsupp.smul_apply,smul_eq_mul,Nat.factorization_floorRoot,Finsupp.floorDiv_apply,Nat.floorDiv_eq_div]
      by_cases eq : p=2
      · subst p; simp [e]; omega
      · simp only [Finsupp.single_eq_of_ne (Ne.symm eq),zero_add]
        by_cases mem : p∈n.primeFactors
        · have no : p∉oddKernel n := by simp [h]
          have v : n.factorization p%2≠1 := fun hv => no (mem_filter.mpr ⟨mem,eq,hv⟩)
          omega
        · simp [outside mem]
    refine ⟨t,?_⟩
    rcases (by dsimp [e]; omega : e=0 ∨ e=1) with z | o
    · exact Or.inl (by simpa [z] using build)
    · exact Or.inr (by simpa [o] using build)
  · rintro ⟨t,rfl|rfl⟩
    · apply eq_empty_of_forall_not_mem
      intro p hp
      have := (mem_filter.mp hp).2.2
      simp [Nat.factorization_pow] at this
    · apply eq_empty_of_forall_not_mem
      intro p hp
      obtain ⟨_,ne,v⟩ := mem_filter.mp hp
      have tn : t^2≠0 := by omega
      simp only [Nat.factorization_mul (by decide : 2≠0) tn,Nat.factorization_pow,Finsupp.smul_apply,
        smul_eq_mul,Finsupp.add_apply,Nat.prime_two.factorization,Finsupp.single_eq_of_ne (Ne.symm ne),
        zero_add,Nat.mul_mod_right,Nat.zero_mod] at v
      omega

/-- The full wedge parity telescopes the exact local support counts. -/
theorem support_prefix (jacobi : JacobiTwoSquares) (D : ℕ) :
    (wedge D).card ≡ ∑ n∈Icc 1 D, shellSupport n [MOD 2] := by
  induction D with
  | zero => decide +kernel
  | succ d ih =>
    rw [sum_Icc_succ_top (by omega : 1≤d+1)]
    exact (shell_parity jacobi (by omega : 0<d+1)).trans (ih.add_right _)


private theorem outside_value {n p : ℕ} (h : p∉n.primeFactors) : n.factorization p = 0 :=
  Finsupp.not_mem_support_iff.mp h

private theorem kernel_mem {n q : ℕ} :
    q∈oddKernel n ↔ q≠2 ∧ n.factorization q%2=1 := by
  simp only [oddKernel,mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  by_contra no
  rw [outside_value no] at h
  omega

private theorem unmarked {n : ℕ} :
    oddKernel n=∅ ↔ ∀ q, q≠2 → n.factorization q%2=0 := by
  rw [eq_empty_iff_forall_not_mem]
  simp only [kernel_mem,not_and]
  constructor <;> intro h q ne <;> have := h q ne <;> omega

private theorem others_unmarked {n p : ℕ} :
    oddKernel n ⊆ {p} ↔ ∀ q, q≠p → q≠2 → n.factorization q%2=0 := by
  constructor
  · intro h q ne odd
    by_contra! no
    exact ne (mem_singleton.mp (h (kernel_mem.mpr ⟨odd,by omega⟩)))
  · intro h q hq
    apply mem_singleton.mpr
    by_contra! ne
    obtain ⟨odd,one⟩ := kernel_mem.mp hq
    have := h q ne odd
    omega

private theorem quotient_kernel {n p j : ℕ} (hp : p.Prime) (odd : p≠2) (div : p^j∣n) :
    oddKernel (n/p^j)=∅ ↔ oddKernel n⊆{p} ∧ (n.factorization p-j)%2=0 := by
  rw [unmarked,others_unmarked,Nat.factorization_div div,hp.factorization_pow]
  simp only [Finsupp.tsub_apply]
  constructor
  · intro h
    refine ⟨fun q ne odd => ?_,?_⟩
    · simpa only [Finsupp.single_eq_of_ne (Ne.symm ne),Nat.sub_zero] using h q odd
    · simpa using h p odd
  · rintro ⟨rest,self⟩ q nq
    by_cases eq : q=p
    · subst q; simpa using self
    · simpa only [Finsupp.single_eq_of_ne (Ne.symm eq),Nat.sub_zero] using rest q eq nq

private theorem exponent_count {e J : ℕ} (le : e≤J) :
    (∑ j∈Icc 1 J, if j≤e ∧ (e-j)%2=0 then 1 else 0) = (e+1)/2 := by
  rw [sum_boole]
  have eq : (Icc 1 J).filter (fun j => j≤e ∧ (e-j)%2=0) =
      (range ((e+1)/2)).image (fun k => e-2*k) := by
    ext j
    simp only [mem_filter,mem_Icc,mem_image,mem_range]
    constructor
    · rintro ⟨⟨_,_⟩,_,_⟩
      exact ⟨(e-j)/2,by omega,by omega⟩
    · rintro ⟨k,hk,rfl⟩
      omega
  rw [eq,card_image_of_injOn]
  · simp
  · intro a ha b hb id
    simp only [mem_coe,mem_range] at ha hb
    dsimp at id
    omega

/-- The positive prime-power levels whose remaining cofactor is square or
twice-square. A prime with valuation e contributes exactly (e+1)/2 levels
when all other odd valuations are even. -/
noncomputable def powerTerm (n p j : ℕ) : ℕ :=
  if p^j∣n ∧ oddKernel (n/p^j)=∅ then 1 else 0

theorem prime_levels {n p J : ℕ} (pos : 0<n) (hp : p.Prime) (split : p%4=1)
    (le : n.factorization p ≤ J) :
    (∑ j∈Icc 1 J, powerTerm n p j) =
      coefficient p (n.factorization p) * ∏ q ∈ n.primeFactors.erase p, gate q (n.factorization q) := by
  rw [gates,coefficient,if_pos split]
  have odd : p≠2 := by omega
  by_cases clean : oddKernel n⊆{p}
  · rw [if_pos clean,mul_one,←exponent_count le]
    apply sum_congr rfl
    intro j _
    simp only [powerTerm]
    congr 1
    apply propext
    rw [←hp.pow_dvd_iff_le_factorization pos.ne']
    constructor <;> rintro ⟨d,h⟩
    · exact ⟨d,((quotient_kernel hp odd d).mp h).2⟩
    · exact ⟨d,(quotient_kernel hp odd d).mpr ⟨clean,h⟩⟩
  · rw [if_neg clean,mul_zero]
    apply sum_eq_zero
    intro j _
    exact if_neg (fun ⟨d,h⟩ => clean ((quotient_kernel hp odd d).mp h).1)

noncomputable def splitPrimes (D : ℕ) := (Icc 1 D).filter fun p => p.Prime ∧ p%4=1

/-- Local Euler decomposition with a common upper bound for every shell up to D. -/
theorem shell_as_powers {n D : ℕ} (pos : 0<n) (within : n≤D) :
    shellSupport n = ∑ p∈splitPrimes D, ∑ j∈Icc 1 (Nat.log 2 D), powerTerm n p j := by
  let f := fun p => coefficient p (n.factorization p) * ∏ q ∈ n.primeFactors.erase p, gate q (n.factorization q)
  let S := n.primeFactors.filter (fun p => p%4=1)
  have focus : shellSupport n = ∑ p∈S,f p := by
    rw [shellSupport]
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp no
    have ns : p%4≠1 := fun h => no (mem_filter.mpr ⟨hp,h⟩)
    simp [f,coefficient,ns]
  rw [focus]
  calc
    _ = ∑ p∈splitPrimes D,f p := by
      apply sum_subset
      · intro p hs
        obtain ⟨pm,sp⟩ := mem_filter.mp hs
        obtain ⟨hp,d,_⟩ := Nat.mem_primeFactors.mp pm
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,(Nat.le_of_dvd pos d).trans within⟩,hp,sp⟩
      · intro p hp no
        have sp := (mem_filter.mp hp).2.2
        have np : p∉n.primeFactors := fun pm => no (mem_filter.mpr ⟨pm,sp⟩)
        simp [f,outside_value np,coefficient,sp]
    _ = _ := by
      apply sum_congr rfl
      intro p hs
      obtain ⟨_,hp,sp⟩ := mem_filter.mp hs
      apply (prime_levels pos hp sp _).symm
      apply Nat.le_log_of_pow_le (by decide)
      exact (Nat.pow_le_pow_left hp.two_le _).trans
        ((Nat.le_of_dvd pos (hp.pow_dvd_iff_le_factorization pos.ne' |>.mpr le_rfl)).trans within)

private theorem sqrt_step {k n : ℕ} (kp : 0<k) (pos : 0<n) :
    (n/k).sqrt = ((n-1)/k).sqrt + (if ∃ t : ℕ, n=k*t^2 then 1 else 0) := by
  obtain ⟨lo,hi,jump⟩ := sqrt_jump kp pos
  by_cases hit : ∃ t : ℕ, n=k*t^2
  · rw [if_pos hit]
    obtain ⟨t,et⟩ := hit
    have eq : (n/k).sqrt=t := by rw [et,Nat.mul_div_cancel_left _ kp,Nat.sqrt_eq']
    have lt : ((n-1)/k).sqrt < t := Nat.sqrt_lt.mpr (by
      rw [←pow_two]
      apply (Nat.div_lt_iff_lt_mul kp).mpr
      rw [mul_comm,←et]
      omega)
    omega
  · rw [if_neg hit]
    by_contra! ne
    exact hit ⟨_,jump (by omega)⟩

private def axisPrefix (d : ℕ) := d.sqrt+(d/2).sqrt

private theorem axis_step {n : ℕ} (pos : 0<n) :
    axisPrefix n = axisPrefix (n-1) + if oddKernel n=∅ then 1 else 0 := by
  have u := sqrt_step (k:=1) (by decide) pos
  simp only [Nat.div_one,one_mul] at u
  have v := sqrt_step (k:=2) (by decide) pos
  have exclusive : ¬((∃ t : ℕ, n=t^2) ∧ (∃ t : ℕ, n=2*t^2)) := by
    rintro ⟨⟨s,es⟩,⟨t,et⟩⟩
    exact square_ne_twice_square (by rintro rfl; simp_all) (es.symm.trans et)
  have eq : oddKernel n=∅ ↔ (∃ t : ℕ, n=t^2) ∨ (∃ t : ℕ, n=2*t^2) := by
    rw [empty_kernel_iff pos,exists_or]
  simp only [axisPrefix]
  rw [u,v]
  by_cases sq : ∃ t : ℕ, n=t^2
  · have no : ¬∃ t : ℕ, n=2*t^2 := fun h => exclusive ⟨sq,h⟩
    rw [if_pos sq,if_neg no,if_pos (eq.mpr (Or.inl sq))]
    omega
  · rw [if_neg sq]
    by_cases twice : ∃ t : ℕ, n=2*t^2
    · rw [if_pos twice,if_pos (eq.mpr (Or.inr twice))]
      omega
    · rw [if_neg twice,if_neg (fun h => (eq.mp h).elim sq twice)]
      omega

private theorem prefix_per_power (p j D : ℕ) :
    (∑ n∈Icc 1 D, powerTerm n p j) = axisPrefix (D/p^j) := by
  induction D with
  | zero => simp [axisPrefix]
  | succ d ih =>
    rw [sum_Icc_succ_top (by omega : 1≤d+1),ih]
    by_cases h : p^j∣d+1
    · rw [Nat.succ_div_of_dvd h]
      have ax := axis_step (Nat.succ_pos (d/p^j))
      simp only [Nat.succ_sub_one] at ax
      simp only [powerTerm,h,true_and,Nat.succ_div_of_dvd h]
      exact ax.symm
    · rw [Nat.succ_div_of_not_dvd h]
      simp [powerTerm,h]

/-- The complete strict wedge count modulo two is a sum over all powers of the
primes congruent to one modulo four. Each level counts ordinary squares and
twice-squares below the scaled cutoff. -/
theorem weighted_prefix (jacobi : JacobiTwoSquares) (D : ℕ) :
    (wedge D).card ≡ ∑ p∈splitPrimes D, ∑ j∈Icc 1 (Nat.log 2 D),
      ((D/p^j).sqrt+((D/p^j)/2).sqrt) [MOD 2] := by
  apply (support_prefix jacobi D).trans
  change _%2 = _%2
  apply congrArg (·%2)
  rw [sum_congr rfl (fun n hn => shell_as_powers (mem_Icc.mp hn).1 (mem_Icc.mp hn).2),sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  exact prefix_per_power p j D


/-- The integer j-th root of D/t² can be supplied as its two bounding powers.
This predicate retains only the property used by the counting formula. -/
def CutoffRoots (D j : ℕ) (R : ℕ → ℕ) : Prop :=
  ∀ t∈Icc 1 D.sqrt, ∀ b : ℕ, b≤R t ↔ b^j*t^2≤D

/-- One exponent can be read from counts of split primes at integer roots of
the square-scaled cutoffs. Both sides are full integer counts. -/
theorem prime_queries {D E j : ℕ} (cap : D≤E) (pos : 0<j) (R : ℕ → ℕ) (roots : CutoffRoots D j R) :
    (∑ p∈splitPrimes E, (D/p^j).sqrt) = ∑ t∈Icc 1 D.sqrt,(splitPrimes (R t)).card := by
  let T := Icc 1 D.sqrt
  have rows (p : ℕ) (hp : p∈splitPrimes E) :
      (D/p^j).sqrt = ∑ t∈T, if p^j*t^2≤D then 1 else 0 := by
    have pp := (mem_Icc.mp (mem_filter.mp hp).1).1
    have eq : T.filter (fun t => p^j*t^2≤D) = Icc 1 (D/p^j).sqrt := by
      ext t
      simp only [T,mem_filter,mem_Icc]
      have cond : t≤(D/p^j).sqrt ↔ p^j*t^2≤D := by
        rw [Nat.le_sqrt,←pow_two,Nat.le_div_iff_mul_le (pow_pos pp j),mul_comm]
      rw [cond]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,Nat.sqrt_le_sqrt (Nat.div_le_self D _) |>.trans'
        (cond.mpr h.2)⟩,h.2⟩⟩
    rw [sum_boole,eq,Nat.card_Icc]
    simp
  rw [sum_congr rfl rows,sum_comm]
  apply sum_congr rfl
  intro t ht
  rw [sum_boole]
  simp only [Nat.cast_id]
  apply congrArg Finset.card
  ext p
  simp only [splitPrimes,mem_filter,mem_Icc]
  have cond := roots t ht p
  have tp := (mem_Icc.mp ht).1
  have bound (pp : p.Prime) (small : p≤R t) : p≤D := by
    calc
      p ≤ p^j := Nat.le_self_pow pos.ne' _
      _ ≤ p^j*t^2 := Nat.le_mul_of_pos_right _ (pow_pos tp _)
      _ ≤ D := cond.mp small
  exact ⟨fun h => ⟨⟨h.1.1.1,cond.mpr h.2⟩,h.1.2⟩,
    fun h => ⟨⟨⟨h.1.1,(bound h.2.1 h.1.2).trans cap⟩,h.2⟩,cond.mp h.1.2⟩⟩

/-- A direct construction for the main prime level needs only integer division. -/
theorem first_cutoffs (D : ℕ) : CutoffRoots D 1 (fun t => D/t^2) := by
  intro t ht b
  rw [pow_one,Nat.le_div_iff_mul_le (pow_pos (mem_Icc.mp ht).1 2)]

/-- For any exponent, a threshold T with D < (T+1)^(j+2) gives at most
2T+1 distinct prime-count queries. The first T square coordinates may need
one query each. Subsequent roots take values from zero through T. -/
theorem distinct_queries {D j T : ℕ} (R : ℕ → ℕ) (roots : CutoffRoots D j R)
    (cap : D<(T+1)^(j+2)) : ((Icc 1 D.sqrt).image R).card ≤ 2*T+1 := by
  have cover : (Icc 1 D.sqrt).image R ⊆ (Icc 1 T).image R ∪ Icc 0 T := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    by_cases h : t≤T
    · exact mem_union_left _ (mem_image.mpr ⟨t,mem_Icc.mpr ⟨(mem_Icc.mp ht).1,h⟩,rfl⟩)
    · apply mem_union_right
      apply mem_Icc.mpr
      refine ⟨Nat.zero_le _,?_⟩
      by_contra! large
      have upper := (roots t ht (R t)).mp le_rfl
      have lo : (T+1)^j*(T+1)^2 ≤ (R t)^j*t^2 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left large j) (Nat.pow_le_pow_left (by omega) 2)
      rw [←pow_add] at lo
      omega
  have le := (card_le_card cover).trans (card_union_le ..)
  have img : ((Icc 1 T).image R).card ≤ (Icc 1 T).card := card_image_le
  rw [Nat.card_Icc] at img
  rw [Nat.card_Icc] at le
  omega


/-- For each positive exponent the cutoff roots exist by monotonicity of powers.
The counting theorem can use any integer-root procedure satisfying the bounds. -/
theorem roots_exist (D : ℕ) {j : ℕ} (pos : 0<j) : ∃ R, CutoffRoots D j R := by
  let R := fun t : ℕ => Nat.findGreatest (fun b => b^j ≤ D/t^2) (D/t^2)
  refine ⟨R,?_⟩
  intro t ht b
  rw [← Nat.le_div_iff_mul_le (pow_pos (mem_Icc.mp ht).1 2)]
  have start : (0:ℕ)^j ≤ D/t^2 := by rw [zero_pow pos.ne']; exact Nat.zero_le _
  have feasible : (R t)^j ≤ D/t^2 :=
    Nat.findGreatest_spec (P:=fun b => b^j≤D/t^2) (Nat.zero_le _) start
  exact ⟨fun h => (Nat.pow_le_pow_left h _).trans feasible,
    fun h => Nat.le_findGreatest ((Nat.le_self_pow pos.ne' _).trans h) h⟩

/-- The complete measurement using only split-prime counting values. The
first family uses D and the second D/2. The integer-root cutoffs can be
supplied with a bounding-power certificate at each square coordinate. -/
theorem prime_count_prefix (jacobi : JacobiTwoSquares) (D : ℕ) (R S : ℕ → ℕ → ℕ)
    (r : ∀ j∈Icc 1 (Nat.log 2 D), CutoffRoots D j (R j))
    (s : ∀ j∈Icc 1 (Nat.log 2 D), CutoffRoots (D/2) j (S j)) :
    (wedge D).card ≡ ∑ j∈Icc 1 (Nat.log 2 D),
      ((∑ t∈Icc 1 D.sqrt, (splitPrimes (R j t)).card) +
       ∑ t∈Icc 1 (D/2).sqrt, (splitPrimes (S j t)).card) [MOD 2] := by
  apply (weighted_prefix jacobi D).trans
  change _%2 = _%2
  apply congrArg (·%2)
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have pos := (mem_Icc.mp hj).1
  rw [sum_add_distrib,prime_queries le_rfl pos _ (r j hj)]
  have eq (p : ℕ) : (D/p^j)/2=(D/2)/p^j := by rw [Nat.div_div_eq_div_mul,
    Nat.div_div_eq_div_mul,Nat.mul_comm]
  simp_rw [eq]
  rw [prime_queries (Nat.div_le_self D 2) pos _ (s j hj)]

/-- At 25 the arriving axis leaves one strict point. At 50 a diagonal
arrives with one strict point. At 65 two strict points arrive and the
prime-power support has no term. -/
theorem controls :
    (wedge 25).card=(wedge 24).card+1 ∧ (wedge 50).card=(wedge 49).card+1 ∧
    (wedge 65).card=(wedge 64).card+2 ∧ shellSupport 65=0 := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals try (simp only [wedge_rows]; decide +kernel)
  have fac : Nat.factorization 65 = Finsupp.single 5 1 + Finsupp.single 13 1 := by
    rw [show (65:ℕ)=5*13 by decide,Nat.factorization_mul (by decide) (by decide),
      (by decide : Nat.Prime 5).factorization,(by decide : Nat.Prime 13).factorization]
  apply multiple_kernel (p:=5) (q:=13) _ _ (by decide)
  all_goals norm_num [kernel_mem,fac,Finsupp.single_apply]

end PrimeFactors.WedgeParitySupport
