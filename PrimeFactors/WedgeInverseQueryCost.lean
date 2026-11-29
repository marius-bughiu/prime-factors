import PrimeFactors.WedgePrimePowerReadout

/-! # Distinct wedge queries and their multiplicities

There are at most 3T quotient cutoffs when D < (T+1)³. Grouping coincident
cutoffs costs an additional arithmetic count: the parity of the number of odd
squarefree roots in two explicit intervals. A direct count is supplied below.
-/

namespace PrimeFactors.WedgeInverseQueryCost

open Finset DivisorPrefixModFour WedgePrimePowerReadout

/-- Test the candidate square divisors 2² through (k+1)². Structural
recursion keeps numerical controls reducible in the kernel. -/
private def noSquare (n : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => noSquare n k && (n % (k+2)^2 != 0)

private theorem noSquare_iff (n k : ℕ) : noSquare n k = true ↔
    ∀ d, 2≤d → d≤k+1 → ¬d^2∣n := by
  induction k with
  | zero => simp only [noSquare,true_iff]; omega
  | succ k ih =>
    simp only [noSquare,Bool.and_eq_true,bne_iff_ne,ih,←Nat.dvd_iff_mod_eq_zero.not]
    constructor
    · rintro ⟨prev,last⟩ d lo hi
      rcases eq_or_lt_of_le hi with rfl | small
      · exact last
      · exact prev d lo (by omega)
    · intro all
      exact ⟨fun d lo hi => all d lo (by omega),all (k+2) (by omega) le_rfl⟩

private theorem tested {n : ℕ} (pos : 0<n) : noSquare n (n.sqrt-1)=true ↔ Squarefree n := by
  rw [noSquare_iff]
  have root := Nat.sqrt_pos.mpr pos
  constructor
  · intro all
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp dv
    have le := Nat.le_sqrt.mpr (Nat.le_of_dvd pos dv)
    exact all p hp.two_le (by omega) (by simpa [pow_two] using dv)
  · intro sf d lo _ dv
    have u := Nat.isUnit_iff.mp (sf d (by simpa [pow_two] using dv))
    omega

/-- Executable reference count of positive odd squarefree integers through b. -/
def oddSquarefreeBelow : ℕ → ℕ
  | 0 => 0
  | b+1 => oddSquarefreeBelow b + if (b+1)%2=1 ∧ noSquare (b+1) ((b+1).sqrt-1)=true then 1 else 0

private theorem below_sum (b : ℕ) : oddSquarefreeBelow b =
    ∑ t∈Ioc 0 b, if t%2=1 ∧ Squarefree t then 1 else 0 := by
  induction b with
  | zero => simp [oddSquarefreeBelow]
  | succ b ih => simp only [sum_Ioc_succ_top (Nat.zero_le b),oddSquarefreeBelow,ih,tested (Nat.succ_pos b)]

private noncomputable def roots (L U a : ℕ) :=
  (Ioc (L/a).sqrt (U/a).sqrt).filter (fun t => t%2=1 ∧ Squarefree t)

private theorem root_count {L U : ℕ} (h : L≤U) (a : ℕ) :
    (roots L U a).card=oddSquarefreeBelow (U/a).sqrt-oddSquarefreeBelow (L/a).sqrt := by
  have order : (L/a).sqrt≤(U/a).sqrt := Nat.sqrt_le_sqrt (Nat.div_le_div_right h)
  rw [below_sum,below_sum]
  have split := sum_Ioc_consecutive (fun t => if t%2=1 ∧ Squarefree t then 1 else (0:ℕ))
    (Nat.zero_le _) order
  rw [←split]
  rw [Nat.add_sub_cancel_left,roots,card_filter]

/-- The number of supported multipliers n with floor(D/n)=q, for q>0.
Count odd squarefree roots in each of the square and twice-square families. -/
def weight (D q : ℕ) : ℕ :=
  let L := D/(q+1)
  let U := D/q
  (oddSquarefreeBelow U.sqrt - oddSquarefreeBelow L.sqrt) +
    (oddSquarefreeBelow (U/2).sqrt - oddSquarefreeBelow (L/2).sqrt)

private noncomputable def mask (D : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 D).filter (fun n => ∃ t : ℕ, Odd t ∧ Squarefree t ∧ (n=t^2 ∨ n=2*t^2))

private theorem mem_roots {t L U a : ℕ} (ap : 0<a) : t∈roots L U a ↔
    Odd t ∧ Squarefree t ∧ L<a*t^2 ∧ a*t^2≤U := by
  have threshold (v : ℕ) : t≤(v/a).sqrt ↔ a*t^2≤v := by
    rw [Nat.le_sqrt,←pow_two,Nat.le_div_iff_mul_le ap,mul_comm]
  simp only [roots,mem_filter,mem_Ioc,Nat.odd_iff]
  have l : (L/a).sqrt<t ↔ L<a*t^2 := by simpa only [not_le] using not_congr (threshold L)
  rw [l,threshold U]
  exact ⟨fun ⟨⟨lo,hi⟩,odd,sf⟩ => ⟨odd,sf,lo,hi⟩, fun ⟨odd,sf,lo,hi⟩ => ⟨⟨lo,hi⟩,odd,sf⟩⟩

private theorem window {D n q : ℕ} (np : 0<n) (qp : 0<q) :
    D/n=q ↔ D/(q+1)<n ∧ n≤D/q := by
  rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _),Nat.le_div_iff_mul_le qp]
  have lo := Nat.le_div_iff_mul_le (x:=q) (y:=D) np
  have hi : D/n<q+1 ↔ D<(q+1)*n := Nat.div_lt_iff_lt_mul np
  rw [mul_comm n q,mul_comm n (q+1)]
  omega

private theorem fibers {D q : ℕ} (qp : 0<q) :
    ((mask D).filter (fun n => D/n=q)).card = weight D q := by
  classical
  let L := D/(q+1)
  let U := D/q
  let A := (roots L U 1).image (fun t => t^2)
  let B := (roots L U 2).image (fun t => 2*t^2)
  have eq : (mask D).filter (fun n => D/n=q) = A∪B := by
    ext n
    simp only [mask,mem_filter,mem_Icc,mem_union,A,B,mem_image]
    constructor
    · rintro ⟨⟨⟨np,_⟩,t,odd,sf,h | h⟩,val⟩
      · subst n
        obtain ⟨lo,hi⟩ := (window np qp).mp val
        exact Or.inl ⟨t,(mem_roots (by decide : 0<1)).mpr ⟨odd,sf,by simpa using lo,by simpa using hi⟩,rfl⟩
      · subst n
        obtain ⟨lo,hi⟩ := (window np qp).mp val
        exact Or.inr ⟨t,(mem_roots (by decide : 0<2)).mpr ⟨odd,sf,lo,hi⟩,rfl⟩
    · rintro (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
      · obtain ⟨odd,sf,l,u⟩ := (mem_roots (by decide : 0<1)).mp ht
        simp only [one_mul] at l u
        have pos := pow_pos (Nat.pos_of_ne_zero sf.ne_zero) 2
        exact ⟨⟨⟨pos,u.trans (Nat.div_le_self ..)⟩,t,odd,sf,Or.inl rfl⟩,(window pos qp).mpr ⟨l,u⟩⟩
      · obtain ⟨odd,sf,l,u⟩ := (mem_roots (by decide : 0<2)).mp ht
        have pos := Nat.mul_pos (by decide : 0<2) (pow_pos (Nat.pos_of_ne_zero sf.ne_zero) 2)
        exact ⟨⟨⟨pos,u.trans (Nat.div_le_self ..)⟩,t,odd,sf,Or.inr rfl⟩,(window pos qp).mpr ⟨l,u⟩⟩
  have disj : Disjoint A B := by
    apply disjoint_left.mpr
    intro n ha hb
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    obtain ⟨z,_,h⟩ := mem_image.mp hb
    have odd := Nat.odd_iff.mp (((mem_roots (by decide : 0<1)).mp ht).1.pow (n:=2))
    omega
  have square_inj : Function.Injective (fun t : ℕ => t^2) :=
    fun x y h => (pow_left_inj₀ (Nat.zero_le x) (Nat.zero_le y) (by decide : 2≠0)).mp h
  have twice_inj : Function.Injective (fun t : ℕ => 2*t^2) :=
    fun _ _ h => square_inj (Nat.eq_of_mul_eq_mul_left (by decide : 0<2) h)
  have lu : L≤U := Nat.div_le_div_left (by omega) qp
  rw [eq,card_union_of_disjoint disj,show A.card=_ from card_image_of_injective _ square_inj,
    show B.card=_ from card_image_of_injective _ twice_inj,root_count lu,root_count lu]
  simp [weight,L,U]

/-- Count small roots explicitly; all remaining positive quotient values lie
in [1,T]. The zero quotient is discarded. -/
noncomputable def queries (D T : ℕ) : Finset ℕ :=
  ((((Icc 1 T).image (fun t => D/t^2)) ∪ ((Icc 1 T).image (fun t => D/(2*t^2)))) ∪ Icc 1 T).erase 0

theorem query_count (D T : ℕ) : (queries D T).card≤3*T := by
  let S := Icc 1 T
  let A := S.image (fun t => D/t^2)
  let B := S.image (fun t => D/(2*t^2))
  have h : (queries D T).card≤(A∪B∪S).card := card_erase_le
  have a : A.card≤S.card := card_image_le
  have b : B.card≤S.card := card_image_le
  have c := card_union_le A B
  have d := card_union_le (A∪B) S
  have size : S.card=T := by simp [S,Nat.card_Icc]
  omega

private theorem covers {D T n : ℕ} (cap : D<(T+1)^3) (hn : n∈mask D) : D/n∈queries D T := by
  classical
  obtain ⟨hd,t,_,sf,shape⟩ := mem_filter.mp hn
  obtain ⟨np,nd⟩ := mem_Icc.mp hd
  have qp := Nat.div_pos nd np
  apply mem_erase.mpr
  refine ⟨qp.ne',?_⟩
  by_cases small : t≤T
  · have tmem : t∈Icc 1 T := mem_Icc.mpr ⟨Nat.pos_of_ne_zero sf.ne_zero,small⟩
    apply mem_union_left
    rcases shape with rfl | rfl
    · exact mem_union_left _ (mem_image_of_mem (fun s => D/s^2) tmem)
    · exact mem_union_right _ (mem_image_of_mem (fun s => D/(2*s^2)) tmem)
  · apply mem_union_right
    apply mem_Icc.mpr
    refine ⟨qp,?_⟩
    by_contra! big
    have nt : t^2≤n := by rcases shape with rfl | rfl <;> omega
    have le : (T+1)*(T+1)^2 ≤ (D/n)*n := Nat.mul_le_mul (Nat.succ_le_of_lt big)
      ((Nat.pow_le_pow_left (by omega : T+1≤t) 2).trans nt)
    have top := Nat.div_mul_le_self D n
    rw [show (T+1)*(T+1)^2=(T+1)^3 by ring] at le
    exact (not_le_of_gt cap) (le.trans top)

/-- Exact grouped inverse. A cut-off contributes a wedge parity precisely
when the sum of its two odd-squarefree interval counts is odd. -/
theorem grouped (D T : ℕ) (cap : D<(T+1)^3) : wedgeRead D =
    ∑ q∈queries D T, (weight D q:ZMod 2) * ((wedge q).card:ZMod 2) := by
  have groups := sum_fiberwise_of_maps_to' (s:=mask D) (t:=queries D T) (g:=fun n => D/n)
    (fun _ hn => covers cap hn) (fun q => ((wedge q).card:ZMod 2))
  change (∑ n∈mask D, ((wedge (D/n)).card:ZMod 2))=_
  rw [←groups]
  apply sum_congr rfl
  intro q hq
  rw [sum_const,nsmul_eq_mul,fibers (Nat.pos_of_ne_zero (mem_erase.mp hq).1)]

/-- Only the odd-multiplicity cutoffs need a geometric reading. -/
noncomputable def active (D T : ℕ) := (queries D T).filter (fun q => weight D q%2=1)

theorem active_readout (D T : ℕ) (cap : D<(T+1)^3) : wedgeRead D =
    ∑ q∈active D T, ((wedge q).card:ZMod 2) := by
  rw [grouped D T cap,active,sum_filter]
  apply sum_congr rfl
  intro q _
  by_cases odd : weight D q%2=1
  · have bit : (weight D q:ZMod 2)=1 := (ZMod.natCast_eq_natCast_iff _ 1 2).mpr odd
    rw [bit,one_mul,if_pos odd]
  · have bit : (weight D q:ZMod 2)=0 := (ZMod.natCast_eq_natCast_iff _ 0 2).mpr
      (by unfold Nat.ModEq; omega)
    rw [bit,zero_mul,if_neg odd]

/-- At 323 the four occurrences of quotient 1 and two of quotient 6 cancel.
Exactly seven wedge parities remain. -/
theorem control_323 :
    active 323 7={2,3,12,17,35,161,323} ∧ weight 323 1=4 ∧ weight 323 6=2 := by
  decide +kernel

set_option exponentiation.threshold 4096 in
/-- One 2048-bit inverse upper budget, before zero-weight cancellations. -/
theorem full_size {D : ℕ} (size : D<2^2048) :
    (queries D (2^683)).card ≤ 3*2^683 ∧
    wedgeRead D = ∑ q∈queries D (2^683), (weight D q:ZMod 2)*((wedge q).card:ZMod 2) :=
  ⟨query_count ..,grouped _ _ (size.trans_le (by decide +kernel))⟩

end PrimeFactors.WedgeInverseQueryCost
