import PrimeFactors.WedgePairPowerPrefix

/-! # First strict undercounts in the one- and two-prime wedge formulas

The earliest possible omitted set of two split primes has product 5·13.
For three distinct split primes the threshold is 5·13·17. The two endpoints
actually contribute, and later nonnegative shell increments preserve the
strict discrepancies. The geometric bridge uses Jacobi's two-square identity.
-/

namespace PrimeFactors.WedgeFirstOmissions

open Finset DivisorPrefixModFour WedgeParitySupport WedgeSecondOrder WedgePairPowerPrefix
open private PrimeFactors.WedgeSecondOrder.layer PrimeFactors.WedgeSecondOrder.total
  PrimeFactors.WedgeSecondOrder.initial PrimeFactors.WedgeSecondOrder.single from
  PrimeFactors.WedgeSecondOrder
open private PrimeFactors.WedgePairPowerPrefix.raw_pairs PrimeFactors.WedgePairPowerPrefix.localPair
  PrimeFactors.WedgePairPowerPrefix.pair_gates from PrimeFactors.WedgePairPowerPrefix
open private PrimeFactors.WedgeParitySupport.kernel_mem PrimeFactors.WedgeParitySupport.local_expand
  PrimeFactors.WedgeParitySupport.gate_product_le from PrimeFactors.WedgeParitySupport

/-- Distinct prime divisors congruent to one modulo four. -/
noncomputable def splitFactors (n : ℕ) := n.primeFactors.filter fun p => p%4=1

private theorem split_mem {n p : ℕ} (h : p∈splitFactors n) :
    p.Prime ∧ p%4=1 ∧ p∣n := by
  obtain ⟨pm,res⟩ := mem_filter.mp h
  obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp pm
  exact ⟨pr,res,dvd⟩

private theorem small_split {p : ℕ} (prime : p.Prime) (split : p%4=1) :
    p=5 ∨ p=13 ∨ 17≤p := by
  have table : ∀ v : Fin 17, v.val.Prime → v.val%4=1 → v.val=5 ∨ v.val=13 := by decide +kernel
  by_cases high : 17≤p
  · exact Or.inr (Or.inr high)
  · rcases table ⟨p,by omega⟩ prime split with five | thirteen
    · exact Or.inl five
    · exact Or.inr (Or.inl thirteen)

private theorem pair_min {p q : ℕ} (pp : p.Prime) (pq : q.Prime) (sp : p%4=1) (sq : q%4=1)
    (ne : p≠q) : 65≤p*q := by
  have a := small_split pp sp
  have b := small_split pq sq
  have pl : 5≤p := by omega
  have ql : 5≤q := by omega
  rcases (by omega : 13≤p ∨ 13≤q) with h|h
  · exact Nat.mul_le_mul h ql
  · exact Nat.mul_le_mul pl h

private theorem triple_min {p q r : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (sp : p%4=1) (sq : q%4=1) (sr : r%4=1) (ab : p≠q) (ac : p≠r) (bc : q≠r) :
    1105≤p*q*r := by
  have a := small_split pp sp
  have b := small_split pq sq
  have c := small_split pr sr
  rcases (by omega : 17≤p ∨ 17≤q ∨ 17≤r) with h|h|h
  · simpa only [Nat.mul_assoc] using Nat.mul_le_mul h (pair_min pq pr sq sr bc)
  · simpa only [Nat.mul_left_comm q p,Nat.mul_assoc] using Nat.mul_le_mul h (pair_min pp pr sp sr ac)
  · exact Nat.mul_le_mul (pair_min pp pq sp sq ab) h

private theorem product_bound {n : ℕ} (pos : 0<n) {T : Finset ℕ} (sub : T⊆splitFactors n) :
    ∏ p∈T,p ≤ n := Nat.le_of_dvd pos (Finset.prod_primes_dvd n
      (fun _ hp => Nat.prime_iff.mp (split_mem (sub hp)).1) (fun _ hp => (split_mem (sub hp)).2.2))

/-- Any two or three distinct split prime divisors force the corresponding
lower bound on the positive boundary. -/
theorem support_thresholds {n : ℕ} (pos : 0<n) :
    (2≤(splitFactors n).card → 65≤n) ∧ (3≤(splitFactors n).card → 1105≤n) := by
  constructor
  · intro many
    obtain ⟨T,sub,card⟩ := exists_subset_card_eq many
    obtain ⟨p,q,ne,rfl⟩ := card_eq_two.mp card
    obtain ⟨hp,sp,_⟩ := split_mem (sub (mem_insert_self ..))
    obtain ⟨hq,sq,_⟩ := split_mem (sub (mem_insert_of_mem (mem_singleton_self _)))
    have upper := product_bound pos sub
    rw [prod_pair ne] at upper
    exact (pair_min hp hq sp sq ne).trans upper
  · intro many
    obtain ⟨T,sub,card⟩ := exists_subset_card_eq many
    obtain ⟨p,q,r,ab,ac,bc,rfl⟩ := card_eq_three.mp card
    obtain ⟨hp,sp,_⟩ := split_mem (sub (mem_insert_self ..))
    obtain ⟨hq,sq,_⟩ := split_mem (sub (mem_insert_of_mem (mem_insert_self ..)))
    obtain ⟨hr,sr,_⟩ := split_mem (sub (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
    have upper := product_bound pos sub
    simp only [prod_insert (by simp [ab,ac] : p∉({q,r}:Finset ℕ)),prod_pair bc,←Nat.mul_assoc] at upper
    exact (triple_min hp hq hr sp sq sr ab ac bc).trans upper

/-- Contribution of sets of k distinct split primes to one boundary. -/
noncomputable def shellLayer (n k : ℕ) :=
  PrimeFactors.WedgeSecondOrder.layer n.primeFactors (fun p => gate p (n.factorization p))
    (fun p => coefficient p (n.factorization p)) k

/-- Every set contributing to a layer consists entirely of split prime divisors. -/
theorem layer_vanishes {n k : ℕ} (few : (splitFactors n).card<k) : shellLayer n k=0 := by
  unfold shellLayer PrimeFactors.WedgeSecondOrder.layer
  apply sum_eq_zero
  intro T hT
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hT
  have notSub : ¬T⊆splitFactors n := by
    intro bad
    have := card_le_card bad
    omega
  obtain ⟨p,pm,out⟩ := not_subset.mp notSub
  have no : p%4≠1 := fun s => out (mem_filter.mpr ⟨sub pm,s⟩)
  rw [prod_eq_zero pm (show coefficient p (n.factorization p)=0 by simp [coefficient,no]),zero_mul]

private theorem exact_small_shell (jacobi : JacobiTwoSquares) {n : ℕ} (pos : 0<n)
    (few : (splitFactors n).card<3) :
    (wedge n).card=(wedge (n-1)).card+shellSupport n+2*pairSupport n := by
  let S := n.primeFactors
  let a := fun p => gate p (n.factorization p)
  let b := fun p => coefficient p (n.factorization p)
  let f := fun k => 2^k*shellLayer n k
  have exp : (∏ p∈S,localCount p (n.factorization p)) = ∑ k∈range (S.card+1),f k := by
    calc
      _ = ∏ p∈S,(a p+2*b p) := prod_congr rfl fun p _ => PrimeFactors.WedgeParitySupport.local_expand ..
      _ = _ := PrimeFactors.WedgeSecondOrder.total S a b
  have three : (∑ k∈range (S.card+1),f k) = ∑ k∈range 3,f k := by
    rcases le_total (S.card+1) 3 with le|le
    · apply sum_subset (range_mono le)
      intro k _ old
      have high : S.card<k := by simpa [mem_range] using old
      change 2^k*shellLayer n k=0
      rw [shellLayer,PrimeFactors.WedgeSecondOrder.layer,powersetCard_eq_empty.mpr (show n.primeFactors.card<k from high),sum_empty,mul_zero]
    · symm
      apply sum_subset (range_mono le)
      intro k _ outside
      have large : 3≤k := by simpa using outside
      change 2^k*shellLayer n k=0
      rw [layer_vanishes (few.trans_le large),mul_zero]
  have base : shellLayer n 0=∏ p∈S,a p := PrimeFactors.WedgeSecondOrder.initial S a b
  have one : shellLayer n 1=shellSupport n := PrimeFactors.WedgeSecondOrder.single S a b
  have pair : shellLayer n 2=pairSupport n := rfl
  have cap := PrimeFactors.WedgeParitySupport.gate_product_le S a (by intro p _; simp [a,gate]; split <;> omega)
  have half := shell_half jacobi pos
  rw [character_product pos,exp,three] at half
  simp only [sum_range_succ,sum_range_zero,zero_add,f,pow_zero,pow_one,one_mul,base,one,pair] at half
  omega

private theorem steps (d : ℕ) :
    firstPrefix (d+1)=firstPrefix d+shellSupport (d+1) ∧
    pairPrefix (d+1)=pairPrefix d+pairSupport (d+1) := by
  simp only [←first_exact,←pair_exact,sum_Icc_succ_top (by omega : 1≤d+1),and_self]

/-- Below the first set of three distinct split primes, the two-layer formula
recovers the full integer wedge count. -/
theorem before_triple (jacobi : JacobiTwoSquares) {D : ℕ} (small : D<1105) :
    (wedge D).card = firstPrefix D + 2*pairPrefix D := by
  induction D with
  | zero => simp [firstPrefix,pairPrefix]; decide +kernel
  | succ d ih =>
    have step := exact_small_shell jacobi (n:=d+1) (by omega) (by
      have b : 3≤(splitFactors (d+1)).card → 1105≤d+1 := (support_thresholds (n:=d+1) (by omega)).2
      exact lt_of_not_ge fun h => (Nat.not_le_of_gt small) (b h))
    have last := ih (by omega)
    obtain ⟨f,p⟩ := steps d
    change (wedge (d+1)).card=_ at step ⊢
    simp only [Nat.add_sub_cancel] at step
    omega

theorem before_pair (jacobi : JacobiTwoSquares) {D : ℕ} (small : D<65) :
    (wedge D).card=firstPrefix D := by
  have all := before_triple jacobi (by omega : D<1105)
  have none : pairPrefix D=0 := by
    rw [←pair_exact]
    apply sum_eq_zero
    intro n hn
    obtain ⟨pos,le⟩ := mem_Icc.mp hn
    have bound := (support_thresholds pos).1
    exact layer_vanishes (by omega : (splitFactors n).card<2)
  omega

/-- Each entry gives the certified upper height in one row, in descending row
order. Squaring it and its successor checks the floor square root. -/
private def checkRows (D : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [],k,s => decide (k=0 ∧ s=0)
  | _::_,0,_ => false
  | y::ys,k+1,s =>
    decide (y*y≤D-(k+1)*(k+1) ∧ D-(k+1)*(k+1)<(y+1)*(y+1) ∧ y-(k+1)≤s)
      && checkRows D ys k (s-(y-(k+1)))

private theorem checked_rows {D k s : ℕ} {ys : List ℕ} (ok : checkRows D ys k s = true) :
    (∑ a ∈ Icc 1 k, ((D-a*a).sqrt-a))=s := by
  induction ys generalizing k s with
  | nil =>
    obtain ⟨rfl,rfl⟩ : k=0 ∧ s=0 := by simpa [checkRows] using ok
    simp
  | cons y ys ih =>
    cases k with
    | zero => simp [checkRows] at ok
    | succ k =>
      simp only [checkRows,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨lo,hi,cap⟩,tail⟩ := ok
      rw [sum_Icc_succ_top (by omega : 1≤k+1),←Nat.eq_sqrt.mpr ⟨lo,hi⟩,ih tail]
      omega

private theorem checked_card (D k s : ℕ) (ys : List ℕ)
    (root : k*k≤D/2 ∧ D/2<(k+1)*(k+1)) (ok : checkRows D ys k s = true) :
    (wedge D).card=s := by
  rw [wedge_rows,←Nat.eq_sqrt.mpr root]
  exact checked_rows ok

private theorem endpoint_rows : (wedge 1105).card=(wedge 1104).card+4 := by
  have c1104 := checked_card 1104 23 404
    [23,24,25,26,27,27,28,29,29,30,30,30,31,31,31,32,32,32,32,32,33,33,33] (by decide) (by decide +kernel)
  have c1105 := checked_card 1105 23 408
    [24,24,25,26,27,27,28,29,29,30,30,31,31,31,32,32,32,32,32,33,33,33,33] (by decide) (by decide +kernel)
  rw [c1105,c1104]

/-- At the first omitted triple, the entire four-point shell is absent from
both lower layers. The endpoint computation uses integer square roots. -/
theorem endpoints :
    ((wedge 65).card=(wedge 64).card+2 ∧ shellSupport 65=0) ∧
    ((wedge 1105).card=(wedge 1104).card+4 ∧ shellSupport 1105=0 ∧ pairSupport 1105=0) := by
  refine ⟨⟨WedgeParitySupport.controls.2.2.1,WedgeParitySupport.controls.2.2.2⟩,?_,?_⟩
  · exact endpoint_rows
  · have fac : Nat.factorization 1105 =
        Finsupp.single 5 1 + Finsupp.single 13 1 + Finsupp.single 17 1 := by
      rw [show (1105:ℕ)=5*13*17 by decide,Nat.factorization_mul (by decide) (by decide),
        Nat.factorization_mul (by decide) (by decide),(by decide : Nat.Prime 5).factorization,
        (by decide : Nat.Prime 13).factorization,(by decide : Nat.Prime 17).factorization]
    have u : 5∈oddKernel 1105 := by norm_num [PrimeFactors.WedgeParitySupport.kernel_mem,fac,Finsupp.single_apply]
    have v : 13∈oddKernel 1105 := by norm_num [PrimeFactors.WedgeParitySupport.kernel_mem,fac,Finsupp.single_apply]
    have w : 17∈oddKernel 1105 := by norm_num [PrimeFactors.WedgeParitySupport.kernel_mem,fac,Finsupp.single_apply]
    refine ⟨multiple_kernel u v (by decide),?_⟩
    rw [PrimeFactors.WedgePairPowerPrefix.raw_pairs]
    apply sum_eq_zero
    rintro ⟨p,q⟩ _
    have no : ¬oddKernel 1105⊆{p,q} := by
      intro sub
      have a := sub u
      have b := sub v
      have c := sub w
      simp only [mem_insert,mem_singleton] at a b c
      omega
    rw [PrimeFactors.WedgePairPowerPrefix.localPair,PrimeFactors.WedgePairPowerPrefix.pair_gates,if_neg no,mul_zero]

private theorem gaps_monotone (jacobi : JacobiTwoSquares) :
    Monotone (fun D : ℕ => (wedge D).card-firstPrefix D) ∧
    Monotone (fun D : ℕ => (wedge D).card-(firstPrefix D+2*pairPrefix D)) := by
  constructor <;> apply monotone_nat_of_le_succ <;> intro d <;>
    obtain ⟨t,step⟩ := boundary jacobi (Nat.zero_lt_succ d) <;>
    obtain ⟨f,p⟩ := steps d <;>
    change (wedge (d+1)).card=(wedge d).card+shellSupport (d+1)+2*pairSupport (d+1)+4*t at step <;> omega

/-- The precise first cutoffs persist as strict integer undercounts thereafter. -/
theorem exact_until (jacobi : JacobiTwoSquares) (D : ℕ) :
    ((wedge D).card=firstPrefix D ↔ D<65) ∧
    ((wedge D).card=firstPrefix D+2*pairPrefix D ↔ D<1105) := by
  obtain ⟨⟨a,b⟩,c,e,f⟩ := endpoints
  have low := before_pair jacobi (by decide : 64<65)
  have high := before_triple jacobi (by decide : 1104<1105)
  obtain ⟨m₁,m₂⟩ := gaps_monotone jacobi
  have one : (wedge 65).card-firstPrefix 65=2 := by
    have step := (steps 64).1
    rw [show (64:ℕ)+1=65 by decide,b,Nat.add_zero] at step
    rw [a,step,low,Nat.add_sub_cancel_left]
  have two : (wedge 1105).card-(firstPrefix 1105+2*pairPrefix 1105)=4 := by
    obtain ⟨i,j⟩ := steps 1104
    rw [show (1104:ℕ)+1=1105 by decide,e,Nat.add_zero] at i
    rw [show (1104:ℕ)+1=1105 by decide,f,Nat.add_zero] at j
    rw [c,i,j,high,Nat.add_sub_cancel_left]
  refine ⟨⟨fun eq => ?_,before_pair jacobi⟩,⟨fun eq => ?_,before_triple jacobi⟩⟩
  · apply Nat.lt_of_not_ge
    intro ge
    have h : (wedge 65).card-firstPrefix 65≤(wedge D).card-firstPrefix D := m₁ ge
    rw [one,eq,Nat.sub_self] at h
    omega
  · apply Nat.lt_of_not_ge
    intro ge
    have h : (wedge 1105).card-(firstPrefix 1105+2*pairPrefix 1105)≤
        (wedge D).card-(firstPrefix D+2*pairPrefix D) := m₂ ge
    rw [two,eq,Nat.sub_self] at h
    omega

/-- After each first omission the corresponding truncated count strictly
underestimates the number of wedge points. -/
theorem strict_after (jacobi : JacobiTwoSquares) (D : ℕ) :
    (65≤D → firstPrefix D < (wedge D).card) ∧
    (1105≤D → firstPrefix D+2*pairPrefix D < (wedge D).card) := by
  obtain ⟨t,surplus⟩ := prefix_layers jacobi D
  rw [first_exact,pair_exact] at surplus
  obtain ⟨first,second⟩ := exact_until jacobi D
  constructor
  · intro ge
    have := mt first.mp (Nat.not_lt_of_ge ge)
    omega
  · intro ge
    have := mt second.mp (Nat.not_lt_of_ge ge)
    omega

end PrimeFactors.WedgeFirstOmissions
