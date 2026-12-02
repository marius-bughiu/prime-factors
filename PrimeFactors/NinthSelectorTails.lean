import PrimeFactors.NinthSelectorMean

/-! # Exact public width-selection depth and its integer tail

A depth is the sum of its consecutive residue hits at powers of two. At any
fixed odd first coordinate and fixed exponent, all surviving second coordinates
lie in one class. Counting the integers gives a geometric bound. -/

namespace PrimeFactors.NinthSelectorTails

open Finset NinthSelectorMean ProductDependentNinthPrefix NinthPrefixRefinement LastGridPrimeFrequency

def flag (t N : ℕ) := if N%2^t=9 then 1 else 0
noncomputable def middle (N : ℕ) := ∑ i∈range 6, flag (8+i) N

private theorem coarser {N s t : ℕ} (start : 6≤s) (le : s≤t) (hit : N%2^t=9) : N%2^s=9 := by
  have large : 9<2^s := (by decide : 9<2^6).trans_le (Nat.pow_le_pow_right (by decide) start)
  rw [←Nat.mod_mod_of_dvd N (Nat.pow_dvd_pow 2 le),hit,Nat.mod_eq_of_lt large]

private theorem width_pow (j : ℕ) : width j=2^(6+j) := by rw [width,pow_add]; rfl

/-- For every input between nine and 2^2048 (exclusive), the selector depth counts exactly
the public product congruences at exponents 6 through 2047, inclusive. -/
theorem depth_sum_hits {N : ℕ} (large : 9<N) (small : N<2^2048) :
    level N=∑ i∈range 2042, flag (6+i) N := by
  obtain ⟨k,hk⟩:=depth_exists N large.ne'
  obtain ⟨stop,cap,hits⟩:=depth_spec.mp hk
  have lg := (Nat.log2_lt (by omega : N≠0)).mpr small
  have bound : k≤2042 := by omega
  have eq (j : ℕ) : N%2^(6+j)=9 ↔ j<k := by
    constructor
    · intro yes
      by_contra! no
      exact stop (width_pow k ▸ coarser (by omega : 6≤6+k) (by omega : 6+k≤6+j) yes)
    · intro yes
      simpa only [width_pow] using hits j yes
  have sub : (range 2042).filter (fun j => j<k) = range k := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  calc level N = k := by simp [level,hk]
       _ = ((range 2042).filter (fun j => j<k)).card := by rw [sub,card_range]
       _ = ∑ i∈range 2042, flag (6+i) N := by simp only [card_filter,flag,eq]

private noncomputable def block (s n N : ℕ) := ∑ i∈range n, flag (s+i) N

private theorem split (s a b N : ℕ) : block s (a+b) N=block s a N+block (s+a) b N := by
  simp only [block,sum_range_add,Nat.add_assoc]

private theorem pieces {N : ℕ} (large : 9<N) (small : N<2^2048) :
    level N=flag 6 N+flag 7 N+middle N+block 14 9 N+block 23 2025 N := by
  have eq := depth_sum_hits large small
  change level N=block 6 (2+(6+(9+2025))) N at eq
  rw [split,split,split] at eq
  have start : block 6 2 N=flag 6 N+flag 7 N := by simp [block,sum_range_succ]
  rw [start] at eq
  simpa only [Nat.add_assoc] using eq

private theorem near_bound (N : ℕ) : block 14 9 N≤9*flag 13 N := by
  have point (i : ℕ) : flag (14+i) N≤flag 13 N := by
    unfold flag
    split_ifs with high low low <;> first | omega | exact False.elim (low (coarser (by decide) (by omega) high))
  calc block 14 9 N ≤ ∑ _i∈range 9, flag 13 N := sum_le_sum (fun i _ => point i)
       _ = _ := by simp [sum_const,nsmul_eq_mul]

/-- At most one represented second coordinate per integer quotient bucket. -/
private theorem single (S : Finset ℕ) {A W p m : ℕ} (positive : 0<m) (cp : m.Coprime p)
    (bounds : ∀ q∈S,A<q ∧ q≤A+W) :
    (S.filter (fun q => p*q%m=9)).card≤W/m+2 := by
  let hits := S.filter (fun q => p*q%m=9)
  have size : hits.card≤(Icc (A/m) ((A+W)/m)).card := by
    apply card_le_card_of_injOn (fun q=>q/m)
    · intro q hq
      have inside:=bounds q (mem_filter.mp hq).1
      exact mem_Icc.mpr ⟨Nat.div_le_div_right inside.1.le,Nat.div_le_div_right inside.2⟩
    · intro q hq z hz eq
      have cong : p*q≡p*z [MOD m] := (mem_filter.mp hq).2.trans (mem_filter.mp hz).2.symm
      have same := Nat.ModEq.cancel_left_of_coprime cp cong
      change q%m=z%m at same
      exact (Nat.div_add_mod q m).symm.trans (by rw [show q/m=z/m from eq,same,Nat.div_add_mod])
  rw [Nat.card_Icc,Nat.add_div positive] at size
  change hits.card≤_
  apply size.trans
  have arithmetic (a b : ℕ) (extra : ℕ) (h : extra≤1) : a+b+extra+1-a ≤ b+2 := by omega
  apply arithmetic
  split_ifs <;> decide

/-- Integer division only decreases the sum of the dyadic upper bounds. -/
theorem geometric (W k n : ℕ) : (∑ i∈range n, W/2^(k+1+i)) ≤ W/2^k := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    have part := ih (k+1)
    have shift (i : ℕ) : k+1+(i+1)=k+1+1+i := by omega
    have shifted : (∑ i∈range n,W/2^(k+1+(i+1)))≤W/2^(k+1) :=
      (sum_congr rfl (fun i _=>congrArg (fun e:ℕ=>W/2^e) (shift i))).trans_le part
    have half : W/2^(k+1)=(W/2^k)/2 := by rw [pow_succ,Nat.div_div_eq_div_mul]
    simp only [Nat.add_zero]
    omega

/-- For any finite subset of an integer interval of length W and any odd
first coordinate, this bounds the aggregate hits at exponents 23 to 2047. -/
theorem row_tail (p : ℕ) (po : Odd p) (S : Finset ℕ) {A W : ℕ}
    (bounds : ∀ q∈S,A<q ∧ q≤A+W) :
    (∑ q∈S, ∑ i∈range 2025, flag (23+i) (p*q)) ≤ W/2^22+4096 := by
  rw [sum_comm]
  have point (i : ℕ) : (∑ q∈S, flag (23+i) (p*q))≤W/2^(23+i)+2 := by
    simp only [flag,←card_filter]
    exact single S (Nat.two_pow_pos _) ((Nat.coprime_two_left.mpr po).pow_left _) bounds
  have limit:=sum_le_sum (s:=range 2025) (fun i _=>point i)
  rw [sum_add_distrib] at limit
  simp only [sum_const,card_range,nsmul_eq_mul] at limit
  have geo:=geometric W 22 2025
  change (∑ i∈range 2025,W/2^(23+i))≤W/2^22 at geo
  omega

/-- The interval bound applies to each fixed first prime using the full set
of eligible second primes or any selected subset. -/
theorem all_row_bounds (p : ℕ) (po : Odd p) (S : Finset ℕ)
    (data : ∀q∈S, start true<q ∧ q≤start true+W ∧ 9<p*q ∧ p*q<2^2048) :
    (∑ q∈S, (flag 6 (p*q)+flag 7 (p*q))) + (∑ q∈S, middle (p*q))
      ≤ ∑ q∈S,level (p*q) ∧
    (∑ q∈S,level (p*q)) ≤ (∑ q∈S, (flag 6 (p*q)+flag 7 (p*q))) +
      (∑ q∈S,middle (p*q)) + 9*(∑q∈S,flag 13 (p*q))+W/2^22+4096 := by
  have formula := sum_congr (s₁:=S) rfl (fun q hq=>pieces (data q hq).2.2.1 (data q hq).2.2.2)
  have near:=sum_le_sum (s:=S) (fun q _=>near_bound (p*q))
  rw [←mul_sum] at near
  have tail:=row_tail p po S (fun q hq=>⟨(data q hq).1,(data q hq).2.1⟩)
  change (∑ q∈S,block 23 2025 (p*q))≤W/2^22+4096 at tail
  simp only [sum_add_distrib] at formula ⊢
  omega

end PrimeFactors.NinthSelectorTails
