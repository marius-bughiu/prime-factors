import PrimeFactors.OrderedDyadicMomentReadings

/-! # A quarter-period scan for the ordered Jacobi prefix grid

An even quadratic character with value one at two identifies the missing
half-grid prefixes with differences of earlier prefixes. The change of
dyadic level is necessary because one of the indices in the identity is
even. -/

namespace PrimeFactors.QuarterJacobiPrefixGrid

open Finset JacobiProgressionWeights OrderedDyadicMomentReadings
open private PrimeFactors.JacobiProgressionWeights.bracket from PrimeFactors.JacobiProgressionWeights

private theorem succ_prefix (N x : ℕ) :
    prefixSum N (x+1) = prefixSum N x + jacobiSym x N := by simp [prefixSum,sum_range_succ]

private theorem mid_zero {N : ℕ} (one : N%8=1) (ns : ¬IsSquare N) :
    prefixSum N ((N+1)/2) = 0 := by
  have h := prefix_reflection (k:=1) one ns (by decide : 0<1) (by decide : 1<2^1)
  have atMid : endpoint N 2 1 = (N+1)/2 := by unfold endpoint; omega
  change prefixSum N (endpoint N 2 1) = -prefixSum N (endpoint N 2 1) at h
  rw [atMid] at h
  omega

private theorem symbol_double {N : ℕ} (one : N%8=1) (t : ℕ) :
    jacobiSym ((2*t:ℕ):ℤ) N = jacobiSym t N := by
  have odd : Odd N := Nat.odd_iff.mpr (by omega)
  have two : jacobiSym 2 N=1 := by
    rw [jacobiSym.at_two odd,ZMod.χ₈_nat_eq_if_mod_eight]
    simp [one,show N%2=1 by omega]
  simp [Nat.cast_mul,jacobiSym.mul_left,two]

private theorem symbol_mirror {N a b : ℕ} (one : N%8=1) (ends : a+b=N) :
    jacobiSym a N=jacobiSym b N := by
  have odd : Odd N := Nat.odd_iff.mpr (by omega)
  have modl : (a:ℤ) ≡ -(b:ℤ) [ZMOD (N:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-1,by omega⟩
  rw [jacobiSym.mod_left' modl,jacobiSym.neg _ odd]
  simp [ZMod.χ₄_nat_one_mod_four (by omega : N%4=1)]

/-- Integer prefix form of the doubling identity, with both natural
cutoffs adding to the midpoint rounded upward. -/
theorem prefix_split {N : ℕ} (one : N%8=1) (ns : ¬IsSquare N) {x y : ℕ}
    (mid : x+y=(N+1)/2) : prefixSum N x = prefixSum N y - prefixSum N (2*y) := by
  induction y generalizing x with
  | zero =>
    simp only [add_zero] at mid
    rw [mid,mid_zero one ns]
    simp [prefixSum]
  | succ y ih =>
    have prev := ih (x:=x+1) (by omega)
    have ends : (2*y+1)+2*x=N := by omega
    have equal := (symbol_mirror one ends).trans (symbol_double one x)
    rw [succ_prefix] at prev
    rw [show 2*(y+1)=(2*y+1)+1 by omega, succ_prefix N (2*y+1),succ_prefix N (2*y),
      succ_prefix N y, symbol_double one y, equal]
    omega

private theorem endpoint_unique {N U i t : ℕ} (up : 0<U) (lo : i*N≤U*t) (hi : U*t < i*N+U) :
    endpoint N U i = t := by
  have room := PrimeFactors.JacobiProgressionWeights.bracket N U i up
  rcases lt_trichotomy (endpoint N U i) t with lt|eq|gt
  · have bound := Nat.mul_le_mul_left U lt
    rw [Nat.mul_succ] at bound
    omega
  · exact eq
  · have bound := Nat.mul_le_mul_left U gt
    rw [Nat.mul_succ] at bound
    omega

private theorem endpoint_mono (N U : ℕ) {i j : ℕ} (le : i≤j) : endpoint N U i ≤ endpoint N U j := by
  have h := Nat.mul_le_mul_right N le
  unfold endpoint
  exact Nat.div_le_div_right (by omega)

private theorem nonzero_label {N U r : ℕ} (cop : U.Coprime N) (pos : 0<r) (lt : r<U) :
    0 < label N U r := by
  by_contra! h
  have z : label N U r=0 := by omega
  have lab := label_mod N U r (pos.trans lt)
  have modl : r*N ≡ 0*N [MOD U] := Int.natCast_modEq_iff.mp (by simpa [z] using lab.neg.symm)
  exact pos.ne' ((Nat.ModEq.cancel_right_of_coprime cop modl).eq_of_lt_of_lt lt (pos.trans lt))

/-- Reflection around a half-grid endpoint and doubling of the reflected
index make the same rounding choice in the two prefixes. -/
private theorem rounded {N h r : ℕ} (odd : Odd N) (cop : (2*h).Coprime N) (pos : 0<r) (lt : r<h) :
    ∃ y : ℕ, endpoint N (2*h) r + y = (N+1)/2 ∧
      ((endpoint N (2*h) (h-r) = y ∧ endpoint N (2*h) (2*h-2*r) = 2*y) ∨
       (endpoint N (2*h) (h-r) = y+1 ∧ endpoint N (2*h) (2*h-2*r) = 2*y+1)) := by
  let x := endpoint N (2*h) r
  let d := label N (2*h) r
  let m := (N+1)/2
  have hp : 0<h := pos.trans lt
  have up : 0<2*h := by omega
  have nform : N+1=2*m := by
    have ho := Nat.odd_iff.mp odd
    dsimp [m]
    omega
  have mid : endpoint N (2*h) h=m := by
    apply endpoint_unique up <;> nlinarith only [nform,hp]
  have le : x≤m := (endpoint_mono N (2*h) lt.le).trans mid.le
  let y := m-x
  have comp : x+y=m := by dsimp [y]; omega
  refine ⟨y,comp,?_⟩
  have top : d<2*h := label_lt N _ _ up
  have dp : 0<d := nonzero_label cop pos (by omega)
  have tag : (2*h)*x=r*N+d := label_identity N (2*h) r up
  have same : h*(N+1)=(2*h)*(x+y) := by rw [comp,nform]; ring
  have canceled := Nat.sub_add_cancel (Nat.mul_le_mul_right N lt.le)
  have base : (h-r)*N+h=(2*h)*y+d := by
    rw [Nat.sub_mul]
    nlinarith only [canceled,same,tag]
  have twice : (2*h-2*r)*N+2*h=(2*h)*(2*y)+2*d := by
    rw [← Nat.mul_sub_left_distrib, Nat.mul_assoc]
    nlinarith only [base]
  by_cases lower : d≤h
  · left
    constructor <;> apply endpoint_unique up <;> omega
  · right
    constructor <;> apply endpoint_unique up <;> rw [Nat.mul_succ] <;> omega

/-- On every dyadic grid with U=2^(k+1), each strict interior index has
an exact two-prefix relation. This is an integer equality. -/
theorem grid_identity {N k r : ℕ} (one : N%8=1) (ns : ¬IsSquare N) (pos : 0<r) (lt : r<2^k) :
    orderedPrefix N (2*2^k) r =
      orderedPrefix N (2*2^k) (2^k-r) - orderedPrefix N (2*2^k) (2*2^k-2*r) := by
  have odd : Odd N := Nat.odd_iff.mpr (by omega)
  have cop : (2*2^k).Coprime N := by
    rw [←pow_succ']
    exact ((Nat.coprime_two_right.mpr odd).pow_right _).symm
  obtain ⟨y,mid,rounding⟩ := rounded odd cop pos lt
  have sp := prefix_split one ns mid
  change prefixSum _ _ = prefixSum _ _ - prefixSum _ _
  rcases rounding with ⟨hf,hg⟩|⟨hf,hg⟩
  · rwa [hf,hg]
  · rw [hf,hg,succ_prefix,succ_prefix, symbol_double one y]
    omega

/-- Doubling both the modulus of the grid and its index preserves the
ceiling endpoint exactly, for every denominator. -/
theorem refine_endpoint (N U i : ℕ) (up : 0 < U) :
    endpoint N (2*U) (2*i) = endpoint N U i := by
  have room := PrimeFactors.JacobiProgressionWeights.bracket N U i up
  apply endpoint_unique (by omega)
  · convert Nat.mul_le_mul_left 2 room.1 using 1 <;> ring
  · convert Nat.mul_lt_mul_of_pos_left room.2 (by decide : 0<2) using 1 <;> ring

private theorem zero_index (N U : ℕ) (up : 0<U) : orderedPrefix N U 0 = 0 := by
  have ep : endpoint N U 0 = 0 := endpoint_unique up (by simp) (by simpa using up)
  simp [orderedPrefix,ep,prefixSum]

private theorem zero_mid {N : ℕ} (one : N%8=1) (ns : ¬IsSquare N) (h : ℕ) (hp : 0<h) :
    orderedPrefix N (2*h) h=0 := by
  have nform : N+1=2*((N+1)/2) := by omega
  have ep : endpoint N (2*h) h=(N+1)/2 := by
    apply endpoint_unique (by omega) <;> nlinarith only [nform,hp]
  simpa only [orderedPrefix,ep] using mid_zero one ns

/-- The second prefix lies on the coarser grid. This version also covers the
halfway endpoint where the Jacobi prefix is zero. -/
theorem coarser_step {N k r : ℕ} (one : N%8=1) (ns : ¬IsSquare N)
    (pos : 0<r) (cap : r ≤ 2*2^k) :
    orderedPrefix N (4*2^k) r = orderedPrefix N (4*2^k) (2*2^k-r) -
      orderedPrefix N (2*2^k) (2*2^k-r) := by
  have mid := zero_mid one ns (2*2^k) (by positivity)
  have twice : 2*(2*2^k)=4*2^k := by ring
  rw [twice] at mid
  rcases cap.eq_or_lt with rfl|lt
  · rw [mid, Nat.sub_self, zero_index _ _ (by positivity), zero_index _ _ (by positivity), sub_zero]
  have H : 2^(k+1) = 2*2^k := pow_succ' 2 k
  have eq := grid_identity (k:=k+1) one ns pos (H ▸ lt)
  rw [H, ←Nat.mul_sub_left_distrib, twice] at eq
  have refined := refine_endpoint N (2*2^k) (2*2^k-r) (by positivity)
  rw [twice] at refined
  simpa only [orderedPrefix,refined] using eq

/-- Reconstruct an interior or midpoint prefix on a 4·2^k grid. Only seed
indices at most 2^k are required. The coarser recursive call reads the
even indices of the original seed array. -/
def reconstruct : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, samples, r => if r ≤ 1 then samples r else 0
  | k+1, samples, r =>
    if r ≤ 2^(k+1) then samples r
    else
      let j := 2*2^(k+1)-r
      samples j - reconstruct k (fun i => samples (2*i)) j

/-- Arbitrary extensions of the initial data beyond the first quarter work.
At most one coarser recursive call is made per grid level. -/
theorem reconstruct_correct {N : ℕ} (one : N%8=1) (ns : ¬IsSquare N) (k : ℕ)
    (samples : ℕ → ℤ) (first : ∀ i ≤ 2^k, samples i = orderedPrefix N (4*2^k) i)
    (r : ℕ) (cap : r ≤ 2*2^k) :
    reconstruct k samples r = orderedPrefix N (4*2^k) r := by
  induction k generalizing samples r with
  | zero =>
    by_cases le : r ≤ 1
    · simpa [reconstruct,le] using first r (by simpa using le)
    · have eq : r=2 := by norm_num at cap; omega
      subst r
      simpa [reconstruct] using (zero_mid one ns 2 (by decide)).symm
  | succ k ih =>
    by_cases le : r ≤ 2^(k+1)
    · simpa only [reconstruct,if_pos le] using first r le
    simp only [reconstruct,if_neg le]
    let j := 2*2^(k+1)-r
    have small : j ≤ 2^(k+1) := by dsimp [j]; omega
    have level : 2*2^(k+1)=4*2^k := by rw [pow_succ']; ring
    have fine : 2*(4*2^k)=4*2^(k+1) := by rw [pow_succ']; ring
    have refined (i : ℕ) : orderedPrefix N (4*2^(k+1)) (2*i) = orderedPrefix N (4*2^k) i := by
      simpa only [orderedPrefix,fine] using congrArg (prefixSum N) (refine_endpoint N (4*2^k) i (by positivity))
    have coarse (i : ℕ) (lt : i≤2^k) : samples (2*i) = orderedPrefix N (4*2^k) i :=
      (first _ (by rw [pow_succ']; omega)).trans (refined i)
    have rec := ih (fun i => samples (2*i)) coarse j (by simpa only [pow_succ' 2 k] using small)
    change samples j - reconstruct k (fun i => samples (2*i)) j = _
    rw [first j small,rec]
    have rule := coarser_step one ns (k:=k+1) (r:=r) (by omega) cap
    change orderedPrefix N (4*2^(k+1)) r = orderedPrefix N (4*2^(k+1)) j -
      orderedPrefix N (2*2^(k+1)) j at rule
    rw [level] at rule
    exact rule.symm

/-- Reconstruction respects every integer modulus. Only residues at the
quarter-grid positions need be supplied when residues are the desired output. -/
theorem reconstruct_modEq (m : ℤ) (k : ℕ) (a b : ℕ → ℤ)
    (known : ∀ i ≤ 2^k, a i ≡ b i [ZMOD m]) (r : ℕ) :
    reconstruct k a r ≡ reconstruct k b r [ZMOD m] := by
  induction k generalizing a b r with
  | zero =>
    by_cases le : r ≤ 1
    · simpa [reconstruct,le] using known r (by simpa using le)
    · simp [reconstruct,le]
  | succ k ih =>
    by_cases le : r ≤ 2^(k+1)
    · simpa only [reconstruct,if_pos le] using known r le
    let j := 2*2^(k+1)-r
    have small : j≤2^(k+1) := by dsimp [j]; omega
    have coarse (i : ℕ) (hi : i ≤ 2^k) : a (2*i) ≡ b (2*i) [ZMOD m] :=
      known _ (by rw [pow_succ']; omega)
    simpa only [reconstruct,if_neg le,j] using (known j small).sub
      (ih (fun i => a (2*i)) (fun i => b (2*i)) coarse j)

/-- The largest seed endpoint is precisely ceil(N/4) for every grid level. -/
theorem last_endpoint (N k : ℕ) : endpoint N (4*2^k) (2^k) = (N+3)/4 := by
  induction k with
  | zero => simp [endpoint]
  | succ k ih =>
    rw [pow_succ',show 4*(2*2^k)=2*(4*2^k) by ring, refine_endpoint _ _ _ (by positivity), ih]

end PrimeFactors.QuarterJacobiPrefixGrid
