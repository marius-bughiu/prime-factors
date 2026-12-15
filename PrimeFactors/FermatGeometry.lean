import PrimeFactors.FermatFrontier
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort

/-! Generate exactly the positions allowed by square tests modulo 16 and 9.
The first screen repeats every eight midpoints, so the joint period is 72. -/
namespace PrimeFactors.FermatGeometry

open Finset

/-- Admissible midpoint residues. The table stores N modulo the square-test
modulus, which can differ from the period in the midpoint coordinate. -/
noncomputable def lanes (m period n : ℕ) : Finset ℕ :=
  (range period).filter fun h =>
    h^2 % m ∈ (range m).image fun d => (n+d^2)%m

set_option maxHeartbeats 1000000 in
theorem counts :
    (∀ n : Fin 16, n.val%2=1 → (lanes 16 8 n.val).card=2) ∧
    (∀ n : Fin 9, n.val%3≠0 → (lanes 9 9 n.val).card≤3) := by
  decide +kernel

/-- The two CRT coefficients are 1 and 0, and 0 and 1, respectively. -/
def seed (L a b : ℕ) := (9*a+64*b+(72-L%72))%72

/-- Zero-based offsets from the first ordinary Fermat trial. -/
noncomputable def offsets (N blocks : ℕ) : Finset ℕ :=
  ((range blocks) ×ˢ ((lanes 16 8 (N%16)) ×ˢ (lanes 9 9 (N%9)))).image fun t =>
    72*t.1 + seed (ceilSqrt N) t.2.1 t.2.2

theorem work {N : ℕ} (odd : N%2=1) (three : N%3≠0) (blocks : ℕ) :
    (offsets N blocks).card ≤ 6*blocks := by
  have two := counts.1 ⟨N%16, by omega⟩ (by dsimp; omega)
  have bound := counts.2 ⟨N%9, by omega⟩ (by dsimp; omega)
  change (lanes 9 9 (N%9)).card ≤ 3 at bound
  unfold offsets
  apply card_image_le.trans
  rw [card_product,card_range,card_product,two,Nat.mul_comm 6]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem reduce_square (h : ℕ) : h^2 % 16 = (h%8)^2 % 16 := by
  have aux (a b : ℕ) : (a+8*b)^2 = a^2+16*(a*b+4*b^2) := by ring
  have eq := aux (h%8) (h/8)
  rw [Nat.mod_add_div] at eq
  rw [eq, Nat.add_mul_mod_self_left]

private theorem reduce_target (N d m : ℕ) :
    (N+d^2)%m = (N%m+(d%m)^2)%m := by
  rw [Nat.add_mod N, Nat.pow_mod d, Nat.add_mod_mod]

theorem covers {N h d : ℕ} (hit : h^2 = N+d^2) :
    h%8 ∈ lanes 16 8 (N%16) ∧ h%9 ∈ lanes 9 9 (N%9) := by
  constructor
  · refine mem_filter.mpr ⟨mem_range.mpr (by omega), mem_image.mpr
      ⟨d%16,mem_range.mpr (by omega),?_⟩⟩
    rw [← reduce_square,hit,← reduce_target N d]
  · refine mem_filter.mpr ⟨mem_range.mpr (by omega), mem_image.mpr
      ⟨d%9,mem_range.mpr (by omega),?_⟩⟩
    rw [← Nat.pow_mod,hit,← reduce_target N d]

theorem seed_eq (L i : ℕ) : seed L ((L+i)%8) ((L+i)%9) = i%72 := by
  let a := (L+i)%8
  let b := (L+i)%9
  let x := 9*a+64*b+(72-L%72)
  have eq : x+72*((L+i)/8 + 8*((L+i)/9)) = i+72*(L+i+1+L/72) := by
    dsimp [x,a,b]
    omega
  change x%72 = i%72
  have m := congrArg (fun z : ℕ => z % 72) eq
  dsimp only at m
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at m
  exact m

private theorem locate {L blocks i : ℕ} {A B : Finset ℕ}
    (mem : i < 72*blocks) (ha : (L+i)%8 ∈ A) (hb : (L+i)%9 ∈ B) :
    i ∈ ((range blocks) ×ˢ (A ×ˢ B)).image
      (fun t => 72*t.1 + seed L t.2.1 t.2.2) := by
  have within : i/72 ∈ range blocks := mem_range.mpr (by omega)
  have pair : ((L+i)%8,(L+i)%9) ∈ A ×ˢ B := mem_product.mpr ⟨ha,hb⟩
  have triple : (i/72,(L+i)%8,(L+i)%9) ∈ range blocks ×ˢ (A ×ˢ B) :=
    mem_product.mpr ⟨within,pair⟩
  apply mem_image.mpr
  refine ⟨_,triple,?_⟩
  change 72*(i/72) + seed L ((L+i)%8) ((L+i)%9) = i
  rw [seed_eq,add_comm,Nat.mod_add_div]

theorem offset_of_hit {N blocks i d : ℕ} (mem : i < 72*blocks)
    (hit : (ceilSqrt N+i)^2 = N+d^2) : i ∈ offsets N blocks := by
  obtain ⟨a,b⟩ := covers hit
  exact locate mem a b

theorem offset_lt {N blocks i : ℕ} (mem : i ∈ offsets N blocks) : i < 72*blocks := by
  obtain ⟨⟨j,a,b⟩,p,rfl⟩ := mem_image.mp mem
  have h : j < blocks := mem_range.mp (mem_product.mp p).1
  dsimp only [seed]
  omega

/-- The order of testing does not affect a claim that the whole block missed. -/
noncomputable def screenedMiss (N blocks : ℕ) : Bool :=
  ((offsets N blocks).sort (· ≤ ·)).all fun i =>
    let delta := (ceilSqrt N+i)^2-N
    decide (delta.sqrt^2 ≠ delta)

theorem miss_iff (N blocks : ℕ) :
    screenedMiss N blocks=true ↔ fermatWindowMiss N (72*blocks)=true := by
  unfold screenedMiss fermatWindowMiss
  rw [List.all_eq_true,List.all_eq_true]
  constructor
  · intro test i hi
    let D := (ceilSqrt N+i)^2-N
    change decide (D.sqrt^2 ≠ D) = true
    apply decide_eq_true
    intro hit
    have le : N ≤ (ceilSqrt N+i)^2 := ceilSqrt_le_iff.mp (by omega)
    have eq : (ceilSqrt N+i)^2 = N+D.sqrt^2 := by rw [hit]; dsimp [D]; omega
    have bad := test i ((mem_sort _).mpr (offset_of_hit (List.mem_range.mp hi) eq))
    exact of_decide_eq_true bad hit
  · intro test i hi
    exact test i (List.mem_range.mpr (offset_lt ((mem_sort _).mp hi)))

/-- The number of integers above floor √N ruled out by the strict
next-midpoint cut, before any coprimality filters. -/
def excluded (N j : ℕ) := FermatFrontier.nextCut N (N.sqrt+j) - N.sqrt

private theorem bounds (N j : ℕ) :
    let s := N.sqrt
    let D := (s+j)^2-N+2*(s+j)
    2*s*j+j^2 ≤ D ∧ D ≤ 2*s*(j+1)+(j+1)^2 := by
  let s := N.sqrt
  let d := (s+j)^2-N
  have lower : (s+j)^2 ≤ d+N := by dsimp [d]; omega
  have upper : d+s^2 ≤ (s+j)^2 := by
    have le : s^2 ≤ N := Nat.sqrt_le' N
    have mono : s^2 ≤ (s+j)^2 := Nat.pow_le_pow_left (by omega) _
    dsimp [d]
    omega
  have high : N < (s+1)^2 := Nat.lt_succ_sqrt' _
  change 2*s*j+j^2 ≤ d+2*(s+j) ∧ d+2*(s+j) ≤ 2*s*(j+1)+(j+1)^2
  constructor <;> nlinarith only [lower,upper,high,Nat.zero_le j]

/-- Covering at least a² times the shorter prefix plus its next
midpoint more than multiplies the exact exclusion count by a.
There is no minimum input width and no asymptotic approximation. -/
theorem amplify {N j k a : ℕ} (size : a^2*(j+1) ≤ k) :
    a * excluded N j < excluded N k := by
  let s := N.sqrt
  let D (i : ℕ) := (s+i)^2-N+2*(s+i)
  have lin : a*(j+1) ≤ k := (Nat.mul_le_mul_right _
    (Nat.le_self_pow (by decide : 2 ≠ 0) a)).trans size
  have cmp : a^2 * D j ≤ D k := by
    have first : D j ≤ 2*s*(j+1)+(j+1)^2 := (bounds N j).2
    have last : 2*s*k+k^2 ≤ D k := (bounds N k).1
    apply (Nat.mul_le_mul_left (a^2) first).trans
    apply le_trans _ last
    rw [mul_add, ←mul_pow, mul_left_comm (a^2)]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ size) (Nat.pow_le_pow_left lin 2)
  have roots : a*(D j).sqrt ≤ (D k).sqrt := by
    apply Nat.le_sqrt'.mpr
    rw [mul_pow]
    exact (Nat.mul_le_mul_left _ (Nat.sqrt_le' _)).trans cmp
  have eq (i : ℕ) : excluded N i = i+1+(D i).sqrt := by
    unfold excluded FermatFrontier.nextCut
    dsimp [D,s]
    omega
  rw [eq,eq,mul_add]
  omega

/-- With six roots budgeted per block, even a parity scan can cover
at most 12b+1 positions before another possible square. Compare the exact
cutoff after these positions with that obtained from the 72-step period. -/
theorem screened_cut {p q b : ℕ} (op : Odd p) (oq : Odd q) (less : p < q)
    (three : (p*q)%3 ≠ 0) (pos : 0 < b) (miss : screenedMiss (p*q) b = true) :
    (offsets (p*q) b).card ≤ 6*b ∧
    3*excluded (p*q) (6*b) < excluded (p*q) (72*b) ∧
    2*excluded (p*q) (12*b+1) < excluded (p*q) (72*b) ∧
    (p*q).sqrt + excluded (p*q) (72*b) < q := by
  have raw := FermatFrontier.after_misses op oq less (by omega : 0 < 72*b)
    ((miss_iff _ _).mp miss)
  have last : (p*q).sqrt < q := by
    apply Nat.sqrt_lt'.mpr
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_right less (by omega)
  refine ⟨work (Nat.odd_iff.mp (op.mul oq)) three _,amplify (by omega),
    amplify (by omega),?_⟩
  unfold excluded
  omega

end PrimeFactors.FermatGeometry
