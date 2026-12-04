import PrimeFactors.PascalLaneParity
import PrimeFactors.JacobiResidueLift
import Mathlib.Data.Int.CardIntervalMod

/-! Bisection of individual Pascal lane parities at a single even modulus. -/
namespace PrimeFactors.PascalFixedLaneSearch

open Finset PascalLaneParity NodalPascalSpectrum

def center (n : ℕ) := (n-1)/2

/-- In a symmetric interval, a residue class preserved by reflection has
odd size precisely when it contains the unique fixed integer, the center. -/
private theorem symmetric_lane {m a c z : ℕ} (a_le : a ≤ c) (c_lt : c < z)
    (sum : a+z = 2*c+1) (r : ZMod m) (fixed : r+r = (c:ZMod m)+c) :
    Odd (∑ k ∈ Ico a z, (if (k:ZMod m)=r then (1:ℤ) else 0)) ↔ (c:ZMod m)=r := by
  classical
  let f (k : ℕ) : ℤ := if (k:ZMod m)=r then 1 else 0
  have pair : ∑ k ∈ Ico a c, f k = ∑ k ∈ Ico (c+1) z, f k := by
    apply sum_bij' (fun k _ => 2*c-k) (fun k _ => 2*c-k)
    · intro k hk
      obtain ⟨_,_⟩ := mem_Ico.mp hk
      apply mem_Ico.mpr
      omega
    · intro k hk
      obtain ⟨_,_⟩ := mem_Ico.mp hk
      apply mem_Ico.mpr
      omega
    · intro k hk
      obtain ⟨_,_⟩ := mem_Ico.mp hk
      omega
    · intro k hk
      obtain ⟨_,_⟩ := mem_Ico.mp hk
      omega
    · intro k hk
      have small : k ≤ 2*c := by have := (mem_Ico.mp hk).2; omega
      have cond : ((2*c-k:ℕ):ZMod m)=r ↔ (k:ZMod m)=r := by
        rw [Nat.cast_sub small, Nat.cast_mul, Nat.cast_ofNat]
        constructor <;> intro h <;> linear_combination -h-fixed
      simp only [f, cond]
  have full := sum_Ico_consecutive f a_le c_lt.le
  have right := sum_Ico_consecutive f (Nat.le_succ c) c_lt
  have mid : ∑ k ∈ Ico c (c+1), f k = f c := by simp
  change Odd (∑ k ∈ Ico a z, f k) ↔ _
  rw [← full, ← right, mid, ← pair]
  by_cases hit : (c:ZMod m)=r
  · have one : f c=1 := if_pos hit
    rw [one, Int.odd_iff]
    exact iff_of_true (by omega) hit
  · have zero : f c=0 := if_neg hit
    rw [zero, Int.odd_iff]
    exact iff_of_false (by omega) hit

private theorem fixed {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (band : q<2*p) (op : Odd p) (oq : Odd q) (r : ZMod m)
    (self : r+r = (center (p*q):ZMod m)+center (p*q)) :
    Odd (lane (p*q) r) ↔ (center (p*q):ZMod m)=r := by
  have sq : p^2 ≤ p*q := by simpa [pow_two] using Nat.mul_le_mul_left p lt.le
  have hi : p*q < 2*p^2 := by
    simpa [pow_two, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_left band hp.pos
  have odd := Nat.odd_iff.mp (op.mul oq)
  have decomp : p*q = 2*center (p*q)+1 := by unfold center; omega
  rw [lane, hit_interval hp hq lt band]
  exact symmetric_lane (a:=p*q-p^2) (z:=p^2) (c:=center (p*q)) (by omega) (by omega) (by omega) r self

/-- One bit takes the parity of one residue class among the positive decisions
of the product-defined Pascal mask. -/
noncomputable def read (m n i : ℕ) : ℕ :=
  if Odd (lane n ((center n+i:ℕ):ZMod m)) then 1 else 0

/-- The two boundary bits are known without querying either lane. -/
theorem baselines {p q h : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (band : q<2*p) (op : Odd p) (oq : Odd q) (pos : 0<h) :
    read (2*h) (p*q) 0 = 1 ∧ read (2*h) (p*q) h = 0 := by
  let c := center (p*q)
  have twice : (h:ZMod (2*h))+h = 0 := by
    rw [← Nat.cast_add, show h+h=2*h by omega, ZMod.natCast_self]
  have shift : (c:ZMod (2*h))+h + (c+h) = c+c := by linear_combination twice
  have non : (c:ZMod (2*h)) ≠ c+h := by
    intro eq
    have zero : (h:ZMod (2*h)) = 0 := by linear_combination -eq
    have divides := (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp zero
    have := Nat.le_of_dvd pos divides
    omega
  have first := (fixed hp hq lt band op oq (c : ZMod (2*h)) rfl).mpr rfl
  have second := (fixed (m:=2*h) hp hq lt band op oq ((c:ZMod (2*h))+(h:ZMod (2*h))) shift).not.mpr non
  simpa only [read, c, Nat.add_zero, Nat.cast_add, first, second, if_true, if_false] using
    (show (1:ℕ)=1 ∧ (0:ℕ)=0 from ⟨rfl,rfl⟩)

private theorem ends_of_change {p q h i : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (band : q<2*p) (changeBit : read (2*h) (p*q) i ≠ read (2*h) (p*q) (i+1)) :
    let r := center (p*q)+i+1
    (((p^2:ℕ):ZMod (2*h)) = r) ∨ (((p*q-p^2:ℕ):ZMod (2*h)) = r) := by
  let r := center (p*q)+i+1
  have prev : (r:ZMod (2*h))-1 = ((center (p*q)+i:ℕ):ZMod (2*h)) := by
    dsimp [r]
    push_cast
    ring
  have nex : center (p*q)+(i+1) = r := by omega
  have delta := derivative hp hq lt band (r:ZMod (2*h))
  have different : lane (p*q) ((r:ZMod (2*h))-1) ≠ lane (p*q) (r:ZMod (2*h)) := by
    intro eq
    apply changeBit
    rw [read, read, nex, ← prev, eq]
  change (((p^2:ℕ):ZMod (2*h)) = r) ∨ (((p*q-p^2:ℕ):ZMod (2*h)) = r)
  by_contra! no
  rw [if_neg no.1, if_neg no.2] at delta
  exact different (sub_eq_zero.mp (by simpa using delta))

/-- The two endpoints have opposite parity. A parity change therefore gives
the residue of p² without measuring the sign of the endpoint difference. -/
theorem orient {p q h i : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (band : q<2*p) (op : Odd p) (oq : Odd q)
    (changeBit : read (2*h) (p*q) i ≠ read (2*h) (p*q) (i+1)) :
    let r := center (p*q)+i+1
    (if Odd r then (r:ZMod (2*h)) else (p*q:ℕ)- (r:ZMod (2*h))) = (p^2 : ℕ) := by
  let r := center (p*q)+i+1
  have ends := ends_of_change hp hq lt band changeBit
  have same {a b : ℕ} (eq : (a:ZMod (2*h))=b) : a%2=b%2 :=
    ((ZMod.natCast_eq_natCast_iff ..).mp eq).of_dvd (dvd_mul_right 2 h)
  have upper := Nat.odd_iff.mp (op.pow (n:=2))
  have product := Nat.odd_iff.mp (op.mul oq)
  have sq : p^2 ≤ p*q := by simpa [pow_two] using Nat.mul_le_mul_left p lt.le
  change (if Odd r then (r:ZMod (2*h)) else (p*q:ℕ)-(r:ZMod (2*h))) = (p^2:ℕ)
  rcases ends with high | low
  · have parity := same high
    have odd : Odd r := Nat.odd_iff.mpr (by omega)
    exact (if_pos odd).trans high.symm
  · have parity := same low
    have even : ¬Odd r := by rw [Nat.odd_iff]; omega
    rw [if_neg even, ← low, Nat.cast_sub sq]
    ring

/-- In modulus 2^(k+1), the cached initial bit is 1. Every round of the
existing bisection evaluates one new single lane at this same modulus. -/
noncomputable def squareEnding (n k : ℕ) : ZMod (2*(2^k)) :=
  let F := read (2*(2^k)) n
  let edge := JacobiResidueLift.bisect F 0 1 k
  let r := center n+edge+1
  if Odd r then r else (n:ZMod (2*(2^k)))-r

theorem recover {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (band : q<2*p) (op : Odd p) (oq : Odd q) (k : ℕ) :
    squareEnding (p*q) k = (p^2:ℕ) := by
  let F := read (2*(2^k)) (p*q)
  have ends := baselines hp hq lt band op oq (pow_pos (by decide : 0 < 2) k)
  have start : F 0 = 1 := ends.1
  have finish : F (0+2^k) = 0 := by simpa only [Nat.zero_add] using ends.2
  have diff : F 0 ≠ F (0+2^k) := by rw [start, finish]; decide
  have found := (JacobiResidueLift.bisect_correct F 0 k diff).2.2
  rw [start] at found
  exact orient hp hq lt band op oq found

/-- In a block of four potential edges, only residues 1 and n-1 modulo 8
are compatible with an odd square and its reflected partner. -/
private def compatible (n i : ℕ) : Bool :=
  let r := (center n+i+1)%8
  r == 1 || r == (n-1)%8

private theorem unique_four {n a i j : ℕ} (hn : Odd n) (hi : i < 4) (hj : j < 4)
    (ci : compatible n (4*a+i)) (cj : compatible n (4*a+j)) : i = j := by
  have on := Nat.odd_iff.mp hn
  have balance : n = 2*center n+1 := by unfold center; omega
  simp only [compatible, Bool.or_eq_true, beq_iff_eq] at ci cj
  rcases ci with h | h <;> rcases cj with h' | h' <;> omega

private theorem one_change {F : ℕ → ℕ} {a : ℕ} (different : F a ≠ F (a+4)) :
    ∃ j < 4, F (a+j) ≠ F (a+j+1) := by
  by_contra! h
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  simp only [Nat.add_zero] at h₀
  exact different (h₀.trans (h₁.trans (h₂.trans h₃)))

/-- k single parity measurements, all at the fixed width 8*2^k. The final
four-position choice uses public residues only. -/
noncomputable def compressed (n k : ℕ) : ZMod (2*(4*2^k)) :=
  let F := read (2*(4*2^k)) n
  let block := JacobiResidueLift.bisect (fun j => F (4*j)) 0 1 k
  let j := Nat.findGreatest (fun j => compatible n (4*block+j)) 3
  let r := center n+(4*block+j)+1
  if Odd r then r else (n:ZMod (2*(4*2^k)))-r

theorem compressed_correct {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (band : q<2*p) (op : Odd p) (oq : Odd q) (k : ℕ) : compressed (p*q) k = (p^2 : ℕ) := by
  let h := 4*2^k
  let F := read (2*h) (p*q)
  let Q := fun j => F (4*j)
  have ends := baselines hp hq lt band op oq (show 0<h by dsimp [h]; positivity)
  have start : Q 0 = 1 := ends.1
  have finish : Q (0+2^k) = 0 := by simpa only [Q, Nat.zero_add] using ends.2
  have diff : Q 0 ≠ Q (0+2^k) := by rw [start, finish]; decide
  let a := JacobiResidueLift.bisect Q 0 1 k
  have found := (JacobiResidueLift.bisect_correct Q 0 k diff).2.2
  rw [start] at found
  change F (4*a) ≠ F (4*(a+1)) at found
  rw [Nat.mul_add, Nat.mul_one] at found
  obtain ⟨j, small, changeBit⟩ := one_change found
  have eight : 8 ∣ 2*h := ⟨2^k, by dsimp [h]; ring⟩
  have square : p^2%8=1 := by
    simpa [ending] using (ending_correct hp hq lt band op oq 0).symm
  have sq : p^2 ≤ p*q := by simpa [pow_two] using Nat.mul_le_mul_left p lt.le
  have ok : compatible (p*q) (4*a+j) := by
    simp only [compatible, Bool.or_eq_true, beq_iff_eq]
    rcases ends_of_change hp hq lt band changeBit with left | right
    · have red := ((ZMod.natCast_eq_natCast_iff ..).mp left).of_dvd eight
      change p^2%8 = (center (p*q)+(4*a+j)+1)%8 at red
      omega
    · have red := ((ZMod.natCast_eq_natCast_iff ..).mp right).of_dvd eight
      change (p*q-p^2)%8 = (center (p*q)+(4*a+j)+1)%8 at red
      omega
  let C := fun j => compatible (p*q) (4*a+j) = true
  have valid : C (Nat.findGreatest C 3) := Nat.findGreatest_spec (P:=C) (by omega : j≤3) ok
  have eq := unique_four (op.mul oq) (Nat.lt_succ_of_le (Nat.findGreatest_le (P:=C) 3)) small valid ok
  have flip := orient hp hq lt band op oq changeBit
  change (let j := Nat.findGreatest C 3; let r := center (p*q)+(4*a+j)+1
          if Odd r then (r:ZMod (2*h)) else (p*q:ℕ)-(r:ZMod (2*h))) = (p^2:ℕ)
  simpa only [eq] using flip

/-- Exact number of raw Pascal columns visited when a lane is evaluated by
testing each of its entries, independently of how many entries are nonunits. -/
noncomputable def inspections (n m r : ℕ) : ℕ := ((range n).filter fun i => i ≡ r [MOD m]).card

theorem inspections_exact (n m r : ℕ) (pos : 0 < m) :
    inspections n m r = n/m + if r%m < n%m then 1 else 0 := by
  rw [inspections, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card n pos]

/-- A transcript of k single-lane queries costs at most k·ceil(n/m) raw
column tests; this counts each query even if the list repeats a lane. -/
theorem inspection_budget (n m : ℕ) (pos : 0<m) (queries : List ℕ) :
    (queries.map (inspections n m)).sum ≤ queries.length * (n/m + if n%m = 0 then 0 else 1) := by
  induction queries with
  | nil => simp
  | cons r rs ih =>
    have one : inspections n m r ≤ n/m + if n%m = 0 then 0 else 1 := by
      rw [inspections_exact n m r pos]
      split_ifs <;> omega
    simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add one ih

theorem control : ExactFactorization 4717 [53,89] ∧ (compressed 4717 5).val = 249 := by
  refine ⟨by norm_num [ExactFactorization], ?_⟩
  rw [show 4717=53*89 by decide, compressed_correct (by decide : Nat.Prime 53)
    (by decide : Nat.Prime 89) (by decide) (by decide) (by decide) (by decide), ZMod.val_natCast]
  decide

end PrimeFactors.PascalFixedLaneSearch
