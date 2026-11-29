import PrimeFactors.HigherGridParityDefinitions
import PrimeFactors.PrimeGridWordPacking
import Mathlib.Data.Matrix.Notation

/-! # The finite residue classes distinguished by fourteen low digits

Only eight signatures occur at a fixed public product residue modulo 64.
Three parity tests selected using that residue distinguish the eight.
The first six coordinates of the plus grid suffice for these tests. -/

namespace PrimeFactors.PrimeGridSignatureClasses

open HigherGridParityResidues PrimeGridWordPacking

/-- Index the eight eligible product remainders and the 32 odd inputs. -/
def representative (i : Fin 32) : ℕ := 2*i.val+1
def partner (n : Fin 8) (i : Fin 32) : ℕ := (1+8*n.val)*(representative i)^15%64

/-- Reconstruct all fourteen bits from the three-test label. Bits are
interleaved, with the plus-grid digit first at each of the seven degrees. -/
noncomputable def menu : Fin 8 → Fin 8 → ℕ :=
  ![![0, 7151, 2140, 4831, 16064, 13551, 5212, 3551],
    ![0, 14475, 13936, 14391, 2816, 4171, 3440, 1079],
    ![0, 12671, 11264, 7311, 236, 8831, 1324, 16271],
    ![0, 16087, 2224, 14171, 5888, 13591, 12208, 15195],
    ![0, 11759, 8028, 14303, 4800, 751, 860, 10463],
    ![0, 1419, 10864, 10807, 2816, 8523, 4464, 5687],
    ![0, 14463, 8748, 2703, 11264, 11135, 15340, 10639],
    ![0, 12503, 5888, 1815, 13232, 6747, 5296, 5723]]

/-- Labels of the 32 possible odd representatives at each public remainder.
The kernel checks the resulting readings against both arithmetic formulas. -/
private noncomputable def lookup : Fin 8 → Fin 32 → Fin 8 :=
  ![![0, 5, 7, 2, 2, 1, 7, 4, 4, 3, 5, 6, 6, 3, 1, 0, 0, 1, 3, 6, 6, 5, 3, 4, 4, 7, 1, 2, 2, 7, 5, 0],
    ![0, 1, 7, 6, 0, 7, 5, 2, 6, 5, 3, 4, 2, 3, 1, 4, 4, 1, 3, 2, 4, 3, 5, 6, 2, 5, 7, 0, 6, 7, 1, 0],
    ![0, 1, 5, 4, 6, 3, 7, 2, 0, 3, 7, 6, 4, 1, 5, 2, 2, 5, 1, 4, 6, 7, 3, 0, 2, 7, 3, 6, 4, 5, 1, 0],
    ![0, 7, 5, 4, 2, 1, 7, 6, 2, 3, 1, 6, 0, 5, 3, 4, 4, 3, 5, 0, 6, 1, 3, 2, 6, 7, 1, 2, 4, 5, 7, 0],
    ![0, 1, 3, 6, 2, 1, 7, 4, 4, 3, 5, 6, 2, 7, 5, 0, 0, 5, 7, 2, 6, 5, 3, 4, 4, 7, 1, 2, 6, 3, 1, 0],
    ![0, 1, 7, 2, 4, 3, 5, 2, 6, 5, 7, 0, 6, 3, 1, 4, 4, 1, 3, 6, 0, 7, 5, 6, 2, 5, 3, 4, 2, 7, 1, 0],
    ![0, 1, 1, 6, 2, 3, 3, 0, 4, 7, 7, 2, 6, 5, 5, 4, 4, 5, 5, 6, 2, 7, 7, 4, 0, 3, 3, 2, 6, 1, 1, 0],
    ![0, 7, 3, 0, 4, 1, 5, 4, 6, 7, 1, 6, 2, 3, 5, 2, 2, 5, 3, 2, 6, 1, 7, 6, 4, 5, 1, 4, 0, 3, 7, 0]]

private noncomputable def observed (n : Fin 8) (i : Fin 32) : ℕ := menu n (lookup n i)

private noncomputable def masks : Fin 8 → Fin 3 → ℕ :=
  ![![1, 4, 32],
    ![1, 4, 56],
    ![1, 32, 24],
    ![1, 6, 40],
    ![1, 4, 40],
    ![1, 4, 48],
    ![1, 6, 48],
    ![1, 32, 6]]

def digit (x r : ℕ) : ℕ := (x/2^r)%2

private noncomputable def plusMask (v : Fin 6 → ℕ) (m : ℕ) : ℕ :=
  (∑ r : Fin 6, v r*digit m r.val)%2

/-- Three binary tests on the first six leading plus-grid digits. -/
noncomputable def fromSix (n : Fin 8) (v : Fin 6 → ℕ) : Fin 8 :=
  ⟨(plusMask v (masks n 0)+2*plusMask v (masks n 1)+4*plusMask v (masks n 2))%8,
    Nat.mod_lt _ (by decide)⟩

noncomputable def label (n : Fin 8) (x : ℕ) : Fin 8 := fromSix n (fun r => digit x (2*r.val))

/-- An unordered pair and its simultaneous negation have the same
representative. All four diagonal pairs form one further class. -/
def orbit (n : Fin 8) (i : Fin 32) : ℕ :=
  let p:=representative i
  let q:=partner n i
  if p=q then 0 else min (min p q) (min (64-p) (64-q))

private def agrees (n : Fin 8) : Prop := ∀ (i : Fin 32) (r : Fin 7),
  code 1 r (representative i) (partner n i)=digit (observed n i) (2*r.val) ∧
  code 9 r (representative i) (partner n i)=digit (observed n i) (2*r.val+1)

set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

private theorem agrees_zero : agrees 0 := by unfold agrees; decide +kernel

private theorem agrees_all (n : Fin 8) : agrees n := by
  fin_cases n
  · exact agrees_zero
  · unfold agrees; decide +kernel
  · unfold agrees; decide +kernel
  · unfold agrees; decide +kernel
  · unfold agrees; decide +kernel
  · unfold agrees; decide +kernel
  · unfold agrees; decide +kernel
  · unfold agrees; decide +kernel

private theorem recover_table : ∀ (n : Fin 8) (i : Fin 32),
    menu n (label n (observed n i))=observed n i := by decide +kernel

private theorem equally_labeled : ∀ (n : Fin 8) (i j : Fin 32),
    label n (observed n i)=label n (observed n j) ↔ orbit n i=orbit n j := by decide +kernel

/-- Every one of the eight possible labels has an actual pair of odd
residues at each permitted public product remainder. -/
theorem all_eight : ∀ (n j : Fin 8), ∃ i : Fin 32, label n (observed n i)=j := by decide +kernel

/-- On the 32 odd input residues, the same three measured bits identify
the unordered pair up to exchange and simultaneous negation, with all
four equal pairs identified. -/
theorem classification (n : Fin 8) (i j : Fin 32) :
    label n (observed n i)=label n (observed n j) ↔
      orbit n i=orbit n j := equally_labeled n i j

/-- All coordinates of the two grids follow from the same three tests. -/
theorem from_label (n : Fin 8) (i : Fin 32) (r : Fin 7) :
    let x:=menu n (label n (observed n i))
    code 1 r (representative i) (partner n i)=digit x (2*r.val) ∧
    code 9 r (representative i) (partner n i)=digit x (2*r.val+1) := by
  simpa only [recover_table] using agrees_all n i r

theorem partial_dependence {p q : ℕ} (a : ℕ) (r : Fin 7) :
    code a r p q=code a r (p%64) (q%64) := by
  have div : width r.val∣64 := by fin_cases r <;> decide
  simp only [code,Nat.mod_mod_of_dvd _ div]

private theorem partners : ∀ (n : Fin 8) (i : Fin 32) (j : Fin 64),
    representative i*j.val%64=1+8*n.val → j.val=partner n i := by decide +kernel

/-- Reduce the actual factors to the row indexed by the public product
and either one of the two odd residues. -/
theorem index {p q : ℕ} (po : Odd p) (one : p*q%8=1) :
    ∃ (n : Fin 8) (i : Fin 32),
      1+8*n.val=p*q%64 ∧ representative i=p%64 ∧ partner n i=q%64 := by
  let n : Fin 8:=⟨p*q%64/8,by have := Nat.mod_lt (p*q) (by decide : 0<64); omega⟩
  let i : Fin 32:=⟨p%64/2,by have := Nat.mod_lt p (by decide : 0<64); omega⟩
  have pmod := (Nat.mod_mod_of_dvd p (by decide : 2∣64)).trans (Nat.odd_iff.mp po)
  have nmod := (Nat.mod_mod_of_dvd (p*q) (by decide : 8∣64)).trans one
  have n_eq : 1+8*n.val=p*q%64 := by dsimp [n]; omega
  have i_eq : representative i=p%64 := by dsimp [representative,i]; omega
  refine ⟨n,i,n_eq,i_eq,?_⟩
  symm
  apply partners n i ⟨q%64,Nat.mod_lt q (by decide)⟩
  rw [i_eq,n_eq]
  exact (Nat.mul_mod p q 64).symm

/-- The label of the finite residue pair. -/
noncomputable def residueLabel (n : Fin 8) (i : Fin 32) := label n (observed n i)

/-- One odd reference residue for each measured class. -/
noncomputable def anchor : Fin 8 → Fin 8 → ℕ :=
  ![![1, 11, 7, 19, 15, 3, 23, 5],
    ![1, 3, 15, 21, 23, 13, 7, 5],
    ![1, 3, 15, 11, 7, 5, 9, 13],
    ![1, 11, 9, 19, 7, 5, 15, 3],
    ![1, 3, 9, 5, 15, 21, 7, 13],
    ![1, 3, 7, 11, 9, 13, 17, 5],
    ![1, 3, 9, 11, 17, 27, 7, 19],
    ![1, 11, 25, 5, 9, 13, 17, 3]]

theorem residue_bits (n : Fin 8) (i : Fin 32) (r : Fin 7) :
    code 1 r (representative i) (partner n i)=digit (menu n (residueLabel n i)) (2*r.val) ∧
    code 9 r (representative i) (partner n i)=digit (menu n (residueLabel n i)) (2*r.val+1) :=
  from_label n i r

theorem plus_selects (n : Fin 8) (i : Fin 32) :
    fromSix n (fun r => code 1 r (representative i) (partner n i))=residueLabel n i := by
  apply congrArg (fromSix n)
  funext r
  exact (agrees_all n i (r.castLE (by decide))).1

/-- These three cases make the product of the two differences divisible by 512. -/
def Near (p q a : ℕ) : Prop :=
  (p≡a [MOD 64] ∧ q≡a [MOD 8]) ∨ (p≡a [MOD 8] ∧ q≡a [MOD 64]) ∨
  (p≡a [MOD 32] ∧ q≡a [MOD 32])

private theorem anchors_fit : ∀ (n : Fin 8) (i : Fin 32),
    let a:=anchor n (residueLabel n i)
    Near (representative i) (partner n i) a ∨ Near (representative i) (partner n i) (512-a) := by
  unfold Near
  decide +kernel

/-- Higher bits of the factors preserve the divisibility defining a class. -/
private theorem lift_near {p q a : ℕ} (h : Near (p%64) (q%64) a) : Near p q a := by
  simpa only [Near,Nat.ModEq,Nat.mod_mod,Nat.mod_mod_of_dvd _ (by decide : 8∣64),
    Nat.mod_mod_of_dvd _ (by decide : 32∣64)] using h

private theorem divisible {p q t : ℕ} (near : Near p q t) :
    (512:ℤ) ∣ ((p:ℤ)-t)*((q:ℤ)-t) := by
  have sub {a b k : ℕ} (h : a≡b [MOD k]) : (k:ℤ)∣(a:ℤ)-b :=
    (Int.natCast_modEq_iff.mpr h.symm).dvd
  rcases near with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact mul_dvd_mul (sub a) (sub b)
  · exact mul_dvd_mul (sub a) (sub b)
  · exact dvd_trans (by decide : (512:ℤ)∣32*32) (mul_dvd_mul (sub a) (sub b))

private theorem sum_relation {p q t : ℕ} (near : Near p q t)
    (unit : t^128≡1 [MOD 512]) : p+q≡t^127*(t^2+p*q) [MOD 512] := by
  have prod := divisible near
  have mul : t*(p+q)≡t^2+p*q [MOD 512] := by
    apply Int.natCast_modEq_iff.mp
    rw [Int.modEq_iff_dvd]
    convert prod using 1
    push_cast
    ring
  have z := mul.mul_left (t^127)
  rw [←mul_assoc,←pow_succ] at z
  exact ((unit.mul_right (p+q)).symm.trans z) |> (by simpa using ·)

private theorem anchor_units : ∀ (n j : Fin 8),
    (anchor n j)^128≡1 [MOD 512] ∧ (512-anchor n j)^128≡1 [MOD 512] := by decide +kernel

private theorem anchor_sign : ∀ (n j : Fin 8), anchor n j≤512 := by decide +kernel

/-- Three parity tests, the public product, and an odd reference residue
give two opposite candidates for the exact prime sum modulo 512. -/
theorem sum_candidates {p q : ℕ} (n : Fin 8) (i : Fin 32)
    (p0 : representative i=p%64) (q0 : partner n i=q%64) :
    let a:=anchor n (residueLabel n i)
    let R:=a^127*(a^2+p*q)
    (p+q≡R [MOD 512]) ∨ (p+q+R≡0 [MOD 512]) := by
  let a:=anchor n (residueLabel n i)
  have h := anchors_fit n i
  change Near _ _ a ∨ Near _ _ (512-a) at h
  rw [p0,q0] at h
  rcases h with h|h
  · exact Or.inl (sum_relation (lift_near h) (anchor_units n _).1)
  · right
    have eq := sum_relation (lift_near h) (anchor_units n _).2
    let R:=a^127*(a^2+p*q)
    change p+q+R≡0 [MOD 512]
    apply Int.natCast_modEq_iff.mp
    have b : (((512-a:ℕ):ℤ)) ≡ -(a:ℤ) [ZMOD 512] := by
      rw [Nat.cast_sub (anchor_sign n _),Int.modEq_iff_dvd]
      exact ⟨-1,by norm_num; ring⟩
    have e := (b.pow 127).mul ((b.pow 2).add_right ((p:ℤ)*q))
    rw [show (-(a:ℤ))^127= -((a:ℤ)^127) from (show Odd 127 by decide).neg_pow _,
        neg_sq,neg_mul] at e
    have z := Int.natCast_modEq_iff.mpr eq
    push_cast at z ⊢
    dsimp only [R]
    push_cast
    have last := (z.trans e).add_right ((a:ℤ)^127*((a:ℤ)^2+(p:ℤ)*q))
    simpa only [neg_add_cancel] using last

/-- The low-digit pattern encoded in a small integer. -/
noncomputable def unpack (x : ℕ) : Pattern 7 :=
  (fun r => ⟨digit x (2*r.val),Nat.mod_lt _ (by decide)⟩,
   fun r => ⟨digit x (2*r.val+1),Nat.mod_lt _ (by decide)⟩)

noncomputable def patterns (n : Fin 8) : Finset (Pattern 7) := Finset.univ.image (fun k => unpack (menu n k))

/-- A 221-bit high part and one of eight patterns give capacity 224 bits
per specified product remainder. The eligibility of an actual word is
supplied separately by the arithmetic of its two characters. -/
theorem capacity (n : Fin 8) :
    Fintype.card {w : PairedGridEncoding.Word // pattern (le_refl 7) w∈patterns n} ≤ 2^224 := by
  have bound : (patterns n).card≤8 := (Finset.card_image_le).trans_eq (by simp)
  exact (menu_bound (le_refl 7) _).trans (by rw [remaining.2]; omega)

/-- The possible fourteen-bit integers in a prescribed common prime class. -/
noncomputable def sector (a : ℕ) : Finset ℕ :=
  ((Finset.univ : Finset (Fin 8 × Fin 32)).filter
    (fun j => representative j.2%8=a)).image (fun j => observed j.1 j.2)

noncomputable def allCodes : Finset ℕ := (Finset.univ : Finset (Fin 8 × Fin 32)).image (fun j => observed j.1 j.2)

theorem sector_mem (n : Fin 8) (i : Fin 32) :
    menu n (residueLabel n i) ∈ sector (representative i%8) := by
  rw [residueLabel,recover_table]
  exact Finset.mem_image.mpr ⟨(n,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩

/-- Without the public product remainder there are 54 patterns in total.
Classes 1 and 7 allow 22 each; classes 3 and 5 allow 32 each. -/
theorem sector_sizes : allCodes.card=54 ∧ (sector 1).card=22 ∧
    (sector 3).card=32 ∧ (sector 5).card=32 ∧ (sector 7).card=22 := by decide +kernel

end PrimeFactors.PrimeGridSignatureClasses
