import PrimeFactors.PrimeProductGridDigits
import PrimeFactors.DyadicParityLaneCollapse
import PrimeFactors.SixReadingSumPopulation
import PrimeFactors.ShorterJacobiPrefixCollision

/-! Direct Jacobi prefix parity queries for the unordered prime-sum residue
{S, −S} modulo 512. Each query has an odd numerator up to 31 over 64. -/

namespace PrimeFactors.RawPrefixSumSampling

open Finset PrimeGridSignatureClasses SixReadingSumPopulation
open private PrimeFactors.PrimeProductGridDigits.prefix_bit from PrimeFactors.PrimeProductGridDigits
open private PrimeFactors.SixReadingSumPopulation.choose_sum PrimeFactors.SixReadingSumPopulation.quick_sum
  from PrimeFactors.SixReadingSumPopulation

noncomputable section

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

noncomputable def panel (n : Fin 64) : Fin 8 := ⟨n.val%8,Nat.mod_lt _ (by decide)⟩
noncomputable def numerator (j : Fin 16) := 2*j.val+1
noncomputable def entry (m : ℕ) (j : Fin 16) := m.testBit j.val

/-- Nine possible full sixteen-site answers, encoded from the smallest numerator up. -/
noncomputable def words : Fin 8 → Fin 9 → ℕ :=
  ![![0, 255, 14902, 37795, 45348, 56178, 63072, 63888, 65535],
    ![0, 3221, 10103, 14448, 24739, 43400, 51087, 51603, 55302],
    ![0, 11334, 23668, 26316, 33903, 39219, 43605, 51297, 62970],
    ![0, 3178, 21206, 27189, 36947, 38136, 44329, 50787, 55626],
    ![0, 16371, 18747, 21845, 36763, 43690, 53244, 55793, 56466],
    ![0, 869, 3501, 13932, 23369, 33756, 37036, 42166, 62979],
    ![0, 17292, 21930, 25704, 26068, 26163, 32268, 39372, 64245],
    ![0, 922, 6345, 14748, 15903, 24668, 30578, 43652, 49632]]

/-- Identify words that determine the same opposite pair of sums. -/
noncomputable def tag : Fin 8 → Fin 9 → Fin 7 :=
  ![![0, 5, 6, 2, 1, 4, 3, 3, 0],
    ![0, 5, 4, 1, 3, 2, 1, 6, 2],
    ![0, 2, 6, 4, 5, 4, 0, 1, 3],
    ![0, 4, 2, 5, 6, 1, 2, 3, 1],
    ![0, 3, 6, 5, 4, 5, 3, 2, 1],
    ![0, 3, 2, 4, 5, 2, 6, 5, 1],
    ![0, 5, 0, 4, 6, 2, 1, 2, 3],
    ![0, 5, 1, 6, 4, 3, 2, 1, 4]]

/-- The word attained at one of the 32 odd first-factor residues modulo 64. -/
noncomputable def wordAt : Fin 8 → Fin 32 → Fin 9 :=
  ![![0, 4, 3, 7, 7, 5, 3, 1, 1, 2, 4, 6, 6, 2, 5, 8, 8, 5, 2, 6, 6, 4, 2, 1, 1, 3, 5, 7, 7, 3, 4, 0],
    ![0, 3, 5, 4, 0, 5, 2, 1, 4, 2, 8, 7, 1, 8, 6, 7, 7, 6, 8, 1, 7, 8, 2, 4, 1, 2, 5, 0, 4, 5, 3, 0],
    ![0, 7, 1, 8, 5, 4, 2, 6, 0, 4, 2, 3, 8, 7, 1, 6, 6, 1, 7, 8, 3, 2, 4, 0, 6, 2, 4, 5, 8, 1, 7, 0],
    ![0, 8, 2, 7, 1, 3, 8, 4, 1, 5, 3, 4, 0, 6, 5, 7, 7, 5, 6, 0, 4, 3, 5, 1, 4, 8, 3, 1, 7, 2, 8, 0],
    ![0, 8, 7, 6, 1, 8, 4, 3, 5, 7, 2, 6, 1, 4, 2, 0, 0, 2, 4, 1, 6, 2, 7, 5, 3, 4, 8, 1, 6, 7, 8, 0],
    ![0, 8, 2, 1, 3, 5, 7, 1, 6, 4, 2, 0, 6, 5, 8, 3, 3, 8, 5, 6, 0, 2, 4, 6, 1, 7, 5, 3, 1, 2, 8, 0],
    ![0, 6, 6, 7, 8, 3, 3, 0, 2, 1, 1, 8, 5, 4, 4, 2, 2, 4, 4, 5, 8, 1, 1, 2, 0, 3, 3, 8, 7, 6, 6, 0],
    ![0, 7, 6, 0, 5, 4, 2, 5, 1, 7, 8, 1, 3, 6, 2, 3, 3, 2, 6, 3, 1, 8, 7, 1, 5, 2, 4, 5, 0, 6, 7, 0]]

private noncomputable def reference : Fin 8 → Fin 7 → Fin 32 :=
  ![![0, 1, 2, 3, 5, 7, 9],
    ![0, 1, 2, 3, 6, 7, 11],
    ![0, 1, 2, 3, 4, 5, 6],
    ![0, 1, 2, 3, 4, 5, 7],
    ![0, 1, 2, 3, 6, 7, 10],
    ![0, 1, 2, 3, 4, 6, 8],
    ![0, 1, 3, 4, 5, 9, 13],
    ![0, 1, 2, 4, 5, 8, 12]]

/-- Difference masks for genuinely distinct outcomes. Smaller masks come first
to reduce the number of branches in the verified covering test. -/
private noncomputable def differences : Fin 8 → List ℕ :=
  ![[8839, 8930, 9357, 11538, 18244, 18612, 18641, 35602, 45348, 57668, 255, 1647, 2463, 14902, 15049, 26051, 27187, 27222, 27740, 37724, 37795, 43413, 50086, 50633, 52310, 63072, 63888, 65280, 45531, 56205],
    [3221, 3612, 4501, 14448, 24603, 24739, 43312, 43400, 50438, 55302, 7943, 8073, 11234, 13541, 18388, 22739, 27702, 28167, 37368, 42269, 42796, 47269, 51499, 51603, 51994, 54419, 57462, 57592, 10103, 61156],
    [11334, 19082, 19470, 20818, 25140, 28722, 34323, 37909, 43049, 51297, 7516, 11834, 13158, 15032, 23668, 26316, 27849, 29077, 33903, 37686, 39219, 43406, 50503, 52377, 55323, 58019, 58407, 63009, 15771, 55740],
    [1195, 3178, 18713, 22064, 36947, 39058, 41283, 49797, 51721, 54560, 7977, 14563, 14801, 21147, 21206, 27189, 27466, 29795, 35740, 38069, 38136, 39993, 44118, 44329, 50734, 50787, 50972, 55626, 26207, 64102],
    [1379, 5645, 9521, 16487, 21257, 36004, 37066, 45160, 50848, 58882, 4974, 7278, 18747, 21845, 22122, 25942, 27302, 30264, 30408, 34503, 35271, 38233, 38313, 39593, 43690, 56466, 58209, 58257, 36763, 55793],
    [869, 3784, 4976, 13338, 13577, 22572, 32953, 37036, 40193, 42688, 3501, 10090, 13932, 15297, 21173, 22244, 23369, 27941, 33756, 37594, 37833, 42166, 43291, 44362, 46512, 49263, 55445, 62979, 26287, 62822],
    [444, 603, 5670, 6756, 9816, 12738, 15744, 17292, 25704, 55872, 999, 6207, 7128, 10212, 11174, 12414, 13209, 25401, 26068, 26163, 32268, 34041, 39372, 40134, 40737, 52326, 59328, 64536, 40605, 47481],
    [922, 1923, 6345, 8533, 14854, 22976, 24668, 37656, 43652, 49632, 5934, 6995, 9942, 14748, 15749, 18797, 24131, 25542, 27492, 29928, 30869, 38043, 41404, 43294, 46738, 49786, 51928, 55593, 20206, 30578]]

private noncomputable def collision : Fin 8 → Fin 32 × Fin 32 :=
  ![(7, 15), (0, 1), (6, 11), (1, 4), (6, 10), (4, 8), (1, 9), (4, 12)]

noncomputable def last : Fin 8 → ℕ := ![17,9,7,11,11,13,15,13]
noncomputable def selected : Fin 8 → Fin 4 → Fin 16 :=
  ![![0, 2, 5, 8],
    ![1, 2, 3, 4],
    ![0, 1, 2, 3],
    ![0, 1, 2, 5],
    ![0, 1, 3, 5],
    ![0, 1, 5, 6],
    ![3, 5, 6, 7],
    ![0, 2, 4, 6]]

noncomputable def fixed : Fin 6 → Fin 16 := ![1,2,3,5,6,8]

private theorem rows_exact : ∀ (n : Fin 8) (i : Fin 32) (j : Fin 16),
    entry (words n (wordAt n i)) j =
      decide (DyadicParityLaneCollapse.threeFloors 64 (representative i) (partner n i)
        (numerator j)%2=1) := by decide +kernel

noncomputable def outcome (n : Fin 64) (i : Fin 32) := opposite (sumAt n i)
noncomputable def answer (n : Fin 64) (k : Fin 7) := outcome n (reference (panel n) k)

private theorem class_exact : ∀ (n : Fin 64) (i : Fin 32),
    outcome n i=answer n (tag (panel n) (wordAt (panel n) i)) := by
  unfold answer outcome
  simp_rw [PrimeFactors.SixReadingSumPopulation.quick_sum]
  decide +kernel

private theorem classes_distinct : ∀ (n : Fin 64) (a b : Fin 7),
    answer n a=answer n b → a=b := by
  unfold answer outcome
  simp_rw [PrimeFactors.SixReadingSumPopulation.quick_sum]
  decide +kernel

private theorem panel_correct : ∀ (n : Fin 8) (a b : Fin 9),
    (∀ u : Fin 4, entry (words n a) (selected n u)=entry (words n b) (selected n u)) →
      tag n a=tag n b := by decide +kernel

private theorem fixed_correct : ∀ (n : Fin 8) (a b : Fin 9),
    (∀ u : Fin 6, entry (words n a) (fixed u)=entry (words n b) (fixed u)) →
      tag n a=tag n b := by decide +kernel

/-- All earlier odd numerators at once leave two different sum classes, for
every one of the 64 public remainders. -/
theorem earlier_collision (n : Fin 64) :
    ∃ i i' : Fin 32, outcome n i ≠ outcome n i' ∧
      ∀ j : Fin 16, numerator j<last (panel n) →
        entry (words (panel n) (wordAt (panel n) i)) j =
          entry (words (panel n) (wordAt (panel n) i')) j := by
  have found : ∀ m : Fin 8, let (i,i'):=collision m
      tag m (wordAt m i)≠tag m (wordAt m i') ∧
      ∀ j : Fin 16, numerator j<last m →
        entry (words m (wordAt m i)) j=entry (words m (wordAt m i')) j := by decide +kernel
  have cc := found (panel n)
  refine ⟨(collision (panel n)).1,(collision (panel n)).2,?_,cc.2⟩
  rw [class_exact,class_exact]
  exact fun eq => cc.1 (classes_distinct n _ _ eq)

/-- The bit read from the actual ordered Jacobi prefix. -/
noncomputable def measured (N : ℕ) (j : Fin 16) : Bool :=
  decide (OrderedDyadicMomentReadings.orderedPrefix N 64 (numerator j)%2=1)

private theorem panel_factor {p q : ℕ} (n : Fin 64) (pp : p.Prime) (qp : q.Prime)
    (diff : p≠q) (po : Odd p) (qo : Odd q) (prod : p*q≡product n [MOD 512]) (j : Fin 16) :
    measured (p*q) j = entry (words (panel n) (wordAt (panel n) (slot p))) j := by
  have h64 := prod.of_dvd (by decide : 64∣512)
  change p*q%64=(1+8*n.val)%64 at h64
  have one : p*q%8=1 := by omega
  obtain ⟨m,i,eq,pr,qr⟩ := index po one
  have meq : m=panel n := by
    apply Fin.ext
    change m.val=n.val%8
    have := m.isLt
    omega
  have ieq : i=slot p := by
    apply Fin.ext
    change i.val=p%64/2
    unfold representative at pr
    omega
  subst m
  subst i
  have raw := PrimeFactors.PrimeProductGridDigits.prefix_bit pp qp diff (po.mul qo)
    (i:=numerator j) (U:=64) ⟨j.val, by unfold numerator; omega⟩ (by decide)
    (by have := j.isLt; unfold numerator; omega)
  have red := DyadicParityLaneCollapse.reduce_factors (L:=64) (by decide) (by decide) po qo (numerator j)
  change (OrderedDyadicMomentReadings.orderedPrefix (p*q) 64 (numerator j))%2 =
    (DyadicParityLaneCollapse.threeFloors 64 p q (numerator j):ℤ)%2 at raw
  change DyadicParityLaneCollapse.threeFloors 64 p q (numerator j)%2 =
    DyadicParityLaneCollapse.threeFloors 64 (p%64) (q%64) (numerator j)%2 at red
  rw [rows_exact,pr,qr]
  unfold measured
  rw [raw]
  change decide (((DyadicParityLaneCollapse.threeFloors 64 p q (numerator j)%2:ℕ):ℤ)=1) = _
  rw [red]
  exact decide_eq_decide.mpr Int.natCast_inj

/-- Four preselected bits based on N%64, or six sites chosen once for all
products, determine the opposite pair of prime-sum residues at fixed N%512. -/
theorem recover {p q : ℕ} (n : Fin 64) (pp : p.Prime) (qp : q.Prime) (diff : p≠q)
    (po : Odd p) (qo : Odd q) (prod : p*q≡product n [MOD 512]) (i : Fin 32)
    (agree : (∀ u, measured (p*q) (selected (panel n) u)=
      entry (words (panel n) (wordAt (panel n) i)) (selected (panel n) u)) ∨
      (∀ u, measured (p*q) (fixed u)=entry (words (panel n) (wordAt (panel n) i)) (fixed u))) :
    opposite ((p+q)%512)=outcome n i := by
  rw [PrimeFactors.SixReadingSumPopulation.choose_sum n prod]
  change outcome n (slot p)=outcome n i
  rw [class_exact,class_exact]
  apply congrArg (answer n)
  simp only [panel_factor n pp qp diff po qo prod] at agree
  exact agree.elim (panel_correct _ _ _) (fixed_correct _ _ _)

private noncomputable def Covered (M : Finset (Fin 16)) (d : ℕ) := ∃ j∈M, entry d j=true

/-- Every difference used for a lower bound corresponds to two full words
with distinct unordered prime sums. -/
private theorem genuine : ∀ (n : Fin 8), (differences n).all (fun d =>
    decide (∃ a b : Fin 9, tag n a≠tag n b ∧ words n a ^^^ words n b=d))=true := by decide +kernel

private theorem appears : ∀ (n : Fin 8) (a : Fin 9), ∃ i : Fin 32,wordAt n i=a := by decide +kernel

noncomputable def Separates (n : Fin 64) (M : Finset (Fin 16)) : Prop :=
  ∀ i j : Fin 32, (∀ x∈M,entry (words (panel n) (wordAt (panel n) i)) x =
    entry (words (panel n) (wordAt (panel n) j)) x) → outcome n i=outcome n j

private theorem covers {n : Fin 64} {M : Finset (Fin 16)} (seps : Separates n M)
    {d : ℕ} (mem : d∈differences (panel n)) : Covered M d := by
  obtain ⟨a,b,different,rfl⟩ := of_decide_eq_true (List.all_eq_true.mp (genuine (panel n)) d mem)
  obtain ⟨i,hi⟩ := appears (panel n) a
  obtain ⟨j,hj⟩ := appears (panel n) b
  by_contra h
  have pair := seps i j (by
    intro k hk
    rw [hi,hj]
    by_contra neq
    have bit : entry (words (panel n) a ^^^ words (panel n) b) k=true := by
      change ((words (panel n) a ^^^ words (panel n) b).testBit k.val)=true
      rw [Nat.testBit_xor]
      change (entry (words (panel n) a) k ^^ entry (words (panel n) b) k)=true
      cases ha : entry (words (panel n) a) k <;> cases hb : entry (words (panel n) b) k <;> simp_all
    exact h ⟨k,hk,bit⟩)
  rw [class_exact,class_exact,hi,hj] at pair
  exact different (classes_distinct n _ _ pair)

private noncomputable def impossible : ℕ → List ℕ → Bool
  | _, [] => false
  | 0, _::_ => true
  | t+1, d::D => (List.finRange 16).all fun j =>
      !(entry d j) || impossible t (D.filter fun e => !(entry e j))

private theorem impossible_sound {t : ℕ} {D : List ℕ} (check : impossible t D=true)
    (M : Finset (Fin 16)) (size : M.card≤t) (cover : ∀ d∈D,Covered M d) : False := by
  induction t generalizing M D with
  | zero =>
    cases D with
    | nil => simp [impossible] at check
    | cons d D =>
      obtain ⟨j,hj,_⟩ := cover d (by simp)
      have empty := card_eq_zero.mp (by omega : M.card=0)
      simp [empty] at hj
  | succ t ih =>
    cases D with
    | nil => simp [impossible] at check
    | cons d D =>
      obtain ⟨j,hj,hit⟩ := cover d (by simp)
      have child := List.all_eq_true.mp check j (List.mem_finRange j)
      simp only [hit,Bool.not_true,Bool.false_or] at child
      apply ih child (M.erase j) (by rw [card_erase_of_mem hj]; omega)
      intro e he
      obtain ⟨mem,clear⟩ := List.mem_filter.mp he
      obtain ⟨k,hk,hits⟩ := cover e (List.mem_cons_of_mem _ mem)
      refine ⟨k,mem_erase.mpr ⟨?_,hk⟩,hits⟩
      intro eq
      subst k
      simp [hits] at clear

private theorem four_needed : ∀ n : Fin 8, impossible 3 (differences n)=true := by decide +kernel

theorem panel_minimum (n : Fin 64) {M : Finset (Fin 16)} (good : Separates n M) : 4≤M.card := by
  by_contra! small
  exact impossible_sound (four_needed (panel n)) M (by omega) (fun _ h => covers good h)

/-- A sufficient subset of the eight panels' differences for the uniform lower bound. -/
private noncomputable def combined : List ℕ := [444, 603, 922, 1379, 1923, 3178, 3612, 4501, 4976, 5645, 5670, 6345, 6756, 8533, 8839, 8930, 9357, 9521, 9816, 11334, 13338, 13577, 14854, 15744, 16487, 17292, 18244, 18641, 18713, 19082, 19470, 20818, 21257, 22064, 22572, 22976, 24668, 24739, 25140, 25704, 28722, 32953, 35602, 36004, 36947, 37036, 37066, 37909, 39058, 40193, 41283, 42688, 43049, 43312, 43400, 45348, 49797, 50438, 50848, 51297, 51721, 54560, 55872, 57668, 35271]

private theorem combined_genuine : combined.all
    (fun d => decide (∃ m : Fin 8,d∈differences m))=true := by decide +kernel

private theorem six_needed : impossible 5 combined=true := by decide +kernel

/-- A fixed choice that works for every public product needs six raw bits. -/
theorem fixed_minimum {M : Finset (Fin 16)} (good : ∀ n, Separates n M) : 6≤M.card := by
  by_contra! small
  apply impossible_sound six_needed M (by omega)
  intro d hd
  obtain ⟨m,hm⟩ := of_decide_eq_true (List.all_eq_true.mp combined_genuine d hd)
  let n : Fin 64:=m.castLE (by decide)
  have same : panel n=m := by apply Fin.ext; exact Nat.mod_eq_of_lt m.isLt
  exact covers (good n) (same ▸ hm)

/-- Both four- and six-site lists attain the stated cutoff at the applicable scope. -/
theorem endpoint_tables : (∀ n : Fin 8, (∀ u, numerator (selected n u)≤last n) ∧
    ∃ u, numerator (selected n u)=last n) ∧
    (∀ u, numerator (fixed u)≤17) ∧ (∃ u,numerator (fixed u)=17) := by decide +kernel

/-- Breadth-first query ordering for a three-answer binary decision tree. -/
private noncomputable def queries : Fin 8 → Fin 7 → Fin 16 :=
  ![![2, 1, 0, 12, 0, 1, 8],
    ![4, 0, 1, 11, 2, 0, 2],
    ![1, 5, 0, 3, 0, 2, 2],
    ![0, 3, 1, 1, 12, 2, 4],
    ![5, 0, 6, 1, 1, 0, 9],
    ![3, 0, 7, 1, 1, 0, 8],
    ![6, 2, 3, 0, 7, 0, 2],
    ![7, 1, 4, 2, 0, 5, 1]]

private noncomputable def leaves : Fin 8 → Fin 8 → Fin 7 :=
  ![![0, 3, 4, 2, 1, 6, 5, 0],
    ![0, 2, 3, 1, 1, 5, 6, 4],
    ![0, 4, 6, 1, 3, 2, 4, 5],
    ![0, 2, 4, 1, 2, 5, 3, 6],
    ![0, 1, 5, 4, 5, 6, 2, 3],
    ![0, 5, 3, 1, 4, 5, 6, 2],
    ![0, 2, 1, 5, 6, 3, 4, 2],
    ![0, 3, 2, 4, 1, 4, 6, 5]]

/-- An adaptive decoder can ask for three raw parity bits when it knows the
public panel. Query order in this statement is unrestricted. -/
noncomputable def adaptiveTag (m : Fin 8) (readBit : Fin 16 → Bool) : Fin 7 :=
  let left := readBit (queries m 0)
  let mid := readBit (queries m (if left then 2 else 1))
  let bottom := readBit (queries m ⟨3+2*left.toNat+mid.toNat,
    by cases left <;> cases mid <;> decide⟩)
  leaves m ⟨4*left.toNat+2*mid.toNat+bottom.toNat,
    by cases left <;> cases mid <;> cases bottom <;> decide⟩

private theorem trees_correct : ∀ (m : Fin 8) (a : Fin 9),
    adaptiveTag m (entry (words m a))=tag m a := by decide +kernel

/-- The three-answer tree recovers the actual unsigned prime-sum residue. -/
theorem adaptive_recover {p q : ℕ} (n : Fin 64) (pp : p.Prime) (qp : q.Prime)
    (diff : p≠q) (po : Odd p) (qo : Odd q) (prod : p*q≡product n [MOD 512]) :
    opposite ((p+q)%512)=answer n (adaptiveTag (panel n) (measured (p*q))) := by
  rw [PrimeFactors.SixReadingSumPopulation.choose_sum n prod]
  change outcome n (slot p)=_
  rw [class_exact,funext (panel_factor n pp qp diff po qo prod),trees_correct]

/-- Every modular row occurs for genuine distinct primes above any given lower
bound. They need not have the same prescribed width. -/
theorem row_realized (n : Fin 64) (i : Fin 32) (B : ℕ) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ B<p ∧ p<q ∧ p*q≡product n [MOD 512] ∧
      (p+q)%512=sumAt n i ∧ opposite ((p+q)%512)=outcome n i ∧
      ∀ j, measured (p*q) j=entry (words (panel n) (wordAt (panel n) i)) j := by
  have one : product n%8=1 := by dsimp [product]; omega
  obtain ⟨X,pa⟩ := ShorterJacobiPrefixCollision.unbounded_supply (e:=9) one (max B 2)
    (representative i) ⟨i.val,rfl⟩
  obtain ⟨big,lt⟩ := X.member
  have pa64 : X.p%64=representative i%64 := pa.of_dvd (by decide : 64∣2^9)
  have small : representative i<64 := by have := i.isLt; dsimp [representative]; omega
  rw [Nat.mod_eq_of_lt small] at pa64
  have ix : slot X.p=i := by
    apply Fin.ext
    change X.p%64/2=i.val
    rw [pa64]
    dsimp [representative]
    omega
  have hp : Odd X.p := X.pp.odd_of_ne_two (by omega)
  have hq : Odd X.q := X.qp.odd_of_ne_two (by omega)
  have sum := PrimeFactors.SixReadingSumPopulation.choose_sum n X.prod
  rw [ix] at sum
  refine ⟨X.p,X.q,X.pp,X.qp,by omega,lt,X.prod,sum,congrArg opposite sum,?_⟩
  · intro j
    rw [panel_factor n X.pp X.qp X.ne hp hq X.prod,ix]

/-- Simultaneously negating the factor endings preserves the entire sixteen-bit
word and exchanges the two distinct prime-sum residues. -/
theorem opposite_ambiguity (n : Fin 64) (i : Fin 32) :
    ∃ k : Fin 32, wordAt (panel n) k=wordAt (panel n) i ∧
      sumAt n i+sumAt n k=512 ∧ sumAt n i≠sumAt n k := by
  let mirror (j : Fin 32) : Fin 32 := ⟨31-j.val,by omega⟩
  have same : ∀ (m : Fin 8) (j : Fin 32),wordAt m (mirror j)=wordAt m j := by decide +kernel
  have sums : ∀ (u : Fin 64) (j : Fin 32),
      sumAt u j+sumAt u (mirror j)=512 ∧ sumAt u j≠sumAt u (mirror j) := by
    simp_rw [PrimeFactors.SixReadingSumPopulation.quick_sum]
    decide +kernel
  exact ⟨mirror i,same _ _,sums _ _⟩

end
end PrimeFactors.RawPrefixSumSampling
