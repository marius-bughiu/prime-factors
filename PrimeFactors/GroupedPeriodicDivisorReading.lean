import PrimeFactors.WeightedDivisorResidueCode
import PrimeFactors.WedgeCharacterRuns
import PrimeFactors.GroupedPrefixTrace

/-! # Affine floor sums for an eight-periodic divisor prefix

A complete constant-level run contributes two affine floor sums for each
nonzero residue weight. The first selects every eighth coordinate. The
second counts the positive coordinates in the same residue up to its
quotient. Their sum over all short hyperbola rows includes the overlap
square, which is removed once at the end. -/

namespace PrimeFactors.GroupedPeriodicDivisorReading

open Finset WeightedDivisorResidueCode GroupedPrefixTrace
open private PrimeFactors.WedgeCharacterRuns.floorTotal PrimeFactors.WedgeCharacterRuns.floorTotal_eq
  from PrimeFactors.WedgeCharacterRuns
open private PrimeFactors.WeightedDivisorResidueCode.long_columns from PrimeFactors.WeightedDivisorResidueCode

/-- The contribution of one residue to a short row, before removing the
overlap square. The offset counts positive representatives, including
the first positive multiple of eight when the residue is zero. -/
def basis (x y r : ℕ) : ℤ :=
  (if x%8=r then (y:ℤ) else 0) + ((y:ℤ)+(8-r)%8)/8

private def offset (left r : ℕ) := (r+8-left%8)%8

/-- The two floor sums for an arbitrary residue modulo eight. -/
def component (left n : ℕ) (a b : ℤ) (q r : ℕ) : ℤ :=
  let o := offset left r
  PrimeFactors.WedgeCharacterRuns.floorTotal ((n+7-o)/8) (8*a) (b+a*o) q +
    PrimeFactors.WedgeCharacterRuns.floorTotal n a (b+((8-r)%8:ℕ)*q) (8*q)

private theorem lane (left n : ℕ) (a b : ℤ) (q r : ℕ) (rr : r<8) :
    (∑ i∈range n,if (left+i)%8=r then (a*i+b)/q else 0) =
    PrimeFactors.WedgeCharacterRuns.floorTotal ((n+7-offset left r)/8) (8*a) (b+a*offset left r) q := by
  let o := offset left r
  have small : o<8 := Nat.mod_lt _ (by decide)
  have equiv (i : ℕ) : (left+i)%8=r ↔ i%8=o := by unfold o offset; omega
  have indices : (range n).filter (fun i => (left+i)%8=r) =
      (range ((n+7-o)/8)).image (fun j => o+8*j) := by
    ext i
    simp only [mem_filter,mem_range,mem_image,equiv]
    constructor
    · rintro ⟨inside,res⟩
      exact ⟨i/8,by omega,by omega⟩
    · rintro ⟨j,inside,rfl⟩
      omega
  rw [←sum_filter,indices,sum_image (by intro x _ y _ eq; omega),PrimeFactors.WedgeCharacterRuns.floorTotal_eq]
  apply sum_congr rfl
  intro i _
  push_cast
  congr 1
  dsimp only [o]
  ring

private theorem shifted (v z : ℤ) {q : ℕ} (pos : 0<q) :
    (v/q+z)/8=(v+z*q)/(8*q) := by
  rw [mul_comm (8:ℤ),←Int.ediv_ediv_eq_ediv_mul _ (Int.natCast_nonneg q),
    Int.add_mul_ediv_right _ _ (by exact_mod_cast pos.ne')]

/-- On an affine-floor run, one call per nonzero coefficient sums the
corresponding indicator weight exactly. -/
theorem component_correct {D left n q : ℕ} (a b : ℤ) (pos : 0<q)
    (heights : ∀ i<n, (D/(left+i):ℕ)=(a*i+b)/q) {r : ℕ} (rr : r<8) :
    (∑ i∈range n,basis (left+i) (D/(left+i)) r) = component left n a b q r := by
  let z : ℕ := (8-r)%8
  have each (i : ℕ) (hi : i∈range n) :
      basis (left+i) (D/(left+i)) r =
      (if (left+i)%8=r then (a*i+b)/q else 0) + (a*i+(b+z*q))/(8*q) := by
    change (if _ then ((D/(left+i):ℕ):ℤ) else 0) + (((D/(left+i):ℕ):ℤ) + _) / 8 = _
    rw [heights i (mem_range.mp hi)]
    congr 1
    convert shifted (a*i+b) z pos using 1 <;> dsimp only [z]
    all_goals first | rfl | simp only [add_assoc] | omega
  rw [sum_congr rfl each,sum_add_distrib,lane _ _ _ _ _ _ rr,component,
    PrimeFactors.WedgeCharacterRuns.floorTotal_eq n]
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  rfl

def rawRow (D x : ℕ) : ℤ :=
  (weight (x%8):ℤ)*(D/x:ℕ)+(axis (D/x):ℕ)

private theorem basis_split (D x : ℕ) :
    rawRow D x=basis x (D/x) 3+2*basis x (D/x) 5+4*basis x (D/x) 7 := by
  let y := D/x
  change (weight (x%8):ℤ)*(y:ℤ)+(axis y:ℕ)=_
  simp only [rawRow,basis,axis,weight,weights,Nat.cast_add,Nat.cast_mul,Int.natCast_ediv,
    Nat.cast_ofNat,Nat.cast_one]
  generalize h : x%8 = k
  have k8 : k<8 := h ▸ Nat.mod_lt _ (by decide)
  interval_cases k <;> norm_num <;> dsimp only [y] <;> simp only [Int.natCast_ediv] <;> ring

/-- The weights 1,2,4 on 3,5,7 need six scalar floor totals. -/
def runValue (left n : ℕ) (a b : ℤ) (q : ℕ) :=
  component left n a b q 3 + 2*component left n a b q 5 + 4*component left n a b q 7

theorem run_correct {D left n q : ℕ} (a b : ℤ) (pos : 0<q)
    (heights : ∀ i<n, (D/(left+i):ℕ)=(a*i+b)/q) :
    (∑ i∈range n,rawRow D (left+i))=runValue left n a b q := by
  simp only [basis_split,sum_add_distrib,←mul_sum,runValue,
    component_correct a b pos heights (by decide : 3<8),
    component_correct a b pos heights (by decide : 5<8),
    component_correct a b pos heights (by decide : 7<8)]

/-- Euclidean states of the two affine floor evaluations for one residue. -/
def componentLevels (left n : ℕ) (a b : ℤ) (q r : ℕ) : ℕ :=
  let o := offset left r
  ReciprocalFloorMoments.levels ((n+7-o)/8) (8*a) (b+a*o) q +
    ReciprocalFloorMoments.levels n a (b+((8-r)%8:ℕ)*q) (8*q)

/-- With 8q below 2^bits the six recurrences use at most six times
(2 bits + 1) states, independently of the number of rows in the run. -/
theorem six_levels (left n : ℕ) (a b : ℤ) {q bits : ℕ} (width : 8*q<2^bits) :
    componentLevels left n a b q 3 + componentLevels left n a b q 5 +
    componentLevels left n a b q 7 ≤ 6*(2*bits+1) := by
  have small : q<2^bits := by omega
  have per (r : ℕ) : componentLevels left n a b q r≤2*(2*bits+1) := by
    unfold componentLevels
    apply (Nat.add_le_add (ReciprocalFloorMoments.levels_bits _ _ _ small)
      (ReciprocalFloorMoments.levels_bits _ _ _ width)).trans
    omega
  have := per 3
  have := per 5
  have := per 7
  omega

/-- A finite run certificate replaces the universal height hypothesis. -/
theorem certified_run {D left n p q K : ℕ} (qp : 0<q)
    (pass : GroupedPrefixCertificate.checkRun D p q K left n=true) :
    (∑ i∈range n,rawRow D (left+i))=runValue left n (-(p:ℤ)) ((K:ℤ)-p*left) q := by
  have pos : 0<p ∧ 0<left ∧ 0<n := by
    by_contra bad; simp [GroupedPrefixCertificate.checkRun,bad] at pass
  have levels := (GroupedPrefixCertificate.checkRun_iff pos.1 pos.2.1 pos.2.2).mp pass
  apply run_correct _ _ qp
  intro i hi
  have level := levels i hi
  have cap : p*(left+i)≤K := level ▸ Nat.le_add_right ..
  have h := congrArg (fun x : ℕ => (x:ℤ)) (ReciprocalPrefixBlocks.quotient qp level)
  simp only [Int.natCast_ediv,Nat.cast_sub cap,Nat.cast_mul,Nat.cast_add] at h
  rw [Int.natCast_ediv,Nat.cast_add,h]
  congr 1
  ring

/-- Negative correction for the square of side floor(√D), common to all
partitions. It is applied once per complete prefix. -/
theorem prefix_rows (D : ℕ) :
    (prefixValue D:ℤ)=(∑ x∈Ioc 0 D.sqrt,rawRow D x)-(D.sqrt:ℤ)*(axis D.sqrt:ℕ) := by
  have split := sum_Ioc_consecutive (fun x => weight (x%8)*(D/x)) (Nat.zero_le _) (Nat.sqrt_le_self D)
  have form := columns D
  rw [←split,PrimeFactors.WeightedDivisorResidueCode.long_columns] at form
  have cast := congrArg (fun t : ℕ => (t:ℤ)) form
  push_cast at cast
  rw [cast]
  simp only [rawRow,sum_add_distrib]
  have each (x : ℕ) (hx : x∈Ioc 0 D.sqrt) :
      ((axis (D/x)-axis D.sqrt:ℕ):ℤ)=(axis (D/x):ℤ)-(axis D.sqrt:ℤ) := by
    have fit := mem_Ioc.mp hx
    have upper : D.sqrt≤D/x := (Nat.le_div_iff_mul_le fit.1).mpr
      ((Nat.mul_le_mul_left _ fit.2).trans (Nat.sqrt_le D))
    apply Nat.cast_sub
    unfold axis
    gcongr
  rw [sum_congr rfl each,sum_sub_distrib,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
  simp only [Int.natCast_ediv]
  ring

private def scalarRows (D left : ℕ) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | n+1, acc => scalarRows D left n (acc+rawRow D (left+n))

private theorem scalar_rows (D left n : ℕ) (acc : ℤ) :
    scalarRows D left n acc=acc+∑ i∈range n,rawRow D (left+i) := by
  induction n generalizing acc with
  | zero => simp [scalarRows]
  | succ n ih => rw [scalarRows,ih,sum_range_succ]; abel

/-- A directly summed short segment or a checked affine run. -/
def subtotal (D cap : ℕ) (s : Segment) : Option ℤ :=
  match s.method with
  | .scalar => if s.length≤cap then some (scalarRows D s.left s.length 0) else none
  | .run p q K => if 0<q ∧ GroupedPrefixCertificate.checkRun D p q K s.left s.length then
      some (runValue s.left s.length (-(p:ℤ)) ((K:ℤ)-p*s.left) q) else none

private theorem subtotal_eq {D cap : ℕ} {s : Segment} {v : ℤ} (ok : subtotal D cap s=some v) :
    v=∑ x∈Ico s.left (s.left+s.length), rawRow D x := by
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  rcases s with ⟨left,n,method⟩
  cases method with
  | scalar => simp only [subtotal] at ok; split at ok <;> simp_all [scalar_rows]
  | run p q K =>
    simp only [subtotal] at ok
    split at ok
    · rename_i h
      exact (Option.some.inj ok).symm.trans (certified_run h.1 h.2).symm
    · contradiction

/-- Stream consecutive nonempty records from the current coordinate through
the square-root endpoint, subtracting the square overlap at completion. -/
def replay (D cap : ℕ) : ℕ → List Segment → Option ℤ
  | x, [] => if x=D.sqrt+1 then some (-((D.sqrt:ℤ)*(axis D.sqrt:ℕ))) else none
  | x, s::ss => if s.left=x ∧ 0<s.length ∧ x+s.length≤D.sqrt+1 then
      (subtotal D cap s).bind fun v => (replay D cap (x+s.length) ss).map (v+·)
    else none

private theorem replay_eq {D cap x : ℕ} {ss : List Segment} {v : ℤ} (ok : replay D cap x ss=some v) :
    v=(∑ z∈Ico x (D.sqrt+1),rawRow D z)-(D.sqrt:ℤ)*(axis D.sqrt:ℕ) := by
  induction ss generalizing x v with
  | nil =>
    rw [replay] at ok
    split at ok <;> simp_all
  | cons s ss ih =>
    rw [replay] at ok
    split at ok
    · rename_i h
      obtain ⟨rfl,_,endBound⟩ := h
      cases hs : subtotal D cap s with
      | none => simp [hs] at ok
      | some u =>
        cases ht : replay D cap (s.left+s.length) ss with
        | none => simp [hs,ht] at ok
        | some z =>
          simp [hs,ht] at ok
          rw [←ok,subtotal_eq hs,ih ht,←sum_Ico_consecutive (rawRow D) (Nat.le_add_right ..) endBound]
          ring
    · contradiction

/-- Every accepted complete trace gives the true weighted divisor prefix. -/
theorem replay_prefix {D cap : ℕ} {ss : List Segment} {v : ℤ} (ok : replay D cap 1 ss=some v) :
    v=prefixValue D := by
  have s : Ico 1 (D.sqrt+1)=Ioc 0 D.sqrt := by ext i; simp only [mem_Ioc,mem_Ico]; omega
  rw [replay_eq ok,s,←prefix_rows]

/-- The same 32 row coordinates as the measured circle control carry a
different divisor weight. The three doubled-side contributions give their
integer subtotal independently of the Python evaluator. -/
theorem worked_run :
    runValue 330304 32 (-131) (86544053-131*330304) 13=186402583 := by
  have pass := WedgeCharacterRuns.example_run.1
  have eq := certified_run (by decide : 0<13) pass
  have sum : (∑ i∈range 32,rawRow 1099511627759 (330304+i))=186402583 := by
    simp only [rawRow,axis,weight,weights]
    decide +kernel
  exact eq.symm.trans sum

/-- Adjacent accepted traces give the unordered factor-ending code. -/
theorem decode_traces {p q cap : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : Odd p) (qo : Odd q) {before after : List Segment} {v w : ℤ}
    (prev : replay (p*q-1) cap 1 before=some v) (next : replay (p*q) cap 1 after=some w) :
    decode ((p*q)%8) (prefixCode (p*q) v.toNat w.toNat) =
      some (min (p%8) (q%8),max (p%8) (q%8)) := by
  rw [replay_prefix prev,replay_prefix next,Int.toNat_natCast,Int.toNat_natCast]
  exact decode_prefix pp qp ne po qo

end PrimeFactors.GroupedPeriodicDivisorReading
