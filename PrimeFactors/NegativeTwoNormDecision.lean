import PrimeFactors.SingleSquareSumModSixteen
import PrimeFactors.ShortQuadraticRepresentatives
import Mathlib.Data.Nat.Squarefree

/-! # The classical norm form x²+2y² and the selected square decision

For squarefree n a representation yields a modular square root of −2.
Conversely, a modular root yields a short nonzero relation; its positive
norm is n or 2n. These statements concern a norm representation of the
public product. An explicit scan below records its per-coordinate cost.
Classical prime and composite norm criteria are discussed in
[Soundararajan’s Math 152 notes](https://math.stanford.edu/~ksound/Math152A10/Solution6.pdf).
-/

namespace PrimeFactors.NegativeTwoNormDecision

open Finset SingleSquareSumModSixteen

def Represented (n : ℕ) : Prop := ∃ a b : ℕ, n=a^2+2*b^2

private theorem reduce {n a b : ℕ} (np : 0<n) (pos : 0<a^2+2*b^2)
    (short : a^2+2*b^2<3*n) (dvd : n∣a^2+2*b^2) : Represented n := by
  obtain ⟨k,eq⟩ := dvd
  have low : 0<k := Nat.pos_of_mul_pos_left (eq ▸ pos)
  have high : k<3 := (Nat.mul_lt_mul_left np).mp (by omega)
  rcases (show k=1 ∨ k=2 by omega) with rfl|rfl
  · exact ⟨a,b,by simpa only [mul_one] using eq.symm⟩
  · have ev : 2∣a^2 := by omega
    obtain ⟨h,ha⟩ := Nat.prime_two.dvd_of_dvd_pow ev
    refine ⟨b,h,?_⟩
    rw [ha] at eq
    nlinarith only [eq]

private theorem from_short {n : ℕ} (np : 0<n) {r : ZMod n} (root : r^2= -2)
    {x y : ℤ} (nz : x≠0 ∨ y≠0) (xb : x.natAbs≤n.sqrt) (yb : y.natAbs≤n.sqrt)
    (rel : (x:ZMod n)=r*(y:ZMod n)) : Represented n := by
  by_cases eq : n.sqrt^2=n
  · exact ⟨n.sqrt,0,by simpa only [Nat.zero_pow (by decide : 0<2),mul_zero,add_zero] using eq.symm⟩
  have strict := lt_of_le_of_ne (Nat.sqrt_le' n) eq
  have xSq := (Nat.pow_le_pow_left xb 2).trans_lt strict
  have ySq := (Nat.pow_le_pow_left yb 2).trans_lt strict
  have div : (n:ℤ)∣x^2+2*y^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    push_cast
    rw [rel,mul_pow,root]
    ring
  have nat : n∣x.natAbs^2+2*y.natAbs^2 := by
    apply Int.natCast_dvd_natCast.mp
    push_cast
    simpa only [Int.natCast_natAbs,sq_abs] using div
  have pos : 0<x.natAbs^2+2*y.natAbs^2 := by
    rcases nz with h|h
    · have := pow_pos (Int.natAbs_pos.mpr h) 2
      omega
    · have := pow_pos (Int.natAbs_pos.mpr h) 2
      omega
  exact reduce np pos (by omega) nat

/-- The forward implication applies at every positive modulus, including
moduli with repeated prime factors. -/
theorem from_root {n : ℕ} (np : 0<n) (square : IsSquare (-2:ZMod n)) : Represented n := by
  obtain ⟨r,hr⟩ := square
  obtain ⟨x,y,nz,xb,yb,rel⟩ := ShortQuadraticRepresentatives.short_relation np r
  exact from_short np (by simpa only [pow_two] using hr.symm) nz xb yb rel

/-- The classical form represents exactly the squarefree moduli at which
−2 has a square root. The reverse implication uses an invertible denominator. -/
theorem square_iff {n : ℕ} (sf : Squarefree n) : IsSquare (-2:ZMod n) ↔ Represented n := by
  refine ⟨from_root (Nat.pos_of_ne_zero sf.ne_zero),?_⟩
  rintro ⟨a,b,eq⟩
  have norm : ((a:ℤ)^2-(-2:ℤ)*(b:ℤ)^2).natAbs=n := by
    have h : (a:ℤ)^2-(-2:ℤ)*(b:ℤ)^2=((a^2+2*b^2:ℕ):ℤ) := by push_cast; ring
    rw [h,Int.natAbs_natCast,←eq]
  simpa only [Int.cast_neg,Int.cast_ofNat] using (ShortQuadraticRepresentatives.of_norm sf norm).2

/-- Allowed positive a residues modulo eight when n is three modulo eight.
They are 1 and 7 if n is three modulo sixteen, and 3 and 5 otherwise. -/
def residue (n : ℕ) := if n%16=3 then 1 else 3

private theorem residue_table : ∀ x y : Fin 16, (x.val^2+2*y.val^2)%8=3 →
    x.val%8=residue (x.val^2+2*y.val^2) ∨ x.val%8=8-residue (x.val^2+2*y.val^2) := by
  decide +kernel

private theorem allowed {n a b : ℕ} (branch : n%8=3) (eq : n=a^2+2*b^2) :
    a%8=residue n ∨ a%8=8-residue n := by
  let x : Fin 16 := ⟨a%16,Nat.mod_lt _ (by decide)⟩
  let y : Fin 16 := ⟨b%16,Nat.mod_lt _ (by decide)⟩
  have ax : x.val≡a [MOD 16] := Nat.mod_modEq ..
  have by' : y.val≡b [MOD 16] := Nat.mod_modEq ..
  have congr := (ax.pow 2).add ((by'.pow 2).mul_left 2)
  rw [←eq] at congr
  have e : (x.val^2+2*y.val^2)%8=n%8 := congr.of_dvd (by decide)
  have tag : residue (x.val^2+2*y.val^2)=residue n := by unfold residue; rw [show _%16=n%16 from congr]
  have ans := residue_table x y (e.trans branch)
  simpa only [tag,show x.val%8=a%8 from ax.of_dvd (by decide)] using ans

/-- One integer-square check for each nonnegative a in the two residue
classes up to and including floor(sqrt(n)). Both residues are positive. -/
noncomputable def candidates (n : ℕ) : Finset ℕ :=
  (range (n.sqrt+1)).filter fun a => a%8=residue n ∨ a%8=8-residue n

/-- Test the remaining coordinate by one integer square root. -/
def check (n a : ℕ) : Bool :=
  let b := ((n-a^2)/2).sqrt
  decide (n=a^2+2*b^2)

/-- Test one residue class from its largest candidate down, stopping at a hit. -/
def run (n r : ℕ) : ℕ → Bool
  | 0 => false
  | k+1 => if check n (8*k+r) then true else run n r k

private theorem run_iff (n r k : ℕ) :
    run n r k=true ↔ ∃ j<k, check n (8*j+r)=true := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [run]
    split_ifs with hit
    · exact ⟨fun _ => ⟨k,by omega,hit⟩,fun _ => rfl⟩
    · rw [ih]
      constructor
      · rintro ⟨j,hj,eq⟩; exact ⟨j,by omega,eq⟩
      · rintro ⟨j,hj,eq⟩
        refine ⟨j,?_,eq⟩
        by_contra! over
        have same : j=k := by omega
        exact hit (same ▸ eq)

def scan (n : ℕ) : Bool :=
  let r := residue n
  let R := n.sqrt
  run n r ((R+8-r)/8) || run n (8-r) ((R+r)/8)

private theorem checked {n a : ℕ} :
    check n a=true ↔ ∃ b : ℕ, n=a^2+2*b^2 := by
  simp only [check,decide_eq_true_eq]
  constructor
  · intro eq; exact ⟨_,eq⟩
  · rintro ⟨b,eq⟩
    have div : (n-a^2)/2=b^2 := by omega
    rwa [div,Nat.sqrt_eq']

/-- On the selected branch the complete scan gives exactly the norm answer. -/
theorem scan_iff {n : ℕ} (branch : n%8=3) : scan n=true ↔ Represented n := by
  simp only [scan,Bool.or_eq_true,run_iff]
  have t : residue n=1 ∨ residue n=3 := by unfold residue; split <;> simp
  constructor
  · rintro (⟨j,upper,hit⟩ | ⟨j,upper,hit⟩)
    · exact ⟨_,checked.mp hit⟩
    · exact ⟨_,checked.mp hit⟩
  · rintro ⟨a,b,eq⟩
    have cap : a≤n.sqrt := Nat.le_sqrt'.mpr (by omega)
    have ok := (checked (a:=a)).mpr ⟨b,eq⟩
    rcases allowed branch eq with one|two
    · exact Or.inl ⟨a/8,by omega,by rwa [show 8*(a/8)+residue n=a by omega]⟩
    · exact Or.inr ⟨a/8,by omega,by rwa [show 8*(a/8)+(8-residue n)=a by omega]⟩

private theorem count_class (R r : ℕ) (small : r<8) :
    ((range (R+1)).filter fun a => a%8=r).card=(R+8-r)/8 := by
  let f (j : ℕ) := 8*j+r
  have eq : ((range (R+1)).filter fun a => a%8=r)=(range ((R+8-r)/8)).image f := by
    ext a
    simp only [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨hi,cl⟩
      exact ⟨a/8,by omega,by dsimp only [f]; omega⟩
    · rintro ⟨j,hi,rfl⟩
      dsimp only [f]
      omega
  have inj : Function.Injective f := by intro i j eq; dsimp only [f] at eq; omega
  rw [eq,card_image_of_injective _ inj,card_range]

/-- Exact number of square tests in an exhaustive pass (early success can
stop sooner). Counting includes the upper endpoint of each residue class. -/
theorem work (n : ℕ) : (candidates n).card=
    (n.sqrt+8-residue n)/8+(n.sqrt+residue n)/8 := by
  have tag : residue n=1 ∨ residue n=3 := by unfold residue; split <;> simp
  let S := range (n.sqrt+1)
  have eq : candidates n=(S.filter fun a => a%8=residue n)∪(S.filter fun a => a%8=8-residue n) := by
    ext i
    simp only [candidates,S,mem_filter,mem_union]; tauto
  have dis : Disjoint (S.filter fun a => a%8=residue n) (S.filter fun a => a%8=8-residue n) := by
    apply disjoint_left.mpr
    intro a h₁ h₂
    have e := (mem_filter.mp h₁).2
    have f := (mem_filter.mp h₂).2
    omega
  rw [eq,card_union_of_disjoint dis,count_class _ _ (by omega),count_class _ _ (by omega)]
  omega

set_option exponentiation.threshold 8192 in
/-- At a full-size input an exhaustive pass has more than 2^1021 square
tests, despite reducing the scan to roughly one quarter of the radius. -/
theorem full_cost {n : ℕ} (large : 2^2047≤n) : 2^1021<(candidates n).card := by
  have cap : 5*2^1021≤n.sqrt := Nat.le_sqrt'.mpr
    ((by decide +kernel : (5*2^1021)^2≤2^2047).trans large)
  have tag : residue n=1 ∨ residue n=3 := by unfold residue; split <;> simp
  rw [work]
  omega

/-- Number of square tests performed by one residue-class scan, including
its final successful check when one exists. -/
def runChecks (n r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if check n (8*k+r) then 1 else (runChecks n r k)+1

private theorem run_cost (n r k : ℕ) :
    runChecks n r k≤k ∧ (run n r k=false → runChecks n r k=k) := by
  induction k with
  | zero => simp [run,runChecks]
  | succ k ih =>
    by_cases hit : check n (8*k+r)=true
    · simp [run,runChecks,hit]
    · simp only [run,runChecks,if_neg hit,Nat.add_le_add_iff_right]
      exact ⟨ih.1,fun miss => congrArg (·+1) (ih.2 miss)⟩

/-- The two ranges are visited in the same order as in scan. -/
def checks (n : ℕ) : ℕ :=
  let r := residue n
  let h := (n.sqrt+8-r)/8
  runChecks n r h + if run n r h then 0 else runChecks n (8-r) ((n.sqrt+r)/8)

/-- The exhaustive formula is an upper bound on the actual early-stop cost.
A negative answer attains it exactly. -/
theorem actual_cost (n : ℕ) :
    checks n≤(candidates n).card ∧ (scan n=false → checks n=(candidates n).card) := by
  let r := residue n
  let h := (n.sqrt+8-r)/8
  let j := (n.sqrt+r)/8
  have left := run_cost n r h
  have right := run_cost n (8-r) j
  rw [work]
  change runChecks n r h+(if run n r h then 0 else runChecks n (8-r) j)≤h+j ∧
    ((run n r h || run n (8-r) j)=false →
      runChecks n r h+(if run n r h then 0 else runChecks n (8-r) j)=h+j)
  cases eq : run n r h with
  | true => simp [eq]; omega
  | false =>
    simp only [Bool.false_eq_true,if_false,Bool.false_or]
    exact ⟨Nat.add_le_add left.1 right.1,fun h => by rw [left.2 eq,right.2 h]⟩

/-- For 3 modulo 8 semiprimes, the norm decision selects N+1 or N+9 as
the factor sum modulo sixteen. -/
theorem sum_decision {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : p≠2) (qo : q≠2) (branch : (p*q)%8=3) :
    p+q ≡ (if scan (p*q) then p*q+1 else p*q+9) [MOD 16] := by
  have sf := (Nat.squarefree_mul ((Nat.coprime_primes pp qp).mpr ne)).mpr
    ⟨pp.squarefree,qp.squarefree⟩
  have four : (p*q)%4≠1 := by omega
  have measured : scan (p*q)=true ↔ SquareAnswer (p*q) := by
    rw [scan_iff branch,←square_iff sf]
    simp only [SquareAnswer,radicand,if_neg four,if_pos branch,Int.cast_neg,Int.cast_ofNat]
  have sum := (sum_residue pp qp ne po qo (scan (p*q)) measured).1
  apply Int.natCast_modEq_iff.mp
  cases h : scan (p*q) <;> simp only [h,target,Bool.false_eq_true,if_false,if_true,four,
    Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at sum ⊢ <;> exact sum

private theorem first_check {n k : ℕ} (length : (n.sqrt+8-residue n)/8=k+1)
    (hit : check n (8*k+residue n)=true) : checks n=1 := by
  rw [checks,length,runChecks,run,if_pos hit,if_pos hit]
  rfl

attribute [local irreducible] scan checks candidates

/-- The matched twelve-bit products have six-bit prime factors and the
same residue modulo sixteen. There are thirteen eligible coordinates in both
scans. The first finds (49,3) immediately, the second exhausts all thirteen. -/
theorem controls :
    41*59=2419 ∧ 47*61=2867 ∧ 2419%16=2867%16 ∧
    (2419:ℕ)=49^2+2*3^2 ∧ (2419:ℕ)=31^2+2*27^2 ∧
    scan 2419=true ∧ scan 2867=false ∧ checks 2419=1 ∧ checks 2867=13 ∧
    (candidates 2419).card=13 ∧ (candidates 2867).card=13 ∧
    (41+59)%16=4 ∧ (47+61)%16=12 := by
  have h₁ : Nat.sqrt 2419=49 := (Nat.eq_sqrt'.mpr (by decide)).symm
  have h₂ : Nat.sqrt 2867=53 := (Nat.eq_sqrt'.mpr (by decide)).symm
  have rep : scan 2419=true := (scan_iff (by decide)).mpr ⟨49,3,by decide⟩
  have miss : scan 2867=false := by
    have s := sum_decision (p:=47) (q:=61) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    change 47+61 ≡ (if scan 2867 then 2867+1 else 2867+9) [MOD 16] at s
    cases e : scan 2867 with
    | false => rfl
    | true => rw [e] at s; exact False.elim ((by decide : ¬47+61≡2867+1 [MOD 16]) s)
  have r₁ : residue 2419=1 := by decide
  have a₁ : (candidates 2419).card=13 := by rw [work,h₁,r₁]
  have a₂ : (candidates 2867).card=13 := by rw [work,h₂,show residue 2867=1 by decide]
  have hit : check 2419 49=true := (checked (a:=49)).mpr ⟨3,by decide⟩
  have first : checks 2419=1 := first_check (k:=6) (by rw [h₁,r₁]) (by rwa [r₁])
  have full := ((actual_cost 2867).2 miss).trans a₂
  exact ⟨by decide,by decide,by decide,by decide,by decide,rep,miss,first,full,
    a₁,a₂,by decide,by decide⟩

end PrimeFactors.NegativeTwoNormDecision
