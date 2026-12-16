import PrimeFactors.TiltedLifted

/-! Price the largest remaining primes on each class of divisor assignments.
A descending list stores the prime, its assignment and the local multiplicity.
The two assignments to one of the two weights can be combined into one term. -/
namespace PrimeFactors.TiltedPrefixDP
open Finset

/-- A failed prime divides the common divisor. In the last case it also
divides one of the two assigned divisors. The multiplicity can include
both symmetric assignments in the last case. -/
inductive Term where
  | active (p : ℕ)
  | failed (p a : ℕ)
  | assigned (p b : ℕ)

def Term.prime : Term → ℕ
  | .active p | .failed p _ | .assigned p _ => p

def Term.lifts : Term → ℕ
  | .active _ => 1
  | .failed _ a | .assigned _ a => a

def Term.divisor : Term → ℕ
  | .active _ => 1
  | .failed p _ => p^2
  | .assigned p _ => p^3

def active : List Term → List ℕ
  | [] => []
  | .active p :: xs => p :: active xs
  | _ :: xs => active xs

/-- The area numerator has common denominator the cube of the full
modulus. The second component is the character error multiplier. -/
def localWeight : Term → ℕ × ℕ
  | .active p => (p^3,1)
  | .failed p a => (p*a,a)
  | .assigned _ b => (b,b)

noncomputable def value (k : ℕ) (xs : List Term) : ℕ × ℕ :=
  let good := active xs
  let scale := 2^((good.take k).length)
  (scale*(xs.map (fun x => (localWeight x).1)).prod,
   scale*(xs.map Term.lifts).prod*((good.drop k).map (·+1)).prod)

/-- Clearing the denominator yields exactly the principal weight
2^s times the assignment multiplicity divided by d²c. -/
theorem normalized (k : ℕ) (xs : List Term) :
    (value k xs).1 * (xs.map Term.divisor).prod =
      2^(((active xs).take k).length)*(xs.map Term.prime).prod^3*(xs.map Term.lifts).prod := by
  have prodEq : (xs.map (fun x => (localWeight x).1)).prod * (xs.map Term.divisor).prod =
      (xs.map Term.prime).prod^3*(xs.map Term.lifts).prod := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.prod_cons]
      rw [mul_mul_mul_comm,ih]
      cases x <;> simp only [localWeight,Term.prime,Term.divisor,Term.lifts] <;> ring
  simp only [value,mul_assoc,prodEq]

def next (k : ℕ) : Term → ℕ
  | .active _ => k-1
  | _ => k

def factor (k : ℕ) : Term → ℕ × ℕ
  | .active p => if k=0 then (p^3,p+1) else (2*p^3,2)
  | t => localWeight t

/-- Prepending the largest prime only spends a skip on the active branch. -/
theorem step (k : ℕ) (t : Term) (xs : List Term) :
    value k (t::xs) = factor k t * value (next k t) xs := by
  cases t <;> cases k <;> apply Prod.ext <;>
    simp [value,active,localWeight,Term.lifts,factor,next,pow_succ] <;> ring

/-- Terms with identical public tags can be combined before updating a
state. Their two sums advance by componentwise multiplication. -/
theorem aggregate {ι : Type*} (S : Finset ι) (xs : ι → List Term) (k : ℕ) (t : Term) :
    ∑ i ∈ S, value k (t::xs i) = factor k t * ∑ i ∈ S, value (next k t) (xs i) := by
  simp only [step,mul_sum]

/-- Every term may have several valid charges. Pick any omission
count per class, including the one minimizing its aggregate charge. -/
theorem grouping {ι κ : Type*} [DecidableEq κ] (S : Finset ι) (tag : ι → κ)
    (pick : κ → ℕ) (rows : ι → ℕ) (charge : ι → ℕ → ℕ)
    (cover : ∀ i ∈ S, ∀ k, rows i ≤ charge i k) :
    ∑ i ∈ S, rows i ≤
      ∑ t ∈ S.image tag, ∑ i ∈ S.filter (fun i => tag i=t), charge i (pick t) := by
  rw [← sum_fiberwise_of_maps_to (s:=S) (t:=S.image tag) (g:=tag)
    (fun i hi => mem_image_of_mem tag hi) rows]
  exact sum_le_sum fun t _ => sum_le_sum fun i hi => cover i (mem_filter.mp hi).1 (pick t)

/-- At each exact failure count, independently select a prefix of
comparison primes. The charge includes every possible tie. -/
theorem tail_step {now rest top exactCost tailCost : ℕ}
    (prior : now+rest ≤ top) (score : now ≤ exactCost) (tail : rest ≤ tailCost) :
    now+rest ≤ min top (exactCost+tailCost) :=
  le_min prior (Nat.add_le_add score tail)

open TiltedPrefix (Block)
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096

/-- Only fields one and three are read by the fixed lifted schedule.
The third field is a rounded upper bound in units of 2^360. -/
noncomputable def tails : List Block :=
  -- BEGIN TAILS
  [(3,0,3142669799474,0), (4,0,327682734901,0), (5,0,30458673946,0),
   (6,0,2339620850,0), (7,0,148035138,0), (8,0,8144239,0),
   (9,0,389437,0), (10,0,16126,0), (11,0,623,0), (56,0,41,0)]
  -- END TAILS

noncomputable abbrev total := TiltedLifted.cost 0 TiltedLifted.plan tails

theorem price :
    TiltedLifted.valid (17*19*23) 0 TiltedSwap.limit TiltedLifted.plan tails = true ∧
    total = 16690006527419435147557485124950172288640010634436370364024337890677422722992895281394459384015426619123591578115707263175 ∧
    10000*total < 9376*TiltedLifted.total ∧ 10000*total > 9375*TiltedLifted.total := by
  decide +kernel

/-- The nonpadded collision in the bounded replay loses the test at 11. -/
theorem example_row :
    50000047*53500061 = 2675005564502867 ∧
    11*(50000047+53500061) = 1138501188 ∧
    560637132+24*77^2*4061 = 1138501188 ∧
    Nat.gcd 11 77 = 11 ∧ ¬ 7 ∣ 11 := by
  decide +kernel

end PrimeFactors.TiltedPrefixDP
