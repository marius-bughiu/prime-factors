import PrimeFactors.TiltedDirect
import PrimeFactors.TiltedOutside

/-! A second digit at a selected prime. Only the zero of each quadratic
image needs special treatment, and a negative translation keeps both
zeros visible at primes congruent to three modulo four. -/
namespace PrimeFactors.TiltedLifted

/-- Work with either oriented pair of weights. The inverse g and the
shift can be computed without either true factor. -/
theorem shifted {r m a t p q N C δ i g : ℤ}
    (mn : m ≠ 0) (rm : r ∣ m) (prod : N=p*q)
    (label : a*p+t*q = C+24*m^2*i) (diff : m ∣ a*p-t*q)
    (disc : C^2-4*a*t*N = m^2*δ) (inv : r^2 ∣ 48*C*g-1) (η : ℤ) :
    ∃ y : ℤ, r^2 ∣ i+(δ*g+η)-(g*y^2+η) := by
  obtain ⟨y,hy⟩ := diff
  have eq : y^2 = δ+48*C*i+24^2*m^2*i^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 mn)
    linear_combination (a*p+t*q+C+24*m^2*i)*label -
      (a*p-t*q+m*y)*hy + 4*a*t*prod + disc
  refine ⟨y,?_⟩
  rw [eq]
  convert (dvd_mul_of_dvd_right inv (-i)).sub
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd rm 2) (24^2*i^2*g)) using 1
  ring

/-- A signed local label q modulo r² already determines the combined
label and shift modulo r⁴. Here m=r*w. -/
theorem prelift {r w c q x d δ z g D η : ℤ} (rn : r ≠ 0) (lift : c = q+r^2*x)
    (globalDisc : c^2-D = r^2*w^2*δ) (digitDisc : q^2-D = r^2*d)
    (normalize : r^2 ∣ w^2*z-d) (inverse : r^2 ∣ 48*q*g-1) :
    r^4 ∣ (c-24*(r*w)^2*(δ*g+η)) - (q-24*(r*w)^2*(z*g+η)) := by
  have eq : w^2*δ-d = 2*q*x+r^2*x^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 rn)
    rw [lift] at globalDisc
    linear_combination digitDisc - globalDisc
  have e : r^2 ∣ w^2*(δ-z)-2*q*x := by
    obtain ⟨k,hk⟩ := normalize
    refine ⟨x^2-k,?_⟩
    linear_combination eq - hk
  have b : r^2 ∣ x-24*w^2*(δ-z)*g := by
    convert (dvd_mul_of_dvd_right inverse (-x)).sub (dvd_mul_of_dvd_right e (24*g)) using 1
    ring
  obtain ⟨k,hk⟩ := b
  refine ⟨k,?_⟩
  linear_combination lift + r^2*hk

variable {r : ℕ} [Fact r.Prime]

/-- At the center of either image only the zero lift survives. -/
def imageAt (r : ℕ) [Fact r.Prime] (s : Prop) (v : ℤ) : Prop :=
  (r:ℤ)^2 ∣ v ∨ ((v : ZMod r) ≠ 0 ∧ (IsSquare (v : ZMod r) ↔ s))

theorem image {g v y : ℤ} (unit : (g : ZMod r) ≠ 0)
    (hit : (r:ℤ)^2 ∣ v-g*y^2) :
    imageAt r (IsSquare (g : ZMod r)) v := by
  by_cases zero : (y : ZMod r) = 0
  · have div := (ZMod.intCast_zmod_eq_zero_iff_dvd y r).mp zero
    left
    convert hit.add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd div 2) g) using 1
    ring
  have red := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr
    (dvd_trans (dvd_pow_self (r:ℤ) (by decide : 2 ≠ 0)) hit)
  push_cast at red
  right
  rw [sub_eq_zero.mp red]
  refine ⟨mul_ne_zero unit (pow_ne_zero 2 zero),?_,fun h => h.mul (IsSquare.sq _)⟩
  intro h
  simpa [← mul_assoc, mul_assoc, ← mul_pow, zero] using h.mul (IsSquare.sq (y : ZMod r)⁻¹)

theorem coarse {v : ℤ} {s : Prop} (fine : imageAt r s v) :
    (v:ZMod r) = 0 ∨ (IsSquare (v:ZMod r) ↔ s) := by
  rcases fine with div|hit
  · exact Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd v r).mpr
      (dvd_trans (dvd_pow_self (r:ℤ) (by decide : 2 ≠ 0)) div))
  · exact Or.inr hit.2

open TiltedPivotScores
variable {α : Type*} {eligible s t o u : α → Bool}

/-- Coarsening can accept more squares and stop the adaptive scan sooner.
Ordinary misses are always a lower bound for the remaining adaptive score. -/
theorem coarsen (xs : List α)
    (squares : ∀ i, s i = true → t i = true)
    (ordinary : ∀ i, o i = true → u i = true)
    (included : ∀ i, eligible i = true → s i = true → o i = true) :
    misses u xs ≤ misses o xs ∧ score eligible t u xs ≤ score eligible s o xs := by
  induction xs with
  | nil => simp [misses,score]
  | cons i xs ih =>
    have suf := misses_le_score (xs := xs) (fun j _ => included j)
    have S := squares i
    have O := ordinary i
    cases he : eligible i <;> cases hs : s i <;> cases ht : t i <;>
      cases ho : o i <;> cases hu : u i <;>
      simp [misses,score,he,hs,ht,ho,hu] at S O ⊢ <;> omega

/-- The incomplete leading period of a nonempty disjoint band costs at
most one full period. Count in units of the original period M. -/
theorem band {M q w z y : ℕ} (mp : 0 < M) (qp : 0 < q)
    (low : M*z ≤ y) (high : y < M*(q*w)) :
    z/q ≤ y/(M*q) ∧ y/(M*q) < w := by
  constructor
  · apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    calc
      _ = M*(z/q*q) := by ring
      _ ≤ M*z := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
      _ ≤ y := low
  · rw [Nat.div_lt_iff_lt_mul (by positivity)]
    convert high using 1
    ring

/-- Decompose at the chosen width. The score and every outside condition
see exactly the same residue before and after the subtraction. -/
theorem chunk {M q c w x : ℕ} (mp : 0 < M) (wp : 0 < w)
    (periodic : q ∣ w) (span : x < M*w*c) :
    ∃ b < c, ∃ y < M*w, x = y+M*w*b ∧ y%(M*q) = x%(M*q) := by
  refine ⟨x/(M*w), ?_, x%(M*w), Nat.mod_lt _ (by positivity), (Nat.mod_add_div ..).symm, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul (by positivity)]
    rwa [mul_comm c]
  · exact Nat.mod_mod_of_dvd _ (mul_dvd_mul_left M periodic)

/-- Transfer every covered baby to the unique disjoint band which
contains it. Acceptance can only improve as later bands drop tests. -/
theorem place {upper : ℕ → ℕ} {ok : ℕ → Prop} {first last y : ℕ}
    (start : first ≤ last) (fit : y < upper first)
    (accepted : ∀ i, first ≤ i → i ≤ last → ok i) :
    ∃ j, first ≤ j ∧ j ≤ last ∧ ok j ∧ y < upper j ∧ (j=last ∨ upper (j+1) ≤ y) := by
  let S := (Finset.Icc first last).filter fun i => y < upper i
  have ne : S.Nonempty := ⟨first,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,start⟩,fit⟩⟩
  let j := S.max' ne
  obtain ⟨mem,hit⟩ := Finset.mem_filter.mp (S.max'_mem ne)
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp mem
  refine ⟨j,lo,hi,accepted _ lo hi,hit,?_⟩
  by_cases eq : j=last
  · exact Or.inl eq
  right
  by_contra! h
  change first ≤ j at lo
  change j ≤ last at hi
  have next : j+1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h⟩
  exact Nat.not_succ_le_self j (Finset.le_max' S (j+1) next)

open TiltedSwap (height period limit selected)
open TiltedPrefix (Block chargeAt previous)
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096

/-- Count by projecting a residue modulo r² to its two base-r digits.
The centers 0 and −1 receive a single lift each. -/
noncomputable def localSizes (r : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let sq := (List.range r).map (fun x => x*x%r)
  let yes := fun x => sq.contains x
  let alt := fun x => (x+1)%r == 0 || !yes ((x+1)%r)
  let digits := List.range r
  let pairs := List.range (r*r)
  let lift := fun x => x == 0 || (x%r != 0 && yes (x%r))
  let other := fun x => x+1 == r*r || !yes ((x+1)%r)
  ((digits.filter yes).length, (digits.filter (fun x => yes x || alt x)).length,
   (pairs.filter lift).length, (pairs.filter (fun x => lift x || other x)).length)

theorem centers :
    localSizes 19 = (10,15,172,249) ∧ localSizes 23 = (12,18,254,370) := by
  decide +kernel

/-- A second digit is used at 19 and/or 23 precisely when it divides Q.
The fixed shift at each of those two primes is −1 at either precision. -/
noncomputable def poly (Q X : ℕ) : List ℕ → ℕ × ℕ
  | [] => (1,1)
  | r :: rs =>
    let (o,a) := poly Q X rs
    let fine := Q%r == 0
    let n := if fine then r*r else r
    let pivot := if fine then r*(r-1)/2+1 else (r+1)/2
    let good := if fine then r*((3*r+3)/4)-2*(r-1)
      else if r == 19 || r == 23 then (3*r+3)/4 else r-(r+1)/4
    let A := good+(n-good)*X
    (A*o, if r%4 == 3 then pivot*o+(n-pivot)*X*a else A*a)

abbrev base : ℕ := 2^406

noncomputable def cells (Q j : ℕ) :=
  let external := if Q%17 == 0 then 16 else 1
  external*((poly Q base selected).2 % (base^(j+1)) % (base-1))

/-- Each row gives the highest included failure count, Q, the chunk count
and the upper width measured in units of the original period M. -/
noncomputable def plan : List Block :=
  -- BEGIN GROUPS
  [(3, 7429, 1, 2258416),
   (4, 7429, 2, 1129208),
   (5, 7429, 16, 141151),
   (6, 323, 100, 22610),
   (7, 323, 581, 3876),
   (8, 19, 3481, 646),
   (9, 19, 19725, 114),
   (10, 1, 118346, 19),
   (11, 1, 749520, 3),
   (56, 1, 2248560, 1)]
  -- END GROUPS

noncomputable def valid (q₀ c₀ w₀ : ℕ) : List Block → List Block → Bool
  | [], [] => true
  | (j,q,c,w)::rest, (k,_,_,_)::prior =>
    decide (j = k ∧ q ∣ 17*19*23 ∧ 0 < q ∧ q ∣ q₀ ∧ c₀ ≤ c ∧
      w < w₀ ∧ q ∣ w ∧ 2*height-2+period*q ≤ period*w*c ∧ period*w*c < limit)
       && valid q c w rest prior
  | _, _ => false

noncomputable def cost (prior : ℕ) : List Block → List Block → ℕ
  | (j,q,c,w)::rest, (_,_,G,_)::tails =>
    let z := match rest with | [] => 0 | (_,_,_,next)::_ => next
    cells q j*(w/q-z/q) + G*(c-prior)*2^360 + cost c rest tails
  | _, _ => 0

noncomputable abbrev total := cost 0 plan TiltedPhases.plan

theorem price :
    valid (17*19*23) 0 limit plan TiltedPhases.plan = true ∧
    period*(17*19*23) < base-1 ∧
    total = 17802329820701349653446068278040885043975298843981702508602064960097994392454184942031677815072428073836132837155412924615 ∧
    10000*total < 9565*chargeAt TiltedSwap.duration 0 TiltedPhases.plan*2^360 ∧
    10000*total < 9706*chargeAt TiltedOutside.duration 0 TiltedOutside.plan*2^360 ∧
    159*total < 10*previous := by
  decide +kernel

/-- A reflected row meeting the single retained digit over −1 at 7. -/
theorem example_row :
    49660561*54360029 = 2699549536116269 ∧
    16*49660561+4*54360029 = 1012009092 ∧
    77*7 ∣ 16*49660561-4*54360029 ∧
    1012009092 = -((-2148384948:ℤ)+24*77^2*7986) ∧
    7986%49 = 48 ∧ 7986%17 = 13 := by
  decide +kernel

end PrimeFactors.TiltedLifted
