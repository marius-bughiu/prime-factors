import PrimeFactors.TiltedPhases

/-! A prime outside the stride always excludes at least one translated digit. -/
namespace PrimeFactors.TiltedOutside
open Finset TiltedResidues
variable {r : ℕ} [Fact r.Prime]

/-- At most r−1 possible factor residues feed the public weighted sum.
This also covers rows where either or both weights vanish modulo r. -/
theorem missing (u v : ZMod r) : ∃ w : ZMod r, w ∉ values r u v := by
  have hp := Fact.out (p := r.Prime)
  have size : (values r u v).card < (univ : Finset (ZMod r)).card := by
    rw [card_univ,ZMod.card]
    apply lt_of_le_of_lt (card_image_le (s:=(univ : Finset (ZMod r)ˣ)))
    rw [card_univ,ZMod.card_units_eq_totient,Nat.totient_prime hp]
    exact Nat.sub_lt hp.pos Nat.one_pos
  obtain ⟨w,_,hw⟩ := exists_mem_not_mem_of_card_lt_card size
  exact ⟨w,hw⟩

/-- All input coefficients of this translation are public. -/
noncomputable def move (r : ℕ) [Fact r.Prime] (flip : Bool) (a t N C L D : ℤ) : ZMod r :=
  let w := (missing (a:ZMod r) (↑(t*N):ZMod r)).choose
  if flip then (w-C)/L-D else (C-w)/L

private theorem trace_mem {a t p q N : ℤ} (prod : N=p*q) (unit : (p:ZMod r) ≠ 0) :
    (↑(a*p+t*q):ZMod r) ∈ values r a (↑(t*N):ZMod r) := by
  let j := Units.mk0 _ unit
  refine mem_image.mpr ⟨j,mem_univ _,?_⟩
  rw [prod]
  push_cast
  apply mul_right_cancel₀ unit
  change ((a:ZMod r)*j+t*(p*q)*(↑j⁻¹:ZMod r))*(j:ZMod r) = _
  rw [add_mul,mul_assoc ((t:ZMod r)*(p*q)),Units.inv_mul,mul_one]
  change (a:ZMod r)*p*p+t*(p*q) = _
  ring

/-- Under an arbitrary prior choice of reflection, shift the one forbidden
index to zero. The modulus of the new test is coprime to the stride. -/
theorem shifted {a t p q N C L i : ℤ} (prod : N=p*q)
    (label : a*p+t*q = C+L*i) (unit : (p:ZMod r) ≠ 0)
    (stride : (L:ZMod r) ≠ 0) (flip : Bool) (D : ℤ) :
    (TiltedPivot.index flip D i:ZMod r) + move r flip a t N C L D ≠ 0 := by
  have good : (↑(C+L*i):ZMod r) ∈ values r a (↑(t*N):ZMod r) :=
    label ▸ trace_mem prod unit
  let w := (missing (a:ZMod r) (↑(t*N):ZMod r)).choose
  have absent : w ∉ values r a (↑(t*N):ZMod r) := (missing _ _).choose_spec
  intro zero
  apply absent
  suffices w = (↑(C+L*i):ZMod r) by rw [this]; exact good
  push_cast
  cases flip
  · change (i:ZMod r) + (C-w)/L = 0 at zero
    have e := (div_eq_iff stride).mp (show ((C:ZMod r)-w)/L = -i from eq_neg_of_add_eq_zero_right zero)
    linear_combination -e
  · change (↑(D-i):ZMod r) + ((w-C)/L-D) = 0 at zero
    push_cast at zero
    have e := (div_eq_iff stride).mp (show (w-(C:ZMod r))/L = i by linear_combination zero)
    linear_combination e

/-- The extra coordinate contributes exactly r−1 possibilities to each
old score shell, with no exceptions to classify. -/
theorem shell {α : Type*} (S : Finset α) (r : ℕ) [Fact r.Prime] :
    (S ×ˢ ((univ : Finset (ZMod r)).erase 0)).card = S.card*(r-1) := by
  rw [card_product,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]

/-- For the direct Gray walk, impose F ≡ σw at the new prime.
This congruence stays fixed as long as the orientation stays fixed. -/
theorem direct {a t p q N F L x σ : ℤ} {w : ZMod r}
    (prod : N=p*q) (unit : (p:ZMod r) ≠ 0) (sign : (σ:ZMod r) ≠ 0)
    (miss : w ∉ values r a (↑(t*N):ZMod r))
    (coord : (F:ZMod r) = σ*w) (label : σ*(a*p+t*q) = F+L*x) :
    (x:ZMod r) ≠ 0 := by
  intro zero
  have eq := congrArg (Int.cast : ℤ → ZMod r) label
  rw [Int.cast_mul,Int.cast_add F (L*x),Int.cast_mul L x,coord,zero,mul_zero,add_zero] at eq
  exact miss ((mul_left_cancel₀ sign eq) ▸ trace_mem prod unit)

open TiltedPrefix (validAt chargeAt Block previous)
open TiltedPivotBudget (profiles checkCellsFor)
open TiltedSwap (height modulus limit)
set_option exponentiation.threshold 4096
set_option maxRecDepth 10000

abbrev period : ℕ := 17*TiltedSwap.period
abbrev duration : ℕ := 132270
abbrev base : ℕ := 2^398

noncomputable def plan : List Block :=
  -- BEGIN GROUPS
  [(3, 5312965, 3142669799474, 1),
   (4, 20339415, 478386670175, 3),
   (5, 72280251, 42914939032, 16),
   (6, 210207251, 3394679788, 92),
   (7, 514449382, 226042398, 563),
   (8, 1081296974, 13492070, 3307),
   (9, 1982350497, 688055, 18896),
   (56, 59627299176, 31344, 132270)]
  -- END GROUPS

theorem price :
    Nat.Coprime 17 (24*modulus^2*TiltedSwap.period) ∧
    (2*height+2*period-3)/period = duration ∧
    duration*period < limit ∧ 16*TiltedSwap.period < base-1 ∧
    validAt duration 0 0 plan = true ∧
    checkCellsFor base (16*TiltedSwap.period)
      (16*(profiles base TiltedSwap.selected).2) 0 plan = true ∧
    chargeAt duration 0 plan * 2^360 = 18342309426154779555967788151684906835873242561679926710179442682532894412056677592849916007350981563888986490129751212032 ∧
    10000*chargeAt duration 0 plan < 9855*chargeAt TiltedSwap.duration 0 TiltedPhases.plan := by
  decide +kernel

/-- The successful unshifted index is zero modulo 17. Translating the
missing weighted sum, rather than deleting that index in place, is essential. -/
theorem example_row :
    50000017*53500163 = 2675009059502771 ∧
    35*(50000017+53500163) = 3622506300 ∧
    3622506300 = 3329123700+24*35^2*9979 ∧
    3622506300 = 3328917900+24*35^2*9986 ∧
    9979%17 = 0 ∧ 9986%17 = 7 ∧ 3328917900%17 = 0 ∧
    (∀ x : Fin 17, (35*x.val^2+35*2675009059502771)%17 ≠ 0) := by
  decide +kernel

end PrimeFactors.TiltedOutside
