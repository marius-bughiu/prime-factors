import PrimeFactors.PascalReadingCurve

/-! Local uniqueness weights for a public choice of odd-prime reading.
All numerical tables are rechecked with modular additions and products. -/
namespace PrimeFactors.PascalReadingScoreTable
open Finset PascalReadingCurve

noncomputable def fieldSingles {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a : F) : Finset F :=
  univ.filter (fun x => x≠0 ∧ ∀ y : F, y≠0 → y≠x → x*y*(x+y)+a≠3*x*y)

theorem same {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a : F) :
    (singles a).card=(fieldSingles a).card := by
  classical
  have neq (x y : F) (unit : x≠0) : partner a x y = 0 ↔ x*y*(x+y)+a=3*x*y := by
    unfold partner
    field_simp [unit]
    constructor <;> intro h <;> linear_combination h
  have good (x : Fˣ) : x∈singles a ↔ (x:F)∈fieldSingles a := by
    simp only [singles,fieldSingles,mem_filter,mem_univ,true_and,x.ne_zero,not_false_eq_true]
    constructor
    · intro hz
      refine ⟨x.ne_zero,?_⟩
      intro y hy diff eq
      have hit := hz (Units.mk0 y hy) ((collision a x y x.ne_zero hy).mpr (Or.inr ((neq x y x.ne_zero).mpr eq)))
      exact diff (congrArg Units.val hit).symm
    · intro hz y eq
      rcases (collision a x y x.ne_zero y.ne_zero).mp eq with e|e
      · exact Units.ext e
      · by_cases eq : x=y
        · exact eq
        · exact False.elim (hz.2 y y.ne_zero (fun h => eq (Units.ext h.symm)) ((neq x y x.ne_zero).mp e))
  apply card_bij (fun (x:Fˣ) _ => (x:F))
  · intro x hx; exact (good x).mp hx
  · intro x _ y _ h; exact Units.ext h
  · intro y hy
    let x := Units.mk0 y (mem_filter.mp hy).2.1
    exact ⟨x,(good x).mpr hy,rfl⟩

/-- The nonzero parameter and its certified number of uniquely readable factor classes. -/
noncomputable def bins (l : ℕ) [Fact l.Prime] : Finset (ℕ×ℕ) :=
  ((univ : Finset (ZMod l)).erase 0).image (fun a => (a.val,(fieldSingles a).card))

theorem below {l : ℕ} [Fact l.Prime] (weight cutoff : ℕ) :
    (univ.filter (fun a : (ZMod l)ˣ => (singles (a:ZMod l)).card*weight≤cutoff)).card =
    ((bins l).filter (fun z => z.2*weight≤cutoff)).card := by
  classical
  apply card_bij (fun (u:(ZMod l)ˣ) _ => ((u:ZMod l).val,(fieldSingles (u:ZMod l)).card))
  · intro u hu
    refine mem_filter.mpr ⟨mem_image.mpr ⟨_,mem_erase.mpr ⟨u.ne_zero,mem_univ _⟩,rfl⟩,?_⟩
    exact (same (u:ZMod l)) ▸ (mem_filter.mp hu).2
  · intro u _ v _ h
    apply Units.ext
    have e := congrArg Prod.fst h
    exact ZMod.val_injective l e
  · intro z hz
    obtain ⟨mem,bnd⟩ := mem_filter.mp hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp mem
    let u := Units.mk0 a (mem_erase.mp ha).1
    exact ⟨u,mem_filter.mpr ⟨mem_univ _,by rw [same]; exact bnd⟩,rfl⟩

set_option maxHeartbeats 1600000
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
noncomputable def row17 : Finset (ℕ×ℕ) := ([(1,8),(2,8),(3,10),(4,10),(5,4),(6,11),(7,11),(8,10),(9,8),(10,7),(11,5),(12,5),(13,10),(14,7),(15,7),(16,8)] : List (ℕ×ℕ)).toFinset
theorem checked17 : bins 17=row17 := by decide +kernel

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩
noncomputable def row19 : Finset (ℕ×ℕ) := ([(1,10),(2,10),(3,9),(4,7),(5,6),(6,12),(7,6),(8,10),(9,10),(10,13),(11,10),(12,10),(13,6),(14,12),(15,6),(16,7),(17,9),(18,10)] : List (ℕ×ℕ)).toFinset
theorem checked19 : bins 19=row19 := by decide +kernel

local instance : Fact (Nat.Prime 23) := ⟨by decide⟩
noncomputable def row23 : Finset (ℕ×ℕ) := ([(1,11),(2,14),(3,14),(4,11),(5,10),(6,10),(7,13),(8,7),(9,8),(10,13),(11,8),(12,10),(13,14),(14,10),(15,14),(16,16),(17,10),(18,13),(19,10),(20,11),(21,8),(22,8)] : List (ℕ×ℕ)).toFinset
theorem checked23 : bins 23=row23 := by decide +kernel

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
noncomputable def row29 : Finset (ℕ×ℕ) := ([(1,14),(2,10),(3,11),(4,10),(5,11),(6,14),(7,17),(8,13),(9,16),(10,10),(11,17),(12,14),(13,13),(14,13),(15,14),(16,16),(17,16),(18,14),(19,11),(20,19),(21,10),(22,16),(23,11),(24,14),(25,17),(26,19),(27,17),(28,16)] : List (ℕ×ℕ)).toFinset
theorem checked29 : bins 29=row29 := by decide +kernel

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩
noncomputable def row31 : Finset (ℕ×ℕ) := ([(1,16),(2,18),(3,13),(4,13),(5,12),(6,19),(7,16),(8,18),(9,18),(10,12),(11,16),(12,15),(13,18),(14,10),(15,13),(16,13),(17,13),(18,10),(19,18),(20,15),(21,16),(22,12),(23,18),(24,18),(25,16),(26,19),(27,12),(28,13),(29,13),(30,18)] : List (ℕ×ℕ)).toFinset
theorem checked31 : bins 31=row31 := by decide +kernel

end PrimeFactors.PascalReadingScoreTable
