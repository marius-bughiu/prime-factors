import PrimeFactors.PascalReadingValueSet
import PrimeFactors.CRTScreenCount

/-! Exact single-read frequency when both local factor classes range over
all units. The point count gives the conditional frequency at a fixed
public product; here the product class also varies. -/
namespace PrimeFactors.PascalReadingUniformClass
open Finset PascalReadingCurve
variable {F : Type*} [Field F]

def radicand (a x : F) := (x-3)^2-(4/x)*a

private theorem completion (a x y : F) :
    4*partner a x y=(2*y+x-3)^2-radicand a x := by unfold partner radicand; ring

theorem partner_exists (a x : F) (two : (2:F)≠0) :
    (∃ y,partner a x y=0) ↔ IsSquare (radicand a x) := by
  constructor
  · rintro ⟨y,h⟩
    refine ⟨2*y+x-3,?_⟩
    linear_combination (completion a x y)-4*h
  · rintro ⟨u,h⟩
    let y := (u-x+3)/2
    have read : 2*y+x-3=u := by dsimp [y]; field_simp; ring
    have eq := completion a x y
    rw [read,h,pow_two,sub_self] at eq
    exact ⟨y,(mul_eq_zero.mp eq).resolve_left (by rw [show (4:F)=2*2 by ring]; exact mul_ne_zero two two)⟩

variable [Fintype F] [DecidableEq F]

/-- At the one singular parameter it is exactly the triple root which
must be added to the nonsquare-discriminant inputs. -/
theorem qualifies {a : F} (nz : a≠0) (two : (2:F)≠0) (three : (3:F)≠0)
    (x : Fˣ) : x∈singles a ↔ ¬IsSquare (radicand a x) ∨ (a=1 ∧ (x:F)=1) := by
  classical
  simp only [singles,mem_filter,mem_univ,true_and]
  constructor
  · intro unique
    by_cases sq : IsSquare (radicand a x)
    · obtain ⟨y,hy⟩ := (partner_exists a x two).mpr sq
      have ident {w : F} (h : partner a x w=0) : (x:F)=w := by
        have unit : w≠0 := by rintro rfl; simp [partner,nz,x.ne_zero] at h
        have hit := unique (Units.mk0 w unit) ((collision a x w x.ne_zero unit).mpr (Or.inr h))
        exact congrArg Units.val hit
      have same := ident hy
      have other := ident (show partner a x (3-(x:F)-y)=0 by unfold partner at *; linear_combination hy)
      have one : (x:F)=1 := by apply mul_left_cancel₀ three; linear_combination same+other
      rw [←same,one] at hy
      simp only [partner,one_pow,mul_one,div_one] at hy
      exact Or.inr ⟨by linear_combination hy,one⟩
    · exact Or.inl sq
  · intro h y same
    rcases (collision a x y x.ne_zero y.ne_zero).mp same with e|part
    · exact Units.ext e
    · rcases h with ns|⟨rfl,one⟩
      · exact False.elim (ns ((partner_exists a x two).mp ⟨y,part⟩))
      · apply Units.ext
        rw [one] at part ⊢
        have e : ((y:F)-1)^2=0 := by unfold partner at part; simp only [div_one] at part; linear_combination part
        exact (sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp e)).symm

noncomputable def eligibleParams (x : Fˣ) : Finset F := by
  classical exact univ.filter (fun a : F => a≠0 ∧ x∈singles a)
noncomputable def negative (x : Fˣ) : Finset F := by
  classical exact univ.filter (fun a : F => ¬IsSquare (radicand a x))

omit [Fintype F] [DecidableEq F] in
private theorem zero_square (x : Fˣ) : IsSquare (radicand 0 (x:F)) := by
  refine ⟨(x:F)-3,?_⟩; simp [radicand,pow_two]

omit [Fintype F] [DecidableEq F] in
private theorem at_one : IsSquare (radicand (1:F) 1) := by
  refine ⟨0,?_⟩; unfold radicand; simp; ring

theorem rows (x : Fˣ) (two : (2:F)≠0) (three : (3:F)≠0) :
    eligibleParams x = if (x:F)=1 then insert 1 (negative x) else negative x := by
  classical
  ext a
  simp only [eligibleParams,mem_filter,mem_univ,true_and]
  by_cases z : a=0
  · subst a
    split_ifs <;> simp [negative,zero_square]
  · simp only [z,not_false_eq_true,true_and,qualifies z two three]
    split_ifs with h
    · simp [negative,h,or_comm,z]
    · simp [negative,h,z]

theorem fixed_input {l : ℕ} [Fact l.Prime] (large : 3<l) (x : (ZMod l)ˣ) :
    (eligibleParams x).card=(l-1)/2+(if (x:ZMod l)=1 then 1 else 0) := by
  classical
  have two : (2:ZMod l)≠0 := by
    exact fun h => (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2<l)) ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h)
  have three : (3:ZMod l)≠0 := by
    exact fun h => (Nat.not_dvd_of_pos_of_lt (by decide) large) ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h)
  have four : (4:ZMod l)≠0 := by rw [show (4:ZMod l)=2*2 by ring]; exact mul_ne_zero two two
  have h := crtScreen_nonsquare_count l (by omega) ((x:ZMod l)-3) (4/(x:ZMod l)) (div_ne_zero four x.ne_zero)
  have n : (negative x).card=(l-1)/2 := by
    simpa only [negative,radicand,Nat.card_eq_fintype_card,Fintype.card_subtype] using h
  rw [rows x two three]
  split_ifs with eq
  · have out : (1:ZMod l)∉negative x := by simp [negative,eq,at_one]
    rw [card_insert_of_not_mem out,n]
  · omega

/-- Among uniformly sampled pairs of unit classes (a,x), exactly one
extra pair beyond half the population gives a unique reading. -/
theorem total {l : ℕ} [Fact l.Prime] (large : 3<l) :
    (∑ x : (ZMod l)ˣ, (eligibleParams x).card)=(l-1)*((l-1)/2)+1 := by
  classical
  have per (x : (ZMod l)ˣ) : (eligibleParams x).card=(l-1)/2+(if x=1 then 1 else 0) := by
    rw [fixed_input large]; simp
  rw [sum_congr rfl (fun x _ => per x),sum_add_distrib]
  simp [ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : l.Prime)]

end PrimeFactors.PascalReadingUniformClass
