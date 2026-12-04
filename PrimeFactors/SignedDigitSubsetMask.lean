import PrimeFactors.SignedDigitResidueRead
import PrimeFactors.SignedFourDigitWindow
import Mathlib.Algebra.Ring.Periodic

/-! Any nonempty proper subset of the nonadjacent signed digits of a
positive integer has nonzero value modulo that integer. Consequently an
indicator mask that captures a multiple of an odd factor at every shift
must be invariant under all of the factor's occupied positions. -/
namespace PrimeFactors.SignedDigitSubsetMask
open SignedBinaryWeight

private theorem abs_filtered {xs : List Digit} {E : ℕ} (keep : Digit → Bool)
    (apart : xs.Pairwise (fun a b => a.1 + 2 ≤ b.1))
    (top : ∀ a ∈ xs, a.1 + 2 ≤ E) : |value (xs.filter keep)| < (2 : ℤ)^(E-1) := by
  apply SignedFourDigitWindow.abs_value_lt
  · exact (apart.filter _).imp (by intro a b h; omega)
  · intro a ha
    have := top a (List.mem_filter.mp ha).1
    omega

private theorem lower_divides {p : ℕ} (pos : 0 < p) {xs : List Digit} {t : Digit}
    (rep : value (xs ++ [t]) = p) (apart : (xs ++ [t]).Pairwise (fun a b => a.1+2 ≤ b.1))
    (keep : Digit → Bool) (skips : keep t = false)
    (dv : (p : ℤ) ∣ value ((xs ++ [t]).filter keep)) :
    (xs ++ [t]).filter keep = [] := by
  have ⟨prior,_,below⟩ := List.pairwise_append.mp apart
  have limits (a : Digit) (ha : a ∈ xs) := below a ha t (by simp)
  have old := abs_filtered (fun _ => true) prior limits
  simp only [List.filter_true] at old
  have hrep : value xs + sign t.2 * 2^t.1 = (p : ℤ) := by simpa [value,term] using rep
  have npos : (0 : ℤ) < p := by exact_mod_cast pos
  have low : (2 : ℤ)^(t.1-1) ≤ p := by
    by_cases zero : t.1 = 0
    · simp [zero]; omega
    · have eql : (2 : ℤ)^t.1 = 2^(t.1-1)*2 := by
        conv_lhs => rw [show t.1 = t.1-1+1 by omega, pow_succ]
      rw [eql] at hrep
      obtain ⟨lo,hi⟩ := abs_lt.mp old
      cases h : t.2 <;> simp [h,sign] at hrep <;> omega
  simp only [List.filter_append, List.filter_cons, skips, Bool.false_eq_true,
    ↓reduceIte, List.filter_nil, List.append_nil] at dv ⊢
  have small := (abs_filtered keep prior limits).trans_le low
  have vz : value (xs.filter keep) = 0 := by
    by_contra nz
    have bound := Int.le_of_dvd (abs_pos.mpr nz) ((dvd_abs _ _).mpr dv)
    omega
  exact SignedDigitResidueRead.separated_unique _ [] (prior.filter _) (.nil) (by simpa [value] using vz)

/-- A signed subset is a multiple of the whole positive integer exactly
when it contains all digits or none. Primality is unnecessary. -/
theorem subset_divides {p : ℕ} (pos : 0 < p) (keep : Digit → Bool) :
    (p : ℤ) ∣ value ((target p).filter keep) ↔
      (∀ a ∈ target p, keep a = false) ∨ (∀ a ∈ target p, keep a = true) := by
  have rep := (target_spec p).1
  constructor
  · intro dv
    rcases (target p).eq_nil_or_concat' with nil | ⟨xs,t,word⟩
    · simp [nil]
    have apart := (target_spec p).2.2.1
    rw [word] at dv rep apart ⊢
    cases last : keep t with
    | false =>
      have nil := lower_divides pos rep apart keep last dv
      exact Or.inl (by simpa using List.filter_eq_nil_iff.mp nil)
    | true =>
      let reject := fun a => !(keep a)
      have total : value (((xs++[t]).filter keep) ++ ((xs++[t]).filter reject)) = p := by
        exact ((List.filter_append_perm keep (xs++[t])).map term).sum_eq.trans rep
      have add (a b : List Digit) : value (a++b) = value a + value b := by simp [value]
      rw [add] at total
      have other : (p : ℤ) ∣ value ((xs++[t]).filter reject) := by
        rw [show value ((xs++[t]).filter reject) = p - value ((xs++[t]).filter keep) by omega]
        exact dvd_sub (dvd_refl _) dv
      have nil := lower_divides pos rep apart reject (by simp [reject,last]) other
      exact Or.inr (by simpa [reject] using List.filter_eq_nil_iff.mp nil)
  · rintro (off|on)
    · rw [List.filter_eq_nil_iff.mpr (by simpa using off)]
      simp [value]
    · rw [List.filter_eq_self.mpr on,rep]

/-- At every shift, an indicator either selects or omits all digits together.
The units digit fixes the reference for the value of the mask. -/
theorem all_shifts {p : ℕ} (pos : 0 < p) (unit : ∃ s, (0,s) ∈ target p)
    {G : Type*} [AddMonoid G] (mask : G → Bool) (step : ℕ →+ G) :
    (∀ j, (p : ℤ) ∣ value ((target p).filter (fun a => mask (j + step a.1)))) ↔
      ∀ a ∈ target p, Function.Periodic mask (step a.1) := by
  obtain ⟨s,hs⟩ := unit
  constructor
  · intro all a ha j
    rcases (subset_divides pos _).mp (all j) with off|on
    · have hu := off (0,s) hs
      simpa using (off a ha).trans hu.symm
    · have hu := on (0,s) hs
      simpa using (on a ha).trans hu.symm
  · intro periods j
    apply (subset_divides pos _).mpr
    cases h : mask j with
    | false => exact Or.inl (fun a ha => (periods a ha j).trans h)
    | true => exact Or.inr (fun a ha => (periods a ha j).trans h)

/-- Take the gcd of the stride and all occupied positions. -/
def common (d : ℕ) : List Digit → ℕ
  | [] => d
  | x :: xs => Nat.gcd x.1 (common d xs)

private theorem periodic_gcd (mask : ℤ → Bool) (a b : ℕ) :
    Function.Periodic mask (a.gcd b : ℤ) ↔
      Function.Periodic mask (a : ℤ) ∧ Function.Periodic mask (b : ℤ) := by
  constructor
  · intro h
    have mult (t : ℕ) (dv : a.gcd b ∣ t) : Function.Periodic mask (t : ℤ) := by
      obtain ⟨k,rfl⟩ := dv
      simpa only [Nat.cast_mul, mul_comm] using h.int_mul k
    exact ⟨mult _ (Nat.gcd_dvd_left ..), mult _ (Nat.gcd_dvd_right ..)⟩
  · rintro ⟨pa,pb⟩
    rw [Nat.gcd_eq_gcd_ab]
    simpa only [mul_comm] using (pa.int_mul (a.gcdA b)).add_period (pb.int_mul (a.gcdB b))

theorem periodic_common (mask : ℤ → Bool) (d : ℕ) (xs : List Digit) :
    Function.Periodic mask (common d xs : ℤ) ↔
      Function.Periodic mask (d : ℤ) ∧ ∀ a ∈ xs, Function.Periodic mask (a.1 : ℤ) := by
  induction xs with
  | nil => simp [common]
  | cons a xs ih =>
    rw [common,periodic_gcd,ih]
    simp only [List.forall_mem_cons]
    tauto

private theorem unit_mem {p : ℕ} (odd : Odd p) : ∃ s, (0,s) ∈ target p := by
  by_contra! h
  have even (xs : List Digit) (nz : ∀ a ∈ xs, a.1 ≠ 0) : (2 : ℤ) ∣ value xs := by
    induction xs with
    | nil => simp [value]
    | cons a xs ih =>
      have power : (2 : ℤ) ∣ 2^a.1 := dvd_pow_self _ (nz _ List.mem_cons_self)
      exact dvd_add (dvd_mul_of_dvd_right power (sign a.2))
        (ih fun b hb => nz b (List.mem_cons_of_mem _ hb))
  have eq := even (target p) (by rintro ⟨i,s⟩ hx rfl; exact h s hx)
  rw [(target_spec p).1] at eq
  obtain ⟨k,hk⟩ := odd
  omega

/-- For a fixed binary mask at stride d, selecting a multiple of the
factor under every monomial shift is exactly periodicity at the gcd. -/
theorem classification {p d : ℕ} (odd : Odd p) (mask : ℤ → Bool)
    (period : Function.Periodic mask (d : ℤ)) :
    (∀ j : ℤ, (p : ℤ) ∣ value ((target p).filter (fun a => mask (j + a.1)))) ↔
      Function.Periodic mask (common d (target p) : ℤ) := by
  rw [periodic_common,and_iff_right period]
  exact all_shifts (p:=p) odd.pos (unit_mem odd) mask (Nat.castAddMonoidHom ℤ)

theorem constant_if_coprime {p d : ℕ} (odd : Odd p) (mask : ℤ → Bool)
    (period : Function.Periodic mask (d : ℤ)) (cop : common d (target p) = 1)
    (all : ∀ j : ℤ, (p : ℤ) ∣ value ((target p).filter (fun a => mask (j + a.1)))) :
    ∀ j, mask j = mask 0 := by
  have one := (classification odd mask period).mp all
  rw [cop, Nat.cast_one] at one
  intro j
  simpa using (one.int_mul j).eq

theorem common_dvd (d : ℕ) (xs : List Digit) : common d xs ∣ d := by
  induction xs with
  | nil => exact dvd_refl _
  | cons a xs ih => exact (Nat.gcd_dvd_right ..).trans ih

private theorem lift_period {d : ℕ} (M : ZMod d → Bool) :
    Function.Periodic (fun j : ℤ => M (j : ZMod d)) (d : ℤ) := by
  intro j
  simp

/-- Every mask at period g is a pullback along reduction to residues mod g. -/
private theorem pullback {d g : ℕ} [NeZero g] (div : g ∣ d) (M : ZMod d → Bool) :
    Function.Periodic (fun j : ℤ => M (j : ZMod d)) (g : ℤ) ↔
      ∃ small : ZMod g → Bool, M = small ∘ ZMod.castHom div (ZMod g) := by
  constructor
  · intro periodic
    refine ⟨fun u => M (u.val : ZMod d),?_⟩
    funext x
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective x
    simp only [Function.comp_apply, map_intCast]
    let m : ℤ := ((n : ZMod g).val : ℤ)
    have same : (m : ZMod g) = n := by simp [m]
    obtain ⟨t,ht⟩ := (Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff ..).mp same))
    have hn : n=m+t*g := by linear_combination ht
    have e := (periodic.int_mul t) m
    simp only [Int.cast_id] at e
    rw [←hn] at e
    simpa [m] using e
  · rintro ⟨small,rfl⟩ j
    simp only [Function.comp_apply, map_intCast, Int.cast_add, Int.cast_natCast,
      map_add, map_natCast, ZMod.natCast_self, add_zero]

/-- Finite library of all masks whose every shift selects a multiple of p. -/
noncomputable def universal (p d : ℕ) [NeZero d] : Finset (ZMod d → Bool) := by
  classical
  exact Finset.univ.filter fun M => ∀ j : ℤ, (p : ℤ) ∣
    value ((target p).filter (fun a => M ((j + (a.1 : ℤ) : ℤ) : ZMod d)))

/-- A word with common stride g has exactly 2^g universally divisible masks;
two of these, the full and empty masks, always give trivial divisibility. -/
theorem universal_count (p d : ℕ) [NeZero d] (odd : Odd p) :
    (universal p d).card = 2^(common d (target p)) := by
  classical
  let g := common d (target p)
  have div : g ∣ d := common_dvd ..
  haveI : NeZero g := ⟨fun eq => by rw [eq, zero_dvd_iff] at div; exact NeZero.ne d div⟩
  let f := ZMod.castHom div (ZMod g)
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
    exact ⟨(a : ZMod d), map_intCast f a⟩
  have inj : Function.Injective (fun small : ZMod g → Bool => small ∘ f) := by
    intro A B eq
    funext x
    obtain ⟨y,rfl⟩ := onto x
    exact congrFun eq y
  have sets : universal p d = Finset.univ.image (fun small : ZMod g → Bool => small ∘ f) := by
    ext M
    simp only [universal, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ((classification odd _ (lift_period M)).trans (pullback div M)).trans
      ⟨fun ⟨small, eq⟩ => ⟨small, eq.symm⟩, fun ⟨small, eq⟩ => ⟨small, eq.symm⟩⟩
  rw [sets, Finset.card_image_of_injective _ inj, Finset.card_univ]
  simp [g]

end PrimeFactors.SignedDigitSubsetMask
