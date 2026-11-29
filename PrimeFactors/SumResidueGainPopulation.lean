import PrimeFactors.RamifiedSumResidue
import PrimeFactors.FactorSumCRT
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.Fintype.Units
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.SetTheory.Cardinal.Finite

/-! # Gain over the unit residues of a fixed product

Choose a unit u modulo m uniformly. Its partner is N/u modulo m; the sum of
those residues is supplied to the ramified decoder. This counts a finite
modular population and makes no distributional assumption about integer primes.
-/

namespace PrimeFactors.SumResidueGainPopulation

noncomputable section
open Finset RamifiedSumResidue
open scoped Classical

abbrev Places (m : ℕ) := ↥m.primeFactors

private instance placePrime {m : ℕ} (i : Places m) : Fact i.val.Prime :=
  ⟨(Nat.mem_primeFactors.mp i.property).1⟩

/-- An integer representative of u+N/u in the fixed product model. -/
def observed (N : ℕ) {m : ℕ} (u : (ZMod m)ˣ) : ℤ :=
  (u:ZMod m).valMinAbs+(N:ℤ)*(↑(u⁻¹):ZMod m).valMinAbs

def modelGain (N : ℕ) {m : ℕ} (u : (ZMod m)ˣ) := gain N m (observed N u)

private def crt {m : ℕ} (sf : Squarefree m) : ZMod m ≃+* (∀ i : Places m, ZMod i.val) :=
  let eq : (∏ i : Places m, i.val)=m :=
    (prod_coe_sort m.primeFactors id).trans (Nat.prod_primeFactors_of_squarefree sf)
  let cp : Pairwise (fun i j : Places m => i.val.Coprime j.val) :=
    fun _ _ ne => (Nat.coprime_primes Fact.out Fact.out).mpr (fun h => ne (Subtype.ext h))
  (ZMod.ringEquivCongr eq.symm).trans (ZMod.prodEquivPi Subtype.val cp)

def coordinates {m : ℕ} (sf : Squarefree m) : (ZMod m)ˣ ≃* (∀ i : Places m, (ZMod i.val)ˣ) :=
  (Units.mapEquiv (crt sf).toMulEquiv).trans MulEquiv.piUnits

private theorem coordinate_cast {m : ℕ} (sf : Squarefree m) (u : (ZMod m)ˣ) (i : Places m) :
    ((u:ZMod m).valMinAbs : ZMod i.val)=coordinates sf u i := by
  change _ = crt sf (u : ZMod m) i
  have eq := congrArg (crt sf) (ZMod.coe_valMinAbs (u:ZMod m))
  rw [map_intCast] at eq
  exact congrFun eq i

/-- A prime of the modulus divides the actual decoder gain if and only if the
chosen local first factor is a square root of the public product. -/
theorem selected_iff {m : ℕ} (sf : Squarefree m) (N : ℕ) (u : (ZMod m)ˣ) (i : Places m) :
    i.val ∣ modelGain N u ↔ (coordinates sf u i : ZMod i.val)^2=N := by
  let x := coordinates sf u i
  have dm := (Nat.mem_primeFactors.mp i.property).2.1
  rw [modelGain,gain,Nat.dvd_gcd_iff, and_iff_right dm,←Int.natCast_dvd,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [disc,observed,Int.cast_sub,Int.cast_pow,Int.cast_add,Int.cast_mul,Int.cast_ofNat,
    Int.cast_natCast,coordinate_cast sf, map_inv,Pi.inv_apply]
  change ((x:ZMod i.val)+N*(↑(x⁻¹):ZMod i.val))^2-4*N=0 ↔ (x:ZMod i.val)^2=N
  have factor : ((x:ZMod i.val)+N*(↑(x⁻¹):ZMod i.val))^2-4*N=
      ((x:ZMod i.val)-N*(↑(x⁻¹):ZMod i.val))^2 := by
    linear_combination 4*(N:ZMod i.val)*x.mul_inv
  rw [factor,sq_eq_zero_iff,sub_eq_zero]
  constructor
  · intro eq
    calc
      (x:ZMod i.val)^2 = x*(x:ZMod i.val) := pow_two _
      _ = x*(N*(↑(x⁻¹):ZMod i.val)) := congrArg ((x:ZMod i.val)*·) eq
      _ = N := by rw [mul_left_comm,x.mul_inv,mul_one]
  · rintro eq
    rw [←eq,pow_two,mul_assoc,x.mul_inv,mul_one]

noncomputable def hits (N ℓ : ℕ) [Fact ℓ.Prime] : Finset (ZMod ℓ)ˣ :=
  univ.filter (fun x : (ZMod ℓ)ˣ => (x:ZMod ℓ)^2=N)

/-- Number of choices of the local first factor which select the prime. -/
def rootCount (N ℓ : ℕ) := if IsSquare (N:ZMod ℓ) then 2 else 0

theorem hits_card {N ℓ : ℕ} [Fact ℓ.Prime] (odd : ℓ≠2) (unit : (N:ZMod ℓ)≠0) :
    (hits N ℓ).card=rootCount N ℓ := by
  have cast : (hits N ℓ).card=(squareRootsMod ℓ N).card := by
    apply card_bij (fun (x : (ZMod ℓ)ˣ) _ => (x:ZMod ℓ))
    · intro x hx
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨x.ne_zero,mem_univ _⟩,(mem_filter.mp hx).2⟩
    · exact fun _ _ _ _ eq => Units.ext eq
    · intro a ha
      obtain ⟨na,eq⟩ := mem_filter.mp ha
      exact ⟨Units.mk0 a (mem_erase.mp na).1,mem_filter.mpr ⟨mem_univ _,eq⟩,rfl⟩
  rw [cast,rootCount]
  split
  · exact card_squareRootsMod_of_square ℓ odd N unit ‹_›
  · exact card_squareRootsMod_of_nonsquare ℓ N ‹_›

private theorem local_mass {N ℓ : ℕ} [Fact ℓ.Prime] (odd : ℓ≠2) (unit : (N:ZMod ℓ)≠0) :
    (∑ x : (ZMod ℓ)ˣ, if (x:ZMod ℓ)^2=N then ℓ else 1) =
      (ℓ-1)*(if IsSquare (N:ZMod ℓ) then 3 else 1) := by
  have cnt := hits_card odd unit
  have both := filter_card_add_filter_neg_card_eq_card (s:=univ) (fun x : (ZMod ℓ)ˣ => (x:ZMod ℓ)^2=N)
  rw [card_univ,ZMod.card_units_eq_totient,Nat.totient_prime Fact.out] at both
  have large := (Fact.out : ℓ.Prime).two_le
  change (#(hits N ℓ)) + _ = _ at both
  rw [sum_ite]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  change (hits N ℓ).card*ℓ + _=_
  by_cases sq : IsSquare (N:ZMod ℓ)
  · simp only [rootCount,sq,if_true] at cnt
    rw [if_pos sq,cnt]
    rw [cnt] at both
    change 2*ℓ + (univ.filter (fun x : (ZMod ℓ)ˣ => ¬(x:ZMod ℓ)^2=N)).card = (ℓ-1)*3
    omega
  · simp only [rootCount,sq,if_false] at cnt
    rw [if_neg sq,cnt,zero_mul,zero_add,mul_one]
    rw [cnt,zero_add] at both
    exact both

private theorem local_inputs {m N : ℕ} (odd : m.Coprime 2) (co : m.Coprime N) (i : Places m) :
    i.val≠2 ∧ (N:ZMod i.val)≠0 := by
  have prime := (Nat.mem_primeFactors.mp i.property).1
  have dm := (Nat.mem_primeFactors.mp i.property).2.1
  have odd' := prime.coprime_iff_not_dvd.mp (odd.of_dvd_left dm)
  exact ⟨fun eq => odd' (eq ▸ dvd_rfl),fun z =>
    prime.coprime_iff_not_dvd.mp (co.of_dvd_left dm) ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp z)⟩

/-- The gain itself is the product of the selected primes, since m is squarefree. -/
theorem gain_product {m : ℕ} (sf : Squarefree m) (N : ℕ) (u : (ZMod m)ˣ) :
    modelGain N u =
      ∏ i : Places m, if (coordinates sf u i : ZMod i.val)^2=N then i.val else 1 := by
  let g := modelGain N u
  have gm : g∣m := gain_dvd_modulus ..
  have gsf := sf.squarefree_of_dvd gm
  have subset := Nat.primeFactors_mono gm sf.ne_zero
  have sel : m.primeFactors.filter (·∣g) = g.primeFactors := by
    ext x
    rw [mem_filter]
    constructor
    · rintro ⟨hx,d⟩
      exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hx).1,d,gsf.ne_zero⟩
    · exact fun h => ⟨subset h,(Nat.mem_primeFactors.mp h).2.1⟩
  simp_rw [←selected_iff sf N u]
  change g=∏ i : Places m,if i.val∣g then i.val else 1
  calc
    g = ∏ p ∈ m.primeFactors.filter (·∣g), p := by rw [sel,Nat.prod_primeFactors_of_squarefree gsf]
    _ = ∏ p ∈ m.primeFactors, if p∣g then p else 1 := prod_filter ..
    _ = _ := (prod_coe_sort _ _).symm

/-- The sum of the gains over all global units is the unit count times three
for each prime where the fixed product is a quadratic residue. -/
theorem gain_sum {m N : ℕ} [NeZero m] (sf : Squarefree m) (odd : m.Coprime 2) (co : m.Coprime N) :
    (∑ u : (ZMod m)ˣ, modelGain N u) =
      m.totient * 3^(univ.filter (fun i : Places m => IsSquare (N:ZMod i.val))).card := by
  let e := coordinates sf
  let W (i : Places m) (x : (ZMod i.val)ˣ) := if (x:ZMod i.val)^2=N then i.val else 1
  have sums (i : Places m) : (∑ x, W i x) = (i.val-1)*(if IsSquare (N:ZMod i.val) then 3 else 1) :=
    local_mass (local_inputs odd co i).1 (local_inputs odd co i).2
  have cards := Fintype.card_congr e.toEquiv
  have c (i : Places m) : Fintype.card (ZMod i.val)ˣ = i.val-1 :=
    (ZMod.card_units_eq_totient _).trans (Nat.totient_prime (Nat.mem_primeFactors.mp i.property).1)
  rw [Fintype.card_pi, ZMod.card_units_eq_totient] at cards
  simp only [c] at cards
  calc
    _ = ∑ u : (ZMod m)ˣ, ∏ i, W i (e u i) := sum_congr rfl (fun u _ => gain_product sf N u)
    _ = ∑ x : ∀ i : Places m, (ZMod i.val)ˣ, ∏ i, W i (x i) :=
      e.toEquiv.sum_comp (fun x : ∀ i : Places m, (ZMod i.val)ˣ => ∏ i, W i (x i))
    _ = ∏ i : Places m, ∑ x, W i x := (Fintype.prod_sum W).symm
    _ = ∏ i : Places m, (i.val-1)*(if IsSquare (N:ZMod i.val) then 3 else 1) :=
      prod_congr rfl (fun i _ => sums i)
    _ = _ := by
      rw [prod_mul_distrib,←cards,←prod_filter]
      simp

private theorem eligible_card (m N : ℕ) :
    (univ.filter (fun i : Places m => IsSquare (N:ZMod i.val))).card =
      (m.primeFactors.filter (fun p => IsSquare (N:ZMod p))).card := by
  apply card_bij (fun (i : Places m) _ => i.val)
  · exact fun i hi => mem_filter.mpr ⟨i.property,(mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ eq => Subtype.ext eq
  · intro p hp
    obtain ⟨hm,sq⟩ := mem_filter.mp hp
    exact ⟨⟨p,hm⟩,mem_filter.mpr ⟨mem_univ _,sq⟩,rfl⟩

/-- The fixed-product arithmetic mean is 3^r, where r counts the eligible primes. -/
theorem mean {m N : ℕ} [NeZero m] (sf : Squarefree m) (odd : m.Coprime 2) (co : m.Coprime N) :
    ((∑ u : (ZMod m)ˣ, modelGain N u : ℕ):ℚ)/m.totient =
      3^(m.primeFactors.filter (fun p => IsSquare (N:ZMod p))).card := by
  rw [gain_sum sf odd co,eligible_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos m)).ne')

private theorem local_pattern {N ℓ : ℕ} [Fact ℓ.Prime] (odd : ℓ≠2) (unit : (N:ZMod ℓ)≠0)
    (P : Prop) [Decidable P] :
    Nat.card {x : (ZMod ℓ)ˣ // (x:ZMod ℓ)^2=N ↔ P} =
      if P then rootCount N ℓ else ℓ-1-rootCount N ℓ := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  by_cases hp : P
  · simpa only [hp,iff_true,if_true] using hits_card odd unit
  · simp only [hp,iff_false,if_false]
    have both := filter_card_add_filter_neg_card_eq_card (s:=univ) (fun x : (ZMod ℓ)ˣ => (x:ZMod ℓ)^2=N)
    rw [card_univ,ZMod.card_units_eq_totient,Nat.totient_prime Fact.out] at both
    change (hits N ℓ).card + _ = _ at both
    rw [hits_card odd unit] at both
    omega

/-- Count every prescribed pattern of selected and unselected primes. Dividing
by φ(m) gives its exact probability for a uniform unit in the fixed-product model. -/
theorem pattern_count {m N : ℕ} (sf : Squarefree m) (odd : m.Coprime 2) (co : m.Coprime N)
    (S : Finset (Places m)) :
    Nat.card {u : (ZMod m)ˣ // ∀ i : Places m, i.val ∣ modelGain N u ↔ i∈S} =
      ∏ i : Places m, if i∈S then rootCount N i.val else i.val-1-rootCount N i.val := by
  let e := coordinates sf
  let A (i : Places m) (x : (ZMod i.val)ˣ) := (x:ZMod i.val)^2=N ↔ i∈S
  have card := Nat.card_congr (((e.toEquiv.subtypeEquiv
    (p:=fun u => ∀ i : Places m, i.val ∣ modelGain N u ↔ i∈S)
    (q:=fun x => ∀ i, A i (x i)) (fun u => forall_congr' (fun i =>
      iff_congr (selected_iff sf N u i) Iff.rfl))).trans (Equiv.subtypePiEquivPi (p:=A))))
  rw [card, Nat.card_pi]
  exact prod_congr rfl (fun i _ => local_pattern (local_inputs odd co i).1 (local_inputs odd co i).2 _)

/-- Number of global units giving a particular divisor d of m as their gain.
Every gain is such a divisor. Each prime contributes either its root count
or the number of nonroots, according to whether it divides d. -/
theorem exact_count {m N d : ℕ} (sf : Squarefree m) (odd : m.Coprime 2)
    (co : m.Coprime N) (dm : d∣m) :
    Nat.card {u : (ZMod m)ˣ // modelGain N u=d} =
      ∏ p ∈ m.primeFactors, if p∣d then rootCount N p else p-1-rootCount N p := by
  let S := univ.filter (fun i : Places m => i.val∣d)
  have same (u : (ZMod m)ˣ) :
      modelGain N u=d ↔ ∀ i : Places m, i.val ∣ modelGain N u ↔ i∈S := by
    simp only [S,mem_filter,mem_univ,true_and]
    constructor
    · rintro rfl; simp
    · intro sel
      let g := modelGain N u
      have gm : g∣m := gain_dvd_modulus ..
      have sg := sf.squarefree_of_dvd gm
      have sd := sf.squarefree_of_dvd dm
      have eq : g.primeFactors=d.primeFactors := by
        ext p
        by_cases pm : p∈m.primeFactors
        · rw [Nat.mem_primeFactors_of_ne_zero sg.ne_zero,Nat.mem_primeFactors_of_ne_zero sd.ne_zero]
          exact and_congr_right fun _ => sel ⟨p,pm⟩
        · have ng : p∉g.primeFactors := fun h => pm (Nat.primeFactors_mono gm sf.ne_zero h)
          have nd : p∉d.primeFactors := fun h => pm (Nat.primeFactors_mono dm sf.ne_zero h)
          simp only [ng,nd]
      exact (Nat.prod_primeFactors_of_squarefree sg).symm.trans
        (eq ▸ Nat.prod_primeFactors_of_squarefree sd)
  rw [Nat.card_congr (Equiv.subtypeEquivRight same),pattern_count sf odd co]
  simp only [S,mem_filter,mem_univ,true_and]
  exact prod_coe_sort m.primeFactors (fun p => if p∣d then rootCount N p else p-1-rootCount N p)

/-- In particular the no-gain count is the product of ℓ−3 at square product
residues and ℓ−1 at nonsquares. -/
theorem no_gain_count {m N : ℕ} (sf : Squarefree m) (odd : m.Coprime 2) (co : m.Coprime N) :
    Nat.card {u : (ZMod m)ˣ // modelGain N u=1} =
      ∏ p ∈ m.primeFactors, if IsSquare (N:ZMod p) then p-3 else p-1 := by
  rw [exact_count sf odd co (one_dvd _)]
  apply prod_congr rfl
  intro p hp
  have nd := (Nat.mem_primeFactors.mp hp).1.not_dvd_one
  simp only [nd,if_false,rootCount]
  split <;> omega

/-- A squarefree odd modulus can force a gain only at 3, and only for product
residue 1 there. -/
def baseline (m N : ℕ) : ℕ := if 3∣m ∧ N%3=1 then 3 else 1

private theorem one_three (N : ℕ) : (N:ZMod 3)=1 ↔ N%3=1 := by
  simpa only [Nat.cast_one] using ZMod.natCast_eq_natCast_iff' N 1 3

private theorem square_three {x : ZMod 3} (nz : x≠0) : IsSquare x ↔ x=1 := by
  constructor
  · rintro ⟨r,rfl⟩
    exact (by decide : ∀ r : ZMod 3, r*r≠0 → r*r=1) r nz
  · rintro rfl; exact ⟨1,by decide⟩

theorem three_selected {m : ℕ} (sf : Squarefree m) (N : ℕ) (u : (ZMod m)ˣ) :
    3∣modelGain N u ↔ 3∣m ∧ N%3=1 := by
  by_cases dm : 3∣m
  · let i : Places m := ⟨3,Nat.mem_primeFactors.mpr ⟨by decide,dm,sf.ne_zero⟩⟩
    have flag := selected_iff sf N u i
    change 3∣modelGain N u ↔ (coordinates sf u i:ZMod 3)^2=N at flag
    have all : ∀ a : ZMod 3, a≠0 → a^2=1 := by decide
    rw [flag,all _ (coordinates sf u i).ne_zero,eq_comm,one_three,and_iff_right dm]
  · have nd : ¬3∣modelGain N u := fun h => dm (h.trans (gain_dvd_modulus ..))
    simp [dm,nd]

theorem baseline_dvd {m : ℕ} (sf : Squarefree m) (N : ℕ) (u : (ZMod m)ˣ) :
    baseline m N ∣ modelGain N u := by
  unfold baseline
  split
  · exact (three_selected sf N u).mpr ‹_›
  · exact one_dvd _

/-- There is always a first-factor residue attaining the baseline. At every
prime above 3 a nonroot is available, and the CRT lets those choices coexist. -/
theorem baseline_attained {m N : ℕ} (sf : Squarefree m) (odd : m.Coprime 2)
    (co : m.Coprime N) : ∃ u : (ZMod m)ˣ, modelGain N u=baseline m N := by
  have dm : baseline m N∣m := by
    unfold baseline
    split
    · exact (‹3∣m ∧ _›).1
    · exact one_dvd _
  have pos : 0<Nat.card {u : (ZMod m)ˣ // modelGain N u=baseline m N} := by
    rw [exact_count sf odd co dm]
    apply Finset.prod_pos
    intro p hp
    have localProps := local_inputs odd co (⟨p,hp⟩ : Places m)
    have prime := (Nat.mem_primeFactors.mp hp).1
    by_cases eq : p=3
    · subst p
      have inM := (Nat.mem_primeFactors.mp hp).2.1
      have sq : IsSquare (N:ZMod 3) ↔ N%3=1 :=
        (square_three localProps.2).trans (one_three N)
      by_cases one : N%3=1
      · simp [baseline,inM,one,rootCount,sq.mpr one]
      · have ns : ¬IsSquare (N:ZMod 3) := fun z => one (sq.mp z)
        simp [baseline,inM,one,rootCount,ns]
    · have ge : 4≤p := by have := prime.two_le; have := localProps.1; change p≠2 at this; omega
      have small : baseline m N≤3 := by unfold baseline; split <;> decide
      have bp : 0<baseline m N := by unfold baseline; split <;> decide
      have nd : ¬p∣baseline m N := fun h => by have := Nat.le_of_dvd bp h; omega
      rw [if_neg nd,rootCount]
      split <;> omega
  obtain ⟨⟨u,hu⟩⟩ := (Nat.card_pos_iff.mp pos).1
  exact ⟨u,hu⟩

theorem minimum {m N : ℕ} (sf : Squarefree m) (odd : m.Coprime 2) (co : m.Coprime N) :
    IsLeast (Set.range fun u : (ZMod m)ˣ => modelGain N u) (baseline m N) := by
  refine ⟨baseline_attained sf odd co,?_⟩
  rintro v ⟨u,rfl⟩
  exact Nat.le_of_dvd (gain_pos N (Nat.pos_of_ne_zero sf.ne_zero) _) (baseline_dvd sf N u)

theorem three_attained_iff {m N : ℕ} (sf : Squarefree m) (odd : m.Coprime 2) (co : m.Coprime N) :
    (∃ u : (ZMod m)ˣ, modelGain N u=3) ↔ 3∣m ∧ N%3=1 := by
  constructor
  · rintro ⟨u,eq⟩
    exact (three_selected sf N u).mp (eq ▸ dvd_rfl)
  · intro flag
    simpa only [baseline,if_pos flag] using baseline_attained sf odd co

theorem one_attained_iff {m N : ℕ} (sf : Squarefree m) (odd : m.Coprime 2) (co : m.Coprime N) :
    (∃ u : (ZMod m)ˣ, modelGain N u=1) ↔ ¬(3∣m ∧ N%3=1) := by
  constructor
  · rintro ⟨u,eq⟩ flag
    have dvd := (three_selected sf N u).mpr flag
    rw [eq] at dvd
    exact (by decide : ¬3∣1) dvd
  · intro flag
    simpa only [baseline,if_neg flag] using baseline_attained sf odd co

/-- Among odd primes coprime to N the product has a unique admissible sum
exactly modulo 3 for N≡2 mod 3. -/
theorem unique_sum_iff {p N : ℕ} [Fact p.Prime] (odd : p≠2) (unit : (N:ZMod p)≠0) :
    (factorSumResidues p (N:ZMod p)).card=1 ↔ p=3 ∧ N%3=2 := by
  have ge := (Fact.out : p.Prime).two_le
  by_cases eq : p=3
  · subst p
    have nonzero : N%3≠0 := fun h => unit (by
      simpa only [Nat.cast_zero] using (ZMod.natCast_eq_natCast_iff' N 0 3).mpr h)
    have sq := (square_three unit).trans (one_three N)
    by_cases one : N%3=1
    · rw [card_factorSumResidues_of_square 3 (by decide) _ unit (sq.mpr one)]
      omega
    · rw [card_factorSumResidues_of_nonsquare 3 _ unit (fun h => one (sq.mp h))]
      omega
  · have notfour : p≠4 := fun eq => (by decide : ¬Nat.Prime 4) (eq ▸ (Fact.out : p.Prime))
    have large : 5≤p := by omega
    by_cases sq : IsSquare (N:ZMod p)
    · rw [card_factorSumResidues_of_square p odd _ unit sq]
      omega
    · rw [card_factorSumResidues_of_nonsquare p _ unit sq]
      omega

theorem forced_zero {N : ℕ} (two : N%3=2) (s : ZMod 3) :
    AdmissibleSum (N:ZMod 3) s ↔ s=0 := by
  have eq : (N:ZMod 3)=2 := (ZMod.natCast_eq_natCast_iff' N 2 3).mpr two
  rw [eq]
  exact (by unfold AdmissibleSum; decide : ∀ s : ZMod 3, AdmissibleSum 2 s ↔ s=0) s

/-- After a sum has been observed modulo m, every admissible sum at a coprime
additional modulus can occur jointly in the modular product model. -/
theorem missing_component {m k N : ℕ} (away : m.Coprime k) (s : ZMod m) (t : ZMod k)
    (obs : AdmissibleSum (N:ZMod m) s) :
    (∃ S : ZMod (m*k), AdmissibleSum (N:ZMod (m*k)) S ∧
      ZMod.chineseRemainder away S=(s,t)) ↔ AdmissibleSum (N:ZMod k) t := by
  let e := ZMod.chineseRemainder away
  have cast : e (N:ZMod (m*k))=((N:ZMod m),(N:ZMod k)) := map_natCast e N
  constructor
  · rintro ⟨S,ok,v⟩
    have parts := (admissibleSum_crt_iff away _ S).mp ok
    change e S=(s,t) at v
    change AdmissibleSum (e N).1 (e S).1 ∧ AdmissibleSum (e N).2 (e S).2 at parts
    rw [cast,v] at parts
    exact parts.2
  · intro ok
    refine ⟨e.symm (s,t),(admissibleSum_crt_iff away _ _).mpr ?_,e.apply_symm_apply _⟩
    change AdmissibleSum (e N).1 (e (e.symm (s,t))).1 ∧ AdmissibleSum (e N).2 (e (e.symm (s,t))).2
    rw [e.apply_symm_apply,cast]
    exact ⟨obs,ok⟩

/-- The number of new sum residues compatible with a supplied sum at a
coprime modulus equals the full local count at the new prime. -/
theorem missing_count {m p N : ℕ} [Fact p.Prime] (away : m.Coprime p) (s : ZMod m)
    (obs : AdmissibleSum (N:ZMod m) s) (unit : (N:ZMod p)≠0) :
    Nat.card {t : ZMod p // ∃ S : ZMod (m*p), AdmissibleSum (N:ZMod (m*p)) S ∧
      ZMod.chineseRemainder away S=(s,t)} = (factorSumResidues p (N:ZMod p)).card :=
  (Nat.card_congr (Equiv.subtypeEquivRight (fun t => missing_component away s t obs))).trans
    (card_admissibleSum_eq p _ unit)

theorem missing_at_least_two {m p N : ℕ} [Fact p.Prime] (large : 5≤p) (away : m.Coprime p)
    (s : ZMod m) (obs : AdmissibleSum (N:ZMod m) s) (unit : (N:ZMod p)≠0) :
    2≤Nat.card {t : ZMod p // ∃ S : ZMod (m*p), AdmissibleSum (N:ZMod (m*p)) S ∧
      ZMod.chineseRemainder away S=(s,t)} := by
  rw [missing_count away s obs unit]
  by_cases sq : IsSquare (N:ZMod p)
  · rw [card_factorSumResidues_of_square p (by omega) _ unit sq]; omega
  · rw [card_factorSumResidues_of_nonsquare p _ unit sq]; omega

/-- For the decoder's 22,879 example the 48 unit choices split equally between
gain 3 and gain 15. Their mean is 9. The supplied pair gave gain 15. -/
theorem example_fixed :
    Fintype.card (ZMod 105)ˣ=48 ∧ (∑ u : (ZMod 105)ˣ, modelGain 22879 u)=432 ∧
    Nat.card {u : (ZMod 105)ˣ // modelGain 22879 u=1}=0 ∧
    Nat.card {u : (ZMod 105)ˣ // modelGain 22879 u=3}=24 ∧
    Nat.card {u : (ZMod 105)ˣ // modelGain 22879 u=15}=24 := by
  have sf : Squarefree (105:ℕ) := by
    change Squarefree (3*(5*7):ℕ)
    rw [Nat.squarefree_mul (by decide),Nat.squarefree_mul (by decide)]
    exact ⟨(by decide : Nat.Prime 3).prime.squarefree,(by decide : Nat.Prime 5).prime.squarefree,
      (by decide : Nat.Prime 7).prime.squarefree⟩
  have odd : Nat.Coprime 105 2 := by decide
  have co : Nat.Coprime 105 22879 := by decide +kernel
  have primes : (105:ℕ).primeFactors={3,5,7} := by
    change (3*(5*7):ℕ).primeFactors=_
    rw [Nat.primeFactors_mul (by decide) (by decide),Nat.primeFactors_mul (by decide) (by decide),
      Nat.Prime.primeFactors (by decide : Nat.Prime 3), Nat.Prime.primeFactors (by decide : Nat.Prime 5),
      Nat.Prime.primeFactors (by decide : Nat.Prime 7)]
    decide
  have sq₃ : IsSquare (22879:ZMod 3) := ⟨1,by decide⟩
  have sq₅ : IsSquare (22879:ZMod 5) := ⟨2,by decide⟩
  have ns₇ : ¬IsSquare (22879:ZMod 7) := by
    rintro ⟨r,h⟩
    exact (by decide : ∀ x : ZMod 7, (22879:ZMod 7) ≠ x*x) r h
  have φ : Nat.totient 105=48 := by decide +kernel
  refine ⟨(ZMod.card_units_eq_totient _).trans φ,?_,?_,?_,?_⟩
  · rw [gain_sum sf odd co,eligible_card,primes,φ]
    norm_num [filter_insert,filter_singleton,sq₃,sq₅,ns₇]
  · rw [no_gain_count sf odd co,primes]
    simp [sq₃,sq₅,ns₇]
  · rw [exact_count sf odd co (by decide : 3∣105),primes]
    norm_num [rootCount,sq₃,sq₅,ns₇]
  · rw [exact_count sf odd co (by decide : 15∣105),primes]
    norm_num [rootCount,sq₃,sq₅,ns₇]

end
end PrimeFactors.SumResidueGainPopulation
