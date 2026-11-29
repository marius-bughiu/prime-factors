import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

/-!
# Frequencies of periodically weighted columns

Each period m uses only m-th roots of unity. Grouping equal frequencies across
periods gives a single expansion on at most the sum of the periods, even when
their common multiple is much larger.
-/
namespace PrimeFactors.PeriodicColumnSpectrum
open Finset

private theorem single_period {m : ℕ} (pos : 0<m) (f : ℕ → ℂ) :
    ∃ (T : Finset ℂ) (a : ℂ → ℂ), T.card ≤ m ∧
      (∀ z ∈ T, z^m=1) ∧ ∀ k : ℕ, f (k%m) = ∑ z ∈ T, a z*z^k := by
  classical
  letI : NeZero m := ⟨pos.ne'⟩
  obtain ⟨b,hb⟩ := (ZMod.dft (N:=m) (E:=ℂ)).surjective (fun y => f y.val)
  let node (j : ZMod m) := ZMod.stdAddChar (-j)
  have inj : Function.Injective node := ZMod.injective_stdAddChar.comp neg_injective
  refine ⟨univ.image node,fun z => b (Function.invFun node z),
    card_image_le.trans_eq (by simp [ZMod.card]),?_,?_⟩
  · intro z hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    simp only [node, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self,
      zero_mul, AddChar.map_zero_eq_one]
  intro k
  have eq := congrFun hb (k : ZMod m)
  simp only [ZMod.dft_apply, ZMod.val_natCast, smul_eq_mul] at eq
  rw [←eq,sum_image inj.injOn]
  apply sum_congr rfl
  intro j _
  dsimp only
  rw [Function.leftInverse_invFun inj j, mul_comm (b j)]
  congr 1
  dsimp only [node]
  rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul]
  congr 1
  ring

private theorem pad {T U : Finset ℂ} (sub : T ⊆ U) (a : ℂ → ℂ) (k : ℕ) :
    ∑ z ∈ U, (if z ∈ T then a z else 0)*z^k = ∑ z ∈ T, a z*z^k := by
  classical
  simp only [ite_mul,zero_mul,←sum_filter]
  congr 1
  ext z
  simp only [mem_filter]
  exact ⟨And.right,fun hz => ⟨sub hz,hz⟩⟩

/-- A sum of arbitrary residue tables uses at most the sum of their periods
in distinct complex frequencies. Each frequency is a root of one of those periods. -/
theorem expansion (P : Finset ℕ) (f : ℕ → ℕ → ℂ) (pos : ∀ m ∈ P, 0 < m) :
    ∃ (T : Finset ℂ) (a : ℂ → ℂ), T.card ≤ ∑ m ∈ P, m ∧
      (∀ z ∈ T, ∃ m ∈ P, z^m=1) ∧
      ∀ k : ℕ, ∑ m ∈ P, f m (k%m) = ∑ z ∈ T, a z*z^k := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨∅, fun _ => 0, by simp, by simp, by simp⟩
  | @insert m S hm ih =>
    obtain ⟨U,b,cu,ru,eu⟩ := ih (fun n hn => pos n (mem_insert_of_mem hn))
    obtain ⟨T,a,ct,rt,et⟩ := single_period (pos m (mem_insert_self ..)) (f m)
    refine ⟨T ∪ U, fun z => (if z ∈ T then a z else 0)+(if z ∈ U then b z else 0),
      ?_,?_,?_⟩
    · rw [sum_insert hm]
      exact (card_union_le T U).trans (Nat.add_le_add ct cu)
    · intro z hz
      rcases mem_union.mp hz with ht|hu
      · exact ⟨m,mem_insert_self ..,rt z ht⟩
      · obtain ⟨n,ns,root⟩ := ru z hu
        exact ⟨n,mem_insert_of_mem ns,root⟩
    · intro k
      simp only [sum_insert hm,et,eu,add_mul,sum_add_distrib]
      rw [pad subset_union_left, pad subset_union_right]

/-- Uniform bound by B² for any subset of the periods 1 through B. -/
theorem decompose {B : ℕ} (P : Finset ℕ) (f : ℕ → ℕ → ℂ)
    (bounded : ∀ m ∈ P, 0 < m ∧ m ≤ B) :
    ∃ (T : Finset ℂ) (a : ℂ → ℂ), T.card ≤ B^2 ∧
      (∀ z ∈ T, ∃ m ∈ P, z^m=1) ∧
      ∀ k : ℕ, ∑ m ∈ P, f m (k%m) = ∑ z ∈ T, a z*z^k := by
  obtain ⟨T,a,ct,rt,rep⟩ := expansion P f (fun m hm => (bounded m hm).1)
  have sub : P ⊆ Icc 1 B := fun m hm => mem_Icc.mpr (bounded m hm)
  have cP : P.card ≤ B := (card_le_card sub).trans_eq (by simp)
  have mass : ∑ m ∈ P, m ≤ P.card * B := by
    simpa using (sum_le_sum (g:=fun _ => B) (fun m hm => (bounded m hm).2))
  exact ⟨T,a,ct.trans (mass.trans (by rw [pow_two]; exact Nat.mul_le_mul_right B cP)),rt,rep⟩

/-- Sampling residue tables on affine progressions preserves the frequency
bound. The offsets and steps may be chosen separately for each period. -/
theorem affine {B : ℕ} (P : Finset ℕ) (f : ℕ → ℕ → ℂ) (u v : ℕ → ℕ)
    (bounded : ∀ m ∈ P, 0 < m ∧ m ≤ B) :
    ∃ (T : Finset ℂ) (a : ℂ → ℂ), T.card ≤ B^2 ∧
      (∀ z ∈ T, ‖z‖ = 1 ∧ ∃ m ∈ P, z^m=1) ∧
      ∀ k : ℕ, ∑ m ∈ P, f m ((u m + v m*k)%m) = ∑ z ∈ T, a z*z^k := by
  let g (m j : ℕ) := f m ((u m + v m*j)%m)
  obtain ⟨T,a,ct,roots,rep⟩ := decompose P g bounded
  refine ⟨T,a,ct,?_,?_⟩
  · intro z hz
    obtain ⟨m,hm,root⟩ := roots z hz
    exact ⟨Complex.norm_eq_one_of_pow_eq_one root (bounded m hm).1.ne',m,hm,root⟩
  intro k
  rw [←rep]
  apply sum_congr rfl
  intro m _
  exact congrArg (f m) (((Nat.mod_modEq k m).mul_left (v m)).add_left (u m)).symm

end PrimeFactors.PeriodicColumnSpectrum
