import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-! Exact interval histograms for a congruence with a short list of excluded
divisors. Only the endpoints enter the recursively evaluated expression. -/
namespace PrimeFactors.PascalIntervalHistogram
open Finset

/-- Count a residue class in the half-open interval (lo, hi] by two floors. -/
noncomputable def floors (lo hi m r : ℕ) : ℤ :=
  max (⌊((hi : ℚ)-r)/m⌋ - ⌊((lo : ℚ)-r)/m⌋) 0

/-- Combine the observed class with a divisibility constraint. -/
noncomputable def term (lo hi m r d : ℕ) : ℤ :=
  if h : r ≡ 0 [MOD m.gcd d] then
    floors lo hi (m.lcm d) (Nat.chineseRemainder' h)
  else 0

private theorem term_eq (lo hi m r d : ℕ) (hm : 0<m) (hd : 0<d) :
    term lo hi m r d = (((Ioc lo hi).filter (fun x => x ≡ r [MOD m] ∧ d∣x)).card : ℤ) := by
  classical
  unfold term
  split_ifs with h
  · let z := Nat.chineseRemainder' h
    have same : ((Ioc lo hi).filter (fun x => x ≡ r [MOD m] ∧ d∣x)) =
        (Ioc lo hi).filter (fun x => x ≡ (z:ℕ) [MOD m.lcm d]) := by
      ext x
      simp only [mem_filter, and_congr_right_iff]
      intro _
      constructor
      · rintro ⟨eq,dvd⟩
        exact Nat.mod_lcm (eq.trans z.property.1.symm)
          ((Nat.modEq_zero_iff_dvd.mpr dvd).trans z.property.2.symm)
      · intro eq
        exact ⟨(eq.of_dvd (Nat.dvd_lcm_left ..)).trans z.property.1,
          Nat.modEq_zero_iff_dvd.mp ((eq.of_dvd (Nat.dvd_lcm_right ..)).trans z.property.2)⟩
    rw [same]
    exact (Nat.Ioc_filter_modEq_card lo hi (Nat.lcm_pos hm hd) z).symm
  · have empty : ((Ioc lo hi).filter (fun x => x ≡ r [MOD m] ∧ d∣x)) = ∅ := by
      apply eq_empty_of_forall_not_mem
      intro x hx
      obtain ⟨eq,dvd⟩ := (mem_filter.mp hx).2
      exact h ((eq.symm.of_dvd (Nat.gcd_dvd_left ..)).trans
        ((Nat.modEq_zero_iff_dvd.mpr dvd).of_dvd (Nat.gcd_dvd_right ..)))
    simp [empty]

/-- Every new exclusion doubles the number of floor terms, independently
of the number of integers in the original interval. -/
def sieve (base : ℕ → ℤ) (d : ℕ) : List ℕ → ℤ
  | [] => base d
  | p :: ps => sieve base d ps - sieve base (d.lcm p) ps

private noncomputable def counted (lo hi m r d : ℕ) (ps : List ℕ) : Finset ℕ :=
  (Ioc lo hi).filter (fun x => x ≡ r [MOD m] ∧ d∣x ∧ ∀ p∈ps, ¬p∣x)

theorem sieve_exact (lo hi m r : ℕ) (hm : 0<m) (d : ℕ) (hd : 0<d) (ps : List ℕ)
    (pos : ∀ p∈ps,0<p) :
    sieve (term lo hi m r) d ps = ((counted lo hi m r d ps).card : ℤ) := by
  classical
  induction ps generalizing d with
  | nil => simpa [sieve,counted] using term_eq lo hi m r d hm hd
  | cons p ps ih =>
    have hp := pos p (by simp)
    have tail (u) (hu : u∈ps) := pos u (List.mem_cons_of_mem _ hu)
    let S := counted lo hi m r d ps
    have yes : S.filter (p∣·) = counted lo hi m r (d.lcm p) ps := by
      ext x
      simp only [S,counted,mem_filter,Nat.lcm_dvd_iff]
      tauto
    have no : S.filter (fun x => ¬p∣x) = counted lo hi m r d (p::ps) := by
      ext x
      simp only [S,counted,mem_filter,List.forall_mem_cons]
      tauto
    have split := filter_card_add_filter_neg_card_eq_card (s:=S) (p∣·)
    rw [yes,no] at split
    rw [sieve,ih d hd tail,ih _ (Nat.lcm_pos hd hp) tail]
    dsimp [S] at split
    omega

/-- Bucket size for a nonzero factor class after all other divisors are
excluded. Both endpoints and repeated or non-coprime exclusions are allowed. -/
theorem histogram (lo hi m r : ℕ) (hm : 0<m) (ps : List ℕ) (pos : ∀ p∈ps,0<p) :
    sieve (term lo hi m r) 1 ps =
      (((Ioc lo hi).filter (fun x => x ≡ r [MOD m] ∧ ∀ p∈ps, ¬p∣x)).card : ℤ) := by
  simpa only [counted,one_dvd,true_and] using sieve_exact lo hi m r hm 1 (by decide) ps pos

/-- Combine oddness with the trial residue once, before sieving the other primes. -/
noncomputable def oddCount (lo hi m r : ℕ) (odd : Odd m) (ps : List ℕ) : ℤ :=
  sieve (term lo hi (2*m) (Nat.chineseRemainder odd.coprime_two_left 1 r)) 1 ps

theorem oddCount_eq (lo hi m r : ℕ) (hm : 0<m) (odd : Odd m) (ps : List ℕ)
    (pos : ∀ p∈ps,0<p) :
    oddCount lo hi m r odd ps =
      (((Ioc lo hi).filter (fun x => Odd x ∧ x%m=r%m ∧ ∀ p∈ps, ¬p∣x)).card : ℤ) := by
  let z := Nat.chineseRemainder odd.coprime_two_left 1 r
  rw [oddCount, histogram lo hi (2*m) z (by positivity) ps pos]
  congr 2
  ext x
  simp only [mem_filter,and_congr_right_iff]
  intro _
  have localEq : x ≡ z [MOD 2*m] ↔ Odd x ∧ x%m=r%m := by
    rw [←Nat.modEq_and_modEq_iff_modEq_mul odd.coprime_two_left]
    have parity : x ≡ 1 [MOD 2] ↔ Odd x := by
      rw [Nat.odd_iff]
      rfl
    constructor
    · rintro ⟨h,k⟩
      exact ⟨parity.mp (h.trans z.property.1),k.trans z.property.2⟩
    · rintro ⟨h,k⟩
      exact ⟨(parity.mpr h).trans z.property.1.symm,
        (show x ≡ r [MOD m] from k).trans z.property.2.symm⟩
  rw [localEq]
  tauto

/-- Sum the counts for all local residues that give the observed label.
This equals the size of the bucket obtained by scanning the eligible interval. -/
theorem label_count (lo hi m : ℕ) (hm : 0<m) (odd : Odd m) (ps : List ℕ)
    (pos : ∀ p∈ps,0<p) (label : ℕ → ℕ) (c : ℕ) :
    (∑ r ∈ (Ico 1 m).filter (fun r => label r=c), oddCount lo hi m r odd ps) =
      (((Ioc lo hi).filter (fun x => Odd x ∧ x%m ≠ 0 ∧ label (x%m)=c ∧
        ∀ p∈ps, ¬p∣x)).card : ℤ) := by
  classical
  let S := (Ioc lo hi).filter (fun x => Odd x ∧ x%m ≠ 0 ∧ label (x%m)=c ∧ ∀ p∈ps, ¬p∣x)
  let R := (Ico 1 m).filter (fun r => label r=c)
  have maps : Set.MapsTo (fun x : ℕ => x%m) S R := by
    intro x hx
    obtain ⟨_,nz,eq,_⟩ := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.pos_of_ne_zero nz,Nat.mod_lt _ hm⟩,eq⟩
  have each (r) (hr : r∈R) : oddCount lo hi m r odd ps =
      ((S.filter (fun x => x%m=r)).card : ℤ) := by
    obtain ⟨bound,eq⟩ := mem_filter.mp hr
    obtain ⟨low,high⟩ := mem_Ico.mp bound
    rw [oddCount_eq lo hi m r hm odd ps pos,Nat.mod_eq_of_lt high]
    congr 2
    ext x
    simp only [S,mem_filter]
    constructor
    · rintro ⟨inside,od,at_r,clean⟩
      exact ⟨⟨inside,od,by omega,at_r ▸ eq,clean⟩,at_r⟩
    · rintro ⟨⟨inside,od,_,_,clean⟩,at_r⟩
      exact ⟨inside,od,at_r,clean⟩
  change (∑ r ∈ R, _)=(S.card : ℤ)
  rw [sum_congr rfl each,←Nat.cast_sum,←card_eq_sum_card_fiberwise maps]

end PrimeFactors.PascalIntervalHistogram
