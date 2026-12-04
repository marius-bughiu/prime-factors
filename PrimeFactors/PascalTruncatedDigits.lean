import PrimeFactors.PascalHigherDigits
import PrimeFactors.PascalSubsetDenominator

/-! A common denominator for products of at most r distinct entries is
enough to exclude every raw Pascal digit through position r. -/
noncomputable section
namespace PrimeFactors.PascalTruncatedDigits

open Finset Polynomial PascalHigherDigits PascalHarmonicLifts
open scoped Polynomial
open private next_window ratio from PrimeFactors.PascalHigherDigits

/-- Only subsets small enough to affect the requested digit enter. -/
def Clears (v r D : ℕ) : Prop :=
  ∀ S ⊆ Icc 1 v, S.card≤r → (∏ j∈S, j)∣D

/-- The r-th power of the usual interval LCM always suffices. -/
theorem lcm_power (v r : ℕ) : Clears v r (((Icc 1 v).lcm id)^r) := by
  intro S sub size
  let L := (Icc 1 v).lcm id
  have div : (∏ j∈S,j) ∣ ∏ _j∈S,L := Finset.prod_dvd_prod_of_dvd _ _ (fun j hj => dvd_lcm (sub hj))
  exact (by simpa only [prod_const] using div : (∏ j∈S,j)∣L^S.card).trans (Nat.pow_dvd_pow _ size)

private theorem degree (k : ℕ) : (window 0 k).natDegree≤k := by
  induction k with
  | zero => simp [window]
  | succ k ih =>
    rw [next_window (Nat.zero_le k)]
    exact natDegree_mul_le.trans (Nat.add_le_add ih (by compute_degree))

private theorem prefix_dvd {v r D k i : ℕ} (clear : Clears v r D) (kv : k≤v) (ir : i≤r) :
    (k.factorial:ℤ) ∣ (D:ℤ)*(window 0 k).coeff i := by
  by_cases ik : i≤k
  · rw [symmetric_coeff (by omega : i≤k-0),mul_sum]
    apply dvd_sum
    intro t ht
    obtain ⟨sub,card⟩:=mem_powersetCard.mp ht
    let omitted:=Ico 0 k \ t
    let succ : ℕ ↪ ℕ := ⟨Nat.succ,Nat.succ_injective⟩
    have incl : omitted.map succ ⊆ Icc 1 v := by
      intro j hj
      obtain ⟨x,hx,rfl⟩:=mem_map.mp hj
      have := (mem_Ico.mp (mem_sdiff.mp hx).1).2
      change x+1 ∈ Icc 1 v
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    have sz : (omitted.map succ).card≤r := by
      rw [card_map,card_sdiff sub,card,Nat.card_Ico]
      omega
    have div := clear _ incl sz
    rw [prod_map] at div
    have div' : (∏ j∈omitted, (j+1))∣D := by simpa [succ,Nat.succ_eq_add_one] using div
    have partition : (∏ j∈omitted, (j+1))*(∏ j∈t, (j+1))=k.factorial := by
      rw [prod_sdiff sub,←Finset.prod_range_add_one_eq_factorial,Nat.Ico_zero_eq_range]
    have whole := Nat.mul_dvd_mul_right div' (∏ j∈t,(j+1))
    rw [partition] at whole
    exact_mod_cast whole
  · rw [coeff_eq_zero_of_natDegree_lt ((degree k).trans_lt (by omega)),mul_zero]
    exact dvd_zero _

private theorem label_dvd {u v r D i : ℕ} (order : u≤v) (clear : Clears v r D) (ir : i≤r) :
    (v.factorial:ℤ) ∣ (D:ℤ)*term (difference u v) i := by
  have hi := prefix_dvd clear (le_refl v) ir
  obtain ⟨b,hb⟩:=prefix_dvd clear order ir
  have ratio_eq := ratio order
  obtain ⟨a,ha⟩:=hi
  refine ⟨(-1:ℤ)^i*(a-b),?_⟩
  simp only [term,difference,coeff_sub,coeff_C_mul]
  linear_combination ((-1:ℤ)^i)*ha -
    ((-1:ℤ)^i)*((v.factorial/u.factorial:ℕ):ℤ)*hb - ((-1:ℤ)^i)*b*ratio_eq

/-- Integer labels at the chosen precision. -/
noncomputable def label (u v D i : ℕ) : ℤ :=
  (D:ℤ)*term (difference u v) i/(v.factorial:ℤ)

theorem label_exact {u v r D i : ℕ} (order : u≤v) (clear : Clears v r D) (ir : i≤r) :
    (v.factorial:ℤ)*label u v D i=(D:ℤ)*term (difference u v) i := by
  rw [label,Int.mul_ediv_cancel' (label_dvd order clear ir)]

theorem label_bound {u v r D i : ℕ} (order : u≤v) (clear : Clears v r D) (ir : i≤r) :
    |label u v D i|≤((v+1:ℕ):ℤ)*D := by
  have e := congrArg abs (label_exact order clear ir)
  simp only [abs_mul,abs_of_nonneg (Int.natCast_nonneg v.factorial),abs_of_nonneg (Int.natCast_nonneg D)] at e
  have bound := mul_le_mul_of_nonneg_left (coefficient_bound order i) (Int.natCast_nonneg D)
  rw [Nat.factorial_succ,Nat.cast_mul] at bound
  have positive : (0:ℤ)<v.factorial := by exact_mod_cast Nat.factorial_pos v
  apply (mul_le_mul_left positive).mp
  calc
    (v.factorial:ℤ)*|label u v D i| = _ := e
    _ ≤ _ := bound
    _ = _ := by ring

noncomputable def low (N : ℤ) (f : ℕ→ℤ) (s : ℕ) := ∑ j∈range s, N^j*f j

private theorem split (N : ℤ) (f : ℕ→ℤ) (s : ℕ) :
    low N f (s+1)=f 0+N*low N (fun j=>f (j+1)) s := by
  unfold low
  rw [sum_range_succ',mul_sum]
  simp only [pow_zero,one_mul]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [pow_succ']
  ring

/-- A direct congruence at precision N^(r+1). Only v! needs to be a
unit to cancel the high coefficients of the complete integer polynomial. -/
theorem residue {N u v r D : ℕ} (np : 0<N) (order : u≤v) (clear : Clears v r D)
    (unit : IsCoprime (N:ℤ) (v.factorial:ℤ)) :
    (N:ℤ)^(r+1) ∣ (D:ℤ)*(signed N v-signed N u)-low N (label u v D) (r+1) := by
  let F:=difference u v
  have scaled : (v.factorial:ℤ)*low N (label u v D) (r+1) =
      (D:ℤ)*low N (term F) (r+1) := by
    unfold low
    rw [mul_sum,mul_sum]
    exact sum_congr rfl (fun j hj=>by
      have eq := label_exact order clear (Nat.le_of_lt_succ (mem_range.mp hj))
      change (v.factorial:ℤ)*((N:ℤ)^j*label u v D j)=(D:ℤ)*((N:ℤ)^j*term (difference u v) j)
      linear_combination (N:ℤ)^j*eq)
  apply unit.pow_left.dvd_of_dvd_mul_left
  refine ⟨D*layer F N (r+1),?_⟩
  have all := (exact_difference np order).trans (expansion F N (r+1))
  change (v.factorial:ℤ)*_=(N:ℤ)^(r+1)*(D*layer F N (r+1))
  change (v.factorial:ℤ)*_ = low N (term F) (r+1)+(N:ℤ)^(r+1)*layer F N (r+1) at all
  linear_combination (D:ℤ)*all-scaled

/-- Read the low digits from their modular polynomial expansion. The
incoming carry lies in [0,D], including after any number of steps. -/
private theorem digit_zero {N D B p : ℤ} (np : 0<N) (dp : 0≤D) (unit : IsCoprime N D)
    (pn : p∣N) (small : B+D<p) (pN : p≤N) {s i : ℕ} {A h k : ℤ} {f : ℕ→ℤ}
    (eq : D*A+h=low N f s+N^s*k) (lo : 0≤h) (up : h≤D)
    (bound : ∀ j<s, |f j|≤B) (depth : i<s) (hit : p∣digit A N i) : digit A N i=0 := by
  induction s generalizing A h i f with
  | zero => omega
  | succ s ih =>
    let T:=low N (fun j=>f (j+1)) s+N^s*k
    let h' := T-D*(A/N)
    have decomp := Int.emod_add_ediv A N
    rw [split,pow_succ'] at eq
    have next : D*(A%N)=f 0-h+N*h' := by
      dsimp [h',T]
      linear_combination eq+D*decomp
    have lower := mul_nonneg dp (Int.emod_nonneg A np.ne')
    have upper := mul_le_mul_of_nonneg_left (show A%N≤N-1 by have := Int.emod_lt_of_pos A np;omega) dp
    obtain ⟨a,b⟩ := abs_le.mp (bound 0 (Nat.zero_lt_succ _))
    cases i with
    | zero =>
      simp only [digit,pow_zero,Int.ediv_one] at hit ⊢
      have target : p∣f 0-h := by
        convert dvd_sub (dvd_mul_of_dvd_right hit D) (dvd_mul_of_dvd_left pn h') using 1;linarith
      have zero := Int.eq_zero_of_abs_lt_dvd target (abs_lt.mpr ⟨by omega,by omega⟩)
      rw [zero,zero_add] at next
      exact Int.eq_zero_of_dvd_of_nonneg_of_lt (Int.emod_nonneg A np.ne') (Int.emod_lt_of_pos A np)
        (unit.dvd_of_dvd_mul_left ⟨h',next⟩)
    | succ i =>
      have nonneg : 0≤h' := by
        by_contra! neg
        have := mul_le_mul_of_nonneg_left (show h'≤ -1 by omega) np.le
        linarith
      have room : h'≤D := by
        by_contra! large
        have := mul_le_mul_of_nonneg_left (show D+1≤h' by omega) np.le
        linarith
      have digit_eq : digit A N (i+1)=digit (A/N) N i := by
        rw [digit,digit,Int.ediv_ediv_eq_ediv_mul _ np.le,pow_succ']
      rw [digit_eq] at hit ⊢
      exact ih (A:=A/N) (h:=h') (f:=fun j=>f (j+1)) (by simp [h',T]) nonneg room
        (fun j hj=>bound (j+1) (by omega)) (by omega) hit

/-- A sharper height for the low labels can be supplied for a specific pair. -/
theorem no_split_of_labels {p q u v r D B i : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p≤q)
    (order : u≤v) (clear : Clears v r D) (dpos : 0<D) (vp : v<p) (height : B+D<p)
    (fits : ∀ j≤r, |label u v D j|≤(B:ℤ)) (depth : i≤r) :
    let d:=digit (signed (p*q) v-signed (p*q) u) (p*q) i
    d=0 ∨ d.natAbs.Coprime (p*q) := by
  let N:=p*q
  let A:=signed N v-signed N u
  let d:=digit A N i
  change d=0 ∨ d.natAbs.Coprime N
  by_cases z : d=0
  · exact Or.inl z
  have Dp : D<p := by omega
  have fac : v.factorial.Coprime N := Nat.coprime_mul_iff_right.mpr
    ⟨(hp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt vp) (hp.dvd_factorial.mp h))).symm,
    (hq.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt (vp.trans_le pq)) (hq.dvd_factorial.mp h))).symm⟩
  have denom : D.Coprime N := Nat.coprime_mul_iff_right.mpr
    ⟨(hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt dpos Dp)).symm,
     (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt dpos (Dp.trans_le pq))).symm⟩
  have positive : 0<N:=Nat.mul_pos hp.pos hq.pos
  have co : IsCoprime (N:ℤ) (D:ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr denom.symm.gcd_eq_one
  obtain ⟨k,eq⟩:=residue positive order clear (Int.isCoprime_iff_gcd_eq_one.mpr fac.symm.gcd_eq_one)
  have no (s : ℕ) (sd : s∣N) (ls : p≤s) (su : s≤N) : ¬s∣d.natAbs := by
    intro h
    have hit : (s:ℤ)∣d := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h)
    have enough := height.trans_le ls
    exact z (digit_zero (B:=(B:ℤ)) (s:=r+1) (i:=i) (A:=A) (k:=k) (h:=0) (f:=label u v D)
      (by exact_mod_cast positive) (Int.natCast_nonneg _) co (Int.natCast_dvd_natCast.mpr sd)
      (by exact_mod_cast enough) (by exact_mod_cast su) (by dsimp [A];linarith) (by omega) (Int.natCast_nonneg _)
      (fun j hj=>fits j (Nat.le_of_lt_succ hj))
      (by omega) hit)
  exact Or.inr (Nat.coprime_mul_iff_right.mpr
    ⟨(hp.coprime_iff_not_dvd.mpr (no p (dvd_mul_right _ _) le_rfl (Nat.le_mul_of_pos_right _ hq.pos))).symm,
     (hq.coprime_iff_not_dvd.mpr (no q (dvd_mul_left _ _) pq (Nat.le_mul_of_pos_left _ hp.pos))).symm⟩)

/-- Any shorter common denominator satisfying the subset condition may
replace the full factorial for every digit from zero through r. -/
theorem no_split {p q u v r D i : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p≤q)
    (order : u≤v) (clear : Clears v r D) (dpos : 0<D) (height : (v+2)*D<p) (depth : i≤r) :
    let d:=digit (signed (p*q) v-signed (p*q) u) (p*q) i
    d=0 ∨ d.natAbs.Coprime (p*q) := by
  have H := Nat.le_mul_of_pos_right (v+2) dpos
  apply no_split_of_labels hp hq pq order clear dpos (by omega) (B:=(v+1)*D) _ _ depth
  · have cap : (v+1)*D+D=(v+2)*D := by ring
    rwa [cap]
  · intro j hj
    exact_mod_cast label_bound order clear hj

/-- A single denominator computed at K clears all columns v≤K. -/
theorem fullwidth {p q u v r K i : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p≤q)
    (width : 2^1023≤p) (order : u≤v) (early : v≤K) (depth : i≤r)
    (estimate : (K+2)*PascalSubsetDenominator.D K r<2^1023) :
    let d:=digit (signed (p*q) v-signed (p*q) u) (p*q) i
    d=0 ∨ d.natAbs.Coprime (p*q) := by
  apply no_split hp hq pq order (D:=PascalSubsetDenominator.D K r) (r:=r) _ (PascalSubsetDenominator.positive ..) _ depth
  · intro S sub size
    apply PascalSubsetDenominator.product_dvd _ size
    exact fun j hj=>mem_Icc.mpr ⟨(mem_Icc.mp (sub hj)).1,(mem_Icc.mp (sub hj)).2.trans early⟩
  · exact (Nat.mul_le_mul_right _ (Nat.add_le_add_right early 2)).trans_lt (estimate.trans_le width)

private theorem ordinary_lcm (v : ℕ) : ChebyshevPrimePowers.L v=(Icc 1 v).lcm id := by
  have one : PascalSubsetDenominator.D v 1=ChebyshevPrimePowers.L v := by
    simp [PascalSubsetDenominator.D]
  rw [←one]
  apply Nat.dvd_antisymm
  · apply PascalSubsetDenominator.least.mp
    simpa only [pow_one] using lcm_power v 1
  · apply Finset.lcm_dvd
    intro x h
    simpa only [prod_singleton,id_eq] using
      (PascalSubsetDenominator.product_dvd (singleton_subset_iff.mpr h) (by simp : ({x}:Finset ℕ).card≤1))

set_option maxRecDepth 8192 in
/-- Each inequality can be passed directly to fullwidth. These are
sufficient exclusions; the adjacent failing height gives no splitter. -/
theorem checked_cutoffs :
    (465+2)*PascalSubsetDenominator.D 465 2<2^1023 ∧
    (385+2)*PascalSubsetDenominator.D 385 3<2^1023 ∧
    (338+2)*PascalSubsetDenominator.D 338 4<2^1023 ∧
    (262+2)*PascalSubsetDenominator.D 262 8<2^1023 ∧
    (216+2)*PascalSubsetDenominator.D 216 16<2^1023 := by
  simp only [PascalSubsetDenominator.D,ordinary_lcm]
  decide +kernel

end PrimeFactors.PascalTruncatedDigits
