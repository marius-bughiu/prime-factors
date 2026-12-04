import PrimeFactors.SparseComplementPopulation

/-! Locate the possible centers of a positive odd integer with at most three
nonadjacent signed binary digits. The leading digit is +1. The bottom digit
is ±1, and any interior digit is separated from both neighbors. -/
namespace PrimeFactors.SignedTrinomialCenters

def InWidth (k : ℕ) (p : ℤ) := (2:ℤ)^k ≤ p ∧ p<2^(k+1)

theorem width_unique {a b : ℕ} {p : ℤ} (ha : InWidth a p) (hb : InWidth b p) : a=b := by
  obtain ⟨al,au⟩ := ha
  obtain ⟨bl,bu⟩ := hb
  by_contra diff
  rcases lt_or_gt_of_ne diff with h|h
  · have := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (show a+1 ≤ b by omega)
    omega
  · have := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (show b+1 ≤ a by omega)
    omega

/-- A positive middle digit places the leading power at the bottom of the
bit-width interval; a negative digit places it exactly one power higher. -/
theorem leading {k L i : ℕ} {s d p : ℤ} (width : InWidth k p) (low : 2 ≤ i)
    (apart : i+2 ≤ L) (middle : s=1 ∨ s= -1) (units : d=1 ∨ d= -1)
    (eq : p=2^L+s*2^i+d) :
    (s=1 ∧ L=k) ∨ (s= -1 ∧ L=k+1) := by
  have large := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) low
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show L≠0 by omega)
  have room := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (show i+1 ≤ n by omega)
  rw [pow_succ] at room
  have digit : -1 ≤ d ∧ d ≤ 1 := by rcases units with rfl|rfl <;> decide
  rcases middle with rfl|rfl
  · left
    refine ⟨rfl,(width_unique ?_ width)⟩
    unfold InWidth
    simp only [one_mul,pow_succ] at eq ⊢
    constructor <;> linarith only [eq,room,large,digit.1,digit.2]
  · right
    have same : n=k := width_unique (p:=p) ?_ width
    · exact ⟨rfl,by omega⟩
    unfold InWidth
    simp only [neg_one_mul,pow_succ] at eq ⊢
    constructor <;> linarith only [eq,room,large,digit.1,digit.2]

/-- With just the top and the units digit there are only two odd possibilities. -/
theorem binomial {k L : ℕ} {p d : ℤ} (width : InWidth k p) (apart : 2 ≤ L)
    (units : d=1 ∨ d= -1) (eq : p=2^L+d) : p=2^k+1 ∨ p=2^(k+1)-1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show L≠0 by omega)
  have pos : 0<(2:ℤ)^n := by positivity
  rcases units with rfl|rfl
  · left
    have same : n+1=k := width_unique (p:=p) (by unfold InWidth; simp only [pow_succ] at eq ⊢; omega) width
    simpa only [Nat.succ_eq_add_one,same] using eq
  · right
    have same : n=k := width_unique (p:=p) (by unfold InWidth; simp only [pow_succ] at eq ⊢; omega) width
    rw [←same]
    omega

/-- Orientation of the leading term and sign of the units digit give four
choices. Unordered compatible pairs number at most six. -/
def digit (index : Fin 4) : ℤ := if index.val%2=0 then -1 else 1

def center (k : ℕ) (index : Fin 4) : ℤ :=
  (if index.val<2 then (2:ℤ)^k else 2^(k+1))+digit index

def orientation (index : Fin 4) : ℤ := if index.val<2 then 1 else -1

noncomputable def pairs (v : ℤ) : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun ij => ij.1 ≤ ij.2 ∧ (digit ij.1*digit ij.2)%4=v

theorem pair_counts : (pairs 1).card=6 ∧ (pairs 3).card=4 := by decide +kernel

/-- Every oriented trinomial at this width chooses one of these four centers. -/
theorem from_digits {k L i : ℕ} {p s d : ℤ} (width : InWidth k p) (low : 2 ≤ i)
    (apart : i+2 ≤ L) (middle : s=1 ∨ s= -1) (units : d=1 ∨ d= -1)
    (eq : p=2^L+s*2^i+d) :
    ∃ c : Fin 4, p=center k c+orientation c*2^i ∧ d=digit c ∧ s=orientation c := by
  rcases leading width low apart middle units eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases units with rfl|rfl
  · exact ⟨1,by simpa [center,digit,orientation,add_right_comm] using eq,by decide,by decide⟩
  · exact ⟨0,by simpa [center,digit,orientation,add_right_comm] using eq,by decide,by decide⟩
  · exact ⟨3,by simpa [center,digit,orientation,add_right_comm] using eq,by decide,by decide⟩
  · exact ⟨2,by simpa [center,digit,orientation,add_right_comm] using eq,by decide,by decide⟩

/-- A factor with this center and an interior digit at exponent at least two
equals the center's units digit modulo four. -/
theorem local_digit {k i : ℕ} (width : 2 ≤ k) (low : 2 ≤ i) (c : Fin 4) :
    center k c+orientation c*(2:ℤ)^i ≡ digit c [ZMOD 4] := by
  have zero {a : ℕ} (h : 2 ≤ a) : (2:ℤ)^a ≡ 0 [ZMOD 4] := by
    exact Int.modEq_zero_iff_dvd.mpr (pow_dvd_pow (2:ℤ) h)
  have centerEq : center k c ≡ digit c [ZMOD 4] := by
    unfold center
    split <;> simpa using (zero (a:=_) (by omega)).add (Int.ModEq.refl (digit c))
  simpa using centerEq.add ((Int.ModEq.refl (orientation c)).mul (zero low))

end PrimeFactors.SignedTrinomialCenters
