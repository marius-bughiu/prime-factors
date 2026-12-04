import PrimeFactors.SignedBandQuadratic
import PrimeFactors.SignedBandSquareSaturation
import PrimeFactors.SignedBandWordCancellation

/-! Any exact square from two nonzero disjoint subwords of a canonical
signed expansion yields a proper gcd when N>3. No decomposition of the
unknown factors is required for verification of the square certificate. -/
namespace PrimeFactors.SignedBandSquareCertificate
open SignedBinaryWeight SignedMaskEncoding SignedBandQuadratic
open SignedBandSquareSaturation

private theorem proper_or_whole {n X Y : ℕ} (big : 1<n) (dn : n∣X*Y) :
    (1<n.gcd X ∧ n.gcd X<n) ∨ (1<n.gcd Y ∧ n.gcd Y<n) ∨ n∣X ∨ n∣Y := by
  obtain ⟨p,hp,pn⟩ := Nat.exists_prime_and_dvd big.ne'
  have one {w : ℕ} (pw : p∣w) : (1<n.gcd w ∧ n.gcd w<n) ∨ n∣w := by
    have d := Nat.dvd_gcd pn pw
    have pos := Nat.gcd_pos_of_pos_left w (by omega : 0<n)
    have low := hp.one_lt.trans_le (Nat.le_of_dvd pos d)
    have high := Nat.gcd_le_left w (by omega : 0<n)
    rcases lt_or_eq_of_le high with lt|eq
    · exact Or.inl ⟨low,lt⟩
    · exact Or.inr (eq ▸ Nat.gcd_dvd_right n w)
  rcases hp.dvd_mul.mp (pn.trans dn) with px|py
  · rcases one px with g|d
    · exact Or.inl g
    · exact Or.inr (.inr (.inl d))
  · rcases one py with g|d
    · exact Or.inr (.inl g)
    · exact Or.inr (.inr (.inr d))

/-- If one shifted root is a multiple of the whole N, the other yields
N/3. Nonadjacency forces the exceptional saturated case to have no residual. -/
private theorem other_root {n : ℕ} (big : 3<n) (f g : ℕ→Bool)
    (apart : ∀ a∈target n, f a.1=true → g a.1=false)
    {S T X Y : ℤ} (sEq : S=selected f n) (tEq : T=selected g n)
    (sn : S≠0) (tn : T≠0) (sum : X+Y=n+S-T) (prod : X*Y=n*S) (sat : (n:ℤ)∣X) :
    1<n.gcd Y.natAbs ∧ n.gcd Y.natAbs<n := by
  have pos : (0 : ℤ)<n := by omega
  have budget := mask_budget (N:=n) (by omega) f g apart
  change |selected f n|+|selected g n|+|(n:ℤ)-selected f n-selected g n|<2*(n:ℤ) at budget
  rw [←sEq,←tEq] at budget
  have residual : (n:ℤ)=S+T := by
    rcases classify pos sn tn budget sum prod sat with st|ts
    · rw [sEq,tEq] at st ⊢
      exact SignedBandWordCancellation.empty_residual f g apart st
    · have flipped : ∀ a∈target n, g a.1=true → f a.1=false := by
        intro a ha hg
        cases e : f a.1 with
        | false => rfl
        | true => rw [apart a ha e] at hg; contradiction
      rw [sEq,tEq] at ts ⊢
      rw [add_comm]
      apply SignedBandWordCancellation.empty_residual g f flipped
      linear_combination ts
  obtain ⟨k,hk⟩ := sat
  have sVal : S=k*Y := mul_left_cancel₀ pos.ne' (by rw [←prod,hk]; ring)
  have both : 3*Y=2*(n:ℤ) ∨ 3*Y=(n:ℤ) := by
    rcases root_multiple pos sn tn budget sum prod hk with rfl|rfl
    · left; nlinarith
    · right; nlinarith
  have nrep : n=3*(n/3) := by rcases both with one|two <;> omega
  have mag : (Y.natAbs : ℤ)=Y := Int.natCast_natAbs Y ▸ abs_of_nonneg (by rcases both with a|b <;> omega)
  have amount : n.gcd Y.natAbs=n/3 := by
    rcases both with first|second
    · have yrep : Y.natAbs=2*(n/3) := by omega
      exact (congrArg₂ Nat.gcd nrep yrep).trans (by rw [Nat.gcd_mul_right]; simp)
    · have yrep : Y.natAbs=1*(n/3) := by omega
      exact (congrArg₂ Nat.gcd nrep yrep).trans (by rw [Nat.gcd_mul_right]; simp)
  omega

/-- An exact square is sufficient to split, even when the groups were
guessed and their relationship to the factors is entirely unknown. -/
theorem square_splits {n : ℕ} (big : 3<n) (f g : ℕ→Bool)
    (apart : ∀ a∈target n, f a.1=true → g a.1=false)
    (sn : selected f n≠0) (tn : selected g n≠0)
    (square : (Int.sqrt (discriminant n (selected f n) (selected g n)))^2 =
      discriminant n (selected f n) (selected g n)) :
    ∃ d∈readouts n (selected f n) (selected g n), 1<d ∧ d<n := by
  let S := selected f n
  let T := selected g n
  let X := high n S T+S
  let Y := low n S T+S
  have prod : X*Y=(n:ℤ)*S := square_shifted_product square
  have sum : X+Y=(n:ℤ)+S-T := by
    dsimp only [X,Y]; linear_combination square_sum square
  have dn : n∣X.natAbs*Y.natAbs := by
    rw [←Int.natAbs_mul,prod,Int.natAbs_mul,Int.natAbs_natCast]
    exact dvd_mul_right ..
  have left (h : 1<n.gcd X.natAbs ∧ n.gcd X.natAbs<n) :
      ∃ d∈readouts n S T, 1<d ∧ d<n :=
    ⟨_,Finset.mem_insert_self ..,h⟩
  have right (h : 1<n.gcd Y.natAbs ∧ n.gcd Y.natAbs<n) :
      ∃ d∈readouts n S T, 1<d ∧ d<n :=
    ⟨_,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),h⟩
  rcases proper_or_whole (by omega : 1<n) dn with hit|hit|sx|sy
  · exact left hit
  · exact right hit
  · exact right (other_root big f g apart rfl rfl sn tn sum prod
      (Int.natAbs_dvd_natAbs.mp (by simpa using sx)))
  · exact left (other_root big f g apart rfl rfl sn tn ((add_comm Y X).trans sum)
      ((mul_comm Y X).trans prod) (Int.natAbs_dvd_natAbs.mp (by simpa using sy)))

end PrimeFactors.SignedBandSquareCertificate
