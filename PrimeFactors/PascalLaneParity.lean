import PrimeFactors.NodalPascalSpectrum
import PrimeFactors.ConditionalStride

/-! A parity of two adjacent residue classes of Pascal nonunits reads
a squared-factor ending. -/
namespace PrimeFactors.PascalLaneParity

open Finset NodalPascalSpectrum

private noncomputable def pulse {m : ℕ} (r : ZMod m) (k : ℕ) : ℤ :=
  if (k : ZMod m)=r then 1 else 0

/-- Count product-defined nonunit columns in one residue class. -/
noncomputable def lane {m : ℕ} (n : ℕ) (r : ZMod m) : ℤ :=
  ∑ k ∈ hits n, pulse r k

private theorem next {m : ℕ} (r : ZMod m) (k : ℕ) :
    pulse (r-1) k=pulse r (k+1) := by
  simp [pulse,eq_sub_iff_add_eq]

private theorem prefix_difference {m : ℕ} (r : ZMod m) (t : ℕ) :
    (∑ k ∈ range t, pulse (r-1) k) - (∑ k ∈ range t, pulse r k) =
      pulse r t - pulse r 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,sum_range_succ,next]
    omega

/-- Folding a single interval leaves signed differences only at its endpoints. -/
theorem derivative {p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lt : p<q) (band : q<2*p) (r : ZMod m) :
    lane (p*q) (r-1) - lane (p*q) r =
      (if ((p^2 : ℕ) : ZMod m)=r then 1 else 0) -
      (if ((p*q-p^2 : ℕ) : ZMod m)=r then 1 else 0) := by
  have large := Nat.mul_lt_mul_of_pos_left band hp.pos
  have order : p*q-p^2 ≤ p^2 := by nlinarith [Nat.sub_le_iff_le_add.mpr (show p*q≤p^2+p^2 by nlinarith)]
  rw [lane,lane,hit_interval hp hq lt band,sum_Ico_eq_sub _ order,sum_Ico_eq_sub _ order]
  change _ = pulse r (p^2) - pulse r (p*q-p^2)
  have last := prefix_difference r (p^2)
  have first := prefix_difference r (p*q-p^2)
  omega

/-- At odd residues of an even modulus the two endpoints have opposite
parity. The signed difference equals the public two-lane parity. -/
theorem odd_ending {p q m r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lt : p<q) (band : q<2*p) (op : Odd p) (oq : Odd q) (orr : Odd r) :
    Odd (lane (p*q) ((r : ZMod (2*m))-1) + lane (p*q) (r : ZMod (2*m))) ↔
      p^2 ≡ r [MOD 2*m] := by
  have bound : p^2 ≤ p*q := by simpa [pow_two] using Nat.mul_le_mul_left p lt.le
  have a : (p*q-p^2)%2=0 := by
    have one := Nat.odd_iff.mp (op.mul oq)
    have two := Nat.odd_iff.mp (op.pow (n:=2))
    omega
  have no : ((p*q-p^2 : ℕ) : ZMod (2*m)) ≠ (r : ZMod (2*m)) := by
    intro eq
    have mod2 := ((ZMod.natCast_eq_natCast_iff ..).mp eq).of_dvd (dvd_mul_right 2 m)
    have := Nat.odd_iff.mp orr
    change (p*q-p^2)%2=r%2 at mod2
    omega
  have delta := derivative hp hq lt band (r : ZMod (2*m))
  rw [if_neg no,sub_zero] at delta
  simp only [ZMod.natCast_eq_natCast_iff] at delta
  by_cases hit : p^2 ≡ r [MOD 2*m]
  · rw [if_pos hit] at delta
    exact iff_of_true ⟨lane (p*q) (r : ZMod (2*m)),by omega⟩ hit
  · rw [if_neg hit] at delta
    refine iff_of_false ?_ hit
    rintro ⟨x,h⟩
    omega

/-- If the previous ending is known, the next lift differs from it by
exactly the old modulus when the two-lane parity is even. -/
theorem lift {p q m r : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) (band : q<2*p)
    (op : Odd p) (oq : Odd q) (orr : Odd r) (pos : 0<m) (known : p^2%m=r) :
    p^2%(2*m) = if Odd (lane (p*q) ((r : ZMod (2*m))-1) + lane (p*q) (r : ZMod (2*m)))
      then r else r+m := by
  have short : r<m := known ▸ Nat.mod_lt _ pos
  have reduced : (p^2%(2*m))%m=r := by
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left m 2),known]
  have wide := Nat.mod_lt (p^2) (show 0<2*m by omega)
  have equivalence := odd_ending (m:=m) hp hq lt band op oq orr
  by_cases selected : p^2%(2*m)=r
  · have eq : p^2 ≡ r [MOD 2*m] := by
      change p^2%(2*m)=r%(2*m)
      rwa [Nat.mod_eq_of_lt (by omega : r<2*m)]
    rwa [if_pos (equivalence.mpr eq)]
  · have neq : ¬ p^2 ≡ r [MOD 2*m] := by
      change p^2%(2*m)≠r%(2*m)
      rwa [Nat.mod_eq_of_lt (by omega : r<2*m)]
    rw [if_neg (equivalence.not.mpr neq)]
    have hi : m ≤ p^2%(2*m) := by
      by_contra! h
      rw [Nat.mod_eq_of_lt h] at reduced
      contradiction
    rw [Nat.mod_eq_sub_mod hi,Nat.mod_eq_of_lt (by omega)] at reduced
    omega

/-- The start at width eight is known for every odd square. Each later
stage receives one parity, measured on the union of two residue classes. -/
noncomputable def ending (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 =>
    let m := 8*2^t
    let r := ending n t
    if Odd (lane n ((r : ZMod (2*m))-1) + lane n (r : ZMod (2*m))) then r else r+m

theorem ending_correct {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) (band : q<2*p)
    (op : Odd p) (oq : Odd q) (t : ℕ) : ending (p*q) t = p^2%(8*2^t) := by
  induction t with
  | zero =>
    simp only [ending,pow_zero,mul_one]
    have small := Nat.mod_lt p (by decide : 0<8)
    have cls := (Nat.mod_mod_of_dvd p (by decide : 2∣8)).trans (Nat.odd_iff.mp op)
    rw [Nat.pow_mod]
    generalize p%8 = u at *
    interval_cases u <;> norm_num at *
  | succ t ih =>
    let m := 8*2^t
    have pos : 0<m := by dsimp [m]; positivity
    have two : 2∣m := by exact dvd_mul_of_dvd_left (by decide : 2∣8) _
    have odd : Odd (ending (p*q) t) := Nat.odd_iff.mpr (by
      rw [ih,Nat.mod_mod_of_dvd _ two]
      exact Nat.odd_iff.mp (op.pow (n:=2)))
    have step := lift (m:=m) hp hq lt band op oq odd pos ih.symm
    unfold ending
    rw [show 8*2^(t+1)=2*m by simp [m,pow_succ]; ring]
    exact step.symm

end PrimeFactors.PascalLaneParity
