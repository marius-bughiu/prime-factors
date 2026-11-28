import PrimeFactors.QuotientStripBestApproximation
import Mathlib.Tactic.LinearCombination

/-! For a prime product N = pq the signed difference at a weighted sum z = ap+bq
is ap−bq. A known coprime allocation k = ab selects a residue modulo 2k. At a
primitive sum, one inverse of z lifts the residue to modulus 2k². Once this
modulus exceeds twice the public gap bound, the nearest representative gives
the only possible root. The underlying digit identity also appears for squared
weights in `OffsetGapLift`. -/
namespace PrimeFactors.QuotientStripGapResidue

/-- Project onto the b-coordinate at any power of the coprime weights. -/
theorem projector {a b : ℤ} (cop : IsCoprime a b) (j : ℕ) :
    ∃ E : ℤ, a^j ∣ E ∧ b^j ∣ 1-E := by
  obtain ⟨u,v,eq⟩ := (show IsCoprime (a^j) (b^j) from cop.pow_left.pow_right)
  exact ⟨a^j*u, ⟨u,rfl⟩, ⟨v,by linear_combination -eq⟩⟩

theorem signed_base {p q a b z E : ℤ} (trace : z=a*p+b*q)
    (ea : a∣E) (eb : b∣1-E) :
    2*(a*b) ∣ (a*p-b*q)-(2*E-1)*z := by
  obtain ⟨u,hu⟩ := ea
  obtain ⟨v,hv⟩ := eb
  refine ⟨v*p-u*q,?_⟩
  rw [trace]
  linear_combination 2*a*p*hv - 2*b*q*hu

private theorem root_digit {a b p q z U : ℤ} (trace : z=a*p+b*q)
    (inv : a*b∣z*U-1) : a^2∣a*p-(a*b)*(p*q)*U := by
  obtain ⟨h,hh⟩ := inv
  rw [trace] at hh
  exact ⟨p^2*U-b*p*h, by linear_combination -a*p*hh⟩

/-- The inverse U is taken modulo k, even though the output modulus is 2k². -/
theorem signed_lift {p q a b z U E : ℤ} (trace : z=a*p+b*q)
    (inv : a*b∣z*U-1) (ea : a^2∣E) (eb : b^2∣1-E) :
    2*(a*b)^2 ∣ (a*p-b*q)-(2*E-1)*(z-2*(a*b)*(p*q)*U) := by
  obtain ⟨i,hi⟩ := root_digit trace inv
  have digitB : b^2 ∣ b*q-(a*b)*(p*q)*U := by
    simpa [mul_comm] using root_digit (a:=b) (b:=a) (p:=q) (q:=p)
      (by simpa [add_comm] using trace) (by simpa [mul_comm] using inv)
  obtain ⟨j,hj⟩ := digitB
  obtain ⟨u,hu⟩ := ea
  obtain ⟨v,hv⟩ := eb
  refine ⟨v*i-u*j,?_⟩
  rw [trace]
  calc
    _ = 2*((1-E)*(a*p-(a*b)*(p*q)*U)-E*(b*q-(a*b)*(p*q)*U)) := by ring
    _ = _ := by rw [hi,hj,hv,hu]; ring

/-- The first two possible absolute values, followed by a gap. This also covers
residue zero and the midpoint of an even modulus. -/
theorem nearest_values {g C M : ℤ} (positive : 0<M) (cong : M∣g-C) :
    let t := C%M
    let m := min t (M-t)
    |g|=m ∨ |g|=M-m ∨ M+m≤|g| := by
  let t := C%M
  let m := min t (M-t)
  change |g|=m ∨ |g|=M-m ∨ M+m≤|g|
  have residue : g%M=t := (Int.modEq_iff_dvd.mpr (dvd_neg.mp (by simpa using cong)) : g ≡ C [ZMOD M])
  have split : t+M*(g/M)=g := by rw [←residue]; exact Int.emod_add_ediv g M
  have tl : 0≤t := Int.emod_nonneg _ positive.ne'
  have th : t<M := Int.emod_lt_of_pos _ positive
  have m₁ : m≤t := min_le_left ..
  have m₂ : m≤M-t := min_le_right ..
  have ends (h : |g|=t ∨ |g|=M-t) : |g|=m ∨ |g|=M-m := by
    dsimp [m]
    rcases le_total t (M-t) with le|le
    · rw [min_eq_left le]
      omega
    · rw [min_eq_right le]
      omega
  by_cases zero : g/M=0
  · rw [zero,mul_zero,add_zero] at split
    exact (ends (Or.inl (by rw [←split,abs_of_nonneg tl]))).elim Or.inl (fun h => Or.inr (Or.inl h))
  by_cases negOne : g/M= -1
  · rw [negOne,mul_neg_one] at split
    have v : |g|=M-t := by rw [abs_of_neg (by omega : g<0)]; omega
    exact (ends (Or.inr v)).elim Or.inl (fun h => Or.inr (Or.inl h))
  right; right
  rcases le_or_gt 1 (g/M) with h|h
  · have mult := mul_le_mul_of_nonneg_left h positive.le
    simp only [mul_one] at mult
    have gpos : 0≤g := by omega
    rw [abs_of_nonneg gpos]
    omega
  · have mult := mul_le_mul_of_nonneg_left (show g/M≤ -2 by omega) positive.le
    have low : g≤ -(M+m) := by nlinarith only [split,mult,m₂]
    exact (by omega : M+m ≤ -g).trans (neg_le_abs g)

/-- If the gap is smaller than half a modulus, it equals the nearest representative. -/
theorem unique_root {g C M w : ℤ} (positive : 0<M) (cong : M∣g-C)
    (size : |g|≤w) (room : 2*w<M) : |g|=min (C%M) (M-C%M) := by
  have sm := nearest_values positive cong
  have half : 2*min (C%M) (M-C%M)≤M := by omega
  have z : 0≤min (C%M) (M-C%M) := le_min (Int.emod_nonneg _ positive.ne') (by
    have := Int.emod_lt_of_pos C positive; omega)
  dsimp only at sm
  omega

/-- A full-size first hit has a coprime allocation among the enumerated pairs.
For that pair every valid projector and inverse reconstruct the same root once
k² exceeds the public bound on d. Neither the test nor the modulus uses p or q. -/
theorem first_lifted_root {p q r k z d : ℕ} (pp : p.Prime) (qp : q.Prime)
    (order : p<q) (ratio : q≤2*p) (bits : 2^2047≤p*q)
    (cube : r^3≤p*q) (top : p*q<(r+1)^3)
    (hit : QuotientStripMultiplierSupport.Hit (p*q) r k z d)
    (first : QuotientStripBestApproximation.NoEarlier (p*q) r k)
    (room : r+1<k^2) :
    ∃ a b : ℕ, 0<b ∧ b≤a ∧ a≤2*b ∧ a*b=k ∧ a.Coprime b ∧
      (∃ U : ℤ, (k:ℤ)∣z*U-1) ∧ (∃ E : ℤ, (a:ℤ)^2∣E ∧ (b:ℤ)^2∣1-E) ∧
      ∀ E U : ℤ, (a:ℤ)^2∣E → (b:ℤ)^2∣1-E → (k:ℤ)∣z*U-1 →
        let M : ℤ := 2*(k:ℤ)^2
        let t := ((2*E-1)*(z-2*(k:ℤ)*(p*q:ℕ)*U))%M
        (d:ℤ)=min t (M-t) := by
  obtain ⟨a,b,bp,ba,ab,weight,trace,cop,gap,_⟩ :=
    QuotientStripBestApproximation.first_hit_full_width_record pp qp order ratio bits cube top hit first
  have prim := (QuotientStripMultiplierSupport.first_hit_full_width pp qp order ratio bits cube top hit first).1
  have unit := (Nat.coprime_pow_left_iff (by decide : 0<2) z k).mp prim
  obtain ⟨u,v,bez⟩ := unit.isCoprime
  refine ⟨a,b,bp,ba,ab,weight,cop,⟨u,-v,by linear_combination bez⟩,projector cop.isCoprime 2,?_⟩
  intro E U ea eb inv
  dsimp only
  have w : (a:ℤ)*b=k := by exact_mod_cast weight
  have tr : (z:ℤ)=(a:ℤ)*p+(b:ℤ)*q := by exact_mod_cast trace
  have congr := signed_lift tr (w ▸ inv) ea eb
  rw [w] at congr
  have dp : (d:ℤ)≤(r:ℤ)+1 := by exact_mod_cast QuotientStripMultiplierSupport.cuberoot_gap top hit.1 hit.2.2
  have fit : (r:ℤ)+1<(k:ℤ)^2 := by exact_mod_cast room
  push_cast
  rw [gap]
  exact unique_root (w:=(r:ℤ)+1) (by nlinarith) congr (gap ▸ dp) (by linarith)

/-- The lifted residue 61 modulo 72 represents signed root −11. -/
theorem control : ((2*(9:ℤ)-1)*(233-2*6*2257*5))%72=61 ∧
    min (61:ℤ) (72-61)=11 ∧ (233:ℤ)^2-4*6*2257=11^2 := by decide

end PrimeFactors.QuotientStripGapResidue
