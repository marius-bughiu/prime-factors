import PrimeFactors.PascalHarmonicLifts
import Mathlib.Algebra.Polynomial.Div

/-! Integer polynomial observations of signed Pascal entries obey a prefix
identity even when the row parameter has repeated factors. -/
namespace PrimeFactors.PascalPrefixMoments

open Finset Polynomial PascalHarmonicLifts
open scoped Polynomial

/-- Difference between the weighted prefix and evaluation at its endpoint. -/
noncomputable def error (G : ℤ[X]) (N j L : ℕ) : ℤ :=
  (∑ k ∈ range L, (k.choose j : ℤ)*G.eval (signed N k)) -
    (L.choose (j+1) : ℤ)*G.eval (signed N L)

private theorem next (G : ℤ[X]) (N j L : ℕ) :
    error G N j (L+1) = error G N j L +
      ((L+1).choose (j+1) : ℤ)*(G.eval (signed N L)-G.eval (signed N (L+1))) := by
  simp only [error,sum_range_succ,Nat.choose_succ_succ',Nat.cast_add]
  ring

/-- After multiplying by the weight denominator, the discrepancy is always
divisible by N. There is no primality or balance premise. -/
theorem annihilates (G : ℤ[X]) {N : ℕ} (pos : 0<N) (j L : ℕ) :
    (N:ℤ) ∣ ((j+1:ℕ):ℤ)*error G N j L := by
  induction L with
  | zero => simp [error]
  | succ L ih =>
    rw [next,mul_add]
    apply dvd_add ih
    obtain ⟨c,hc⟩:=Polynomial.sub_dvd_eval_sub (signed N L) (signed N (L+1)) G
    have row := recurrence pos L
    have coeff := congrArg (Nat.cast : ℕ → ℤ) (Nat.succ_mul_choose_eq L j)
    simp only [Nat.succ_eq_add_one,Nat.cast_mul] at coeff
    refine ⟨(L.choose j:ℤ)*c*signed N L,?_⟩
    rw [hc]
    calc
      _ = (((L+1).choose (j+1):ℤ)*((j+1:ℕ):ℤ))*(signed N L-signed N (L+1))*c := by ring
      _ = _ := by
        rw [←coeff]
        linear_combination - (L.choose j:ℤ)*c*row

/-- With invertible j+1 the endpoint alone recovers the modular prefix. -/
theorem collapses (G : ℤ[X]) {N : ℕ} (pos : 0<N) (j L : ℕ)
    (unit : (j+1).Coprime N) : (N:ℤ) ∣ error G N j L := by
  have vanish := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (annihilates G pos j L)
  rw [Int.cast_mul,Int.cast_natCast] at vanish
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    (((ZMod.isUnit_iff_coprime _ _).mpr unit).mul_right_eq_zero.mp vanish)

/-- In particular, even nonlinear unweighted prefix sums collapse. -/
theorem unweighted (G : ℤ[X]) {N : ℕ} (pos : 0<N) (L : ℕ) :
    (N:ℤ) ∣ (∑ k ∈ range L, G.eval (signed N k))-(L:ℤ)*G.eval (signed N L) := by
  simpa only [error,Nat.zero_add,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.choose_one_right]
    using collapses G pos 0 L (by simp)

/-- The first possible failure in a semiprime row requires a weight as high
as the smaller prime minus one. -/
theorem early (G : ℤ[X]) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p≤q)
    (j L : ℕ) (small : j+1<p) : ((p*q:ℕ):ℤ) ∣ error G (p*q) j L := by
  apply collapses G (Nat.mul_pos hp.pos hq.pos)
  exact Nat.coprime_mul_iff_right.mpr ⟨(hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) small)).symm,
    (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (small.trans_le ord))).symm⟩

/-- At the boundary the binomial weight selects the last term of the prefix. -/
theorem edge (N j : ℕ) : error X N j (j+1) = signed N j - signed N (j+1) := by
  simp only [error,eval_X,Nat.choose_self,Nat.cast_one,one_mul,sum_range_succ]
  have zero : ∑ k ∈ range j, (k.choose j : ℤ)*signed N k=0 := by
    exact sum_eq_zero fun k hk=>by rw [Nat.choose_eq_zero_of_lt (mem_range.mp hk),Nat.cast_zero,zero_mul]
  rw [zero,zero_add]

/-- At the first possible exceptional weight the discrepancy modulo N is
the larger factor. Selecting this weight already supplies the smaller one. -/
theorem boundary {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p≤q) :
    (error X (p*q) (p-1) p : ZMod (p*q))=(q:ZMod (p*q)) := by
  have ps:=hp.pos
  have npos:=Nat.mul_pos ps hq.pos
  have suc : p-1+1=p := by omega
  have e := edge (p*q) (p-1)
  rw [suc] at e
  have step:=recurrence npos (p-1)
  rw [suc,Nat.cast_mul] at step
  have relation : error X (p*q) (p-1) p=(q:ℤ)*signed (p*q) (p-1) := by
    apply mul_left_cancel₀ (show (p:ℤ)≠0 by exact_mod_cast ps.ne')
    rw [e]
    linear_combination -step
  have units (i : ℕ) (_ : 0 ≤ i) (hi : i < p - 1) : (i+1).Coprime (p*q) :=
    Nat.coprime_mul_iff_right.mpr ⟨(hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm,
      (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm⟩
  have before := (PascalHarmonicLifts.interval npos (Nat.zero_le (p-1)) units).1
  have one := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr before
  simp only [Int.cast_sub,signed,pow_zero,Nat.choose_zero_right,Nat.cast_one,one_mul,
    Int.cast_one,sub_eq_zero] at one
  rw [relation,Int.cast_mul,Int.cast_natCast]
  change (q:ZMod (p*q))*((signed (p*q) (p-1):ℤ):ZMod (p*q))=_
  have fixed : ((signed (p*q) (p-1):ℤ):ZMod (p*q))=1 := one
  rw [fixed,mul_one]

end PrimeFactors.PascalPrefixMoments
