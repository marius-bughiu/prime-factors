import PrimeFactors.JacobiChordQuadrature
import PrimeFactors.CircleMarkStoppingPrecision

/-! # Exact mean-square error of sampling the missing chord mass with gcds

The finite sampler reads only the common-divisor flag of a pair of residues.
All draws are independent, with replacement. The accuracy threshold here is
half the separation in missing mass corresponding to a four-unit increase
in the factor sum, holding the product fixed. -/

namespace PrimeFactors.JacobiChordSampleCost

open Finset JacobiChordQuadrature CircleMarkStoppingPrecision
open scoped BigOperators

abbrev Draw (N : ℕ) := ↥(board N)

noncomputable def flag (N : ℕ) (z : Draw N) : ℚ := if ¬(z.val.1.gcd z.val.2).Coprime N then 1 else 0

/-- The expected value of a direct gcd measurement equals the missing
spectral fraction, although the locations are sampled by different laws. -/
theorem first {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) :
    (𝔼 z,flag (p*q) z)=defect p q := by
  let N:=p*q
  have num:=hit_count pp qp ne
  have den:=board_size (Nat.mul_pos pp.pos qp.pos)
  have dn : ((board N).card:ℚ)=((p:ℚ)*q)^2-1:=by
    exact (eq_sub_iff_add_eq.mpr (by exact_mod_cast den))
  have kn : ((hits N).card:ℚ)=(p:ℚ)^2+q^2-2:=by
    exact (eq_sub_iff_add_eq.mpr (by exact_mod_cast num))
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_coe]
  change (∑z∈(board N).attach,(if ¬(z.val.1.gcd z.val.2).Coprime N then (1:ℚ) else 0))/_=_
  rw [sum_attach _ (fun z : ℕ×ℕ=>if ¬(z.1.gcd z.2).Coprime N then (1:ℚ) else 0),sum_boole]
  change ((hits N).card:ℚ)/(board N).card=_
  rw [dn,kn,defect]

private theorem inhabited {p q : ℕ} (pp : p.Prime) (qp : q.Prime) : Nonempty (Draw (p*q)) := by
  have big : 1<p*q:=pp.one_lt.trans_le (Nat.le_mul_of_pos_right _ qp.pos)
  refine ⟨⟨(1,1),?_⟩⟩
  apply mem_erase.mpr
  exact ⟨fun eq=>big.ne (congrArg Prod.fst eq), by simp [big.le]⟩

theorem iid_error {p q t : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (tp : 0<t) :
    meanSquare (flag (p*q)) (defect p q) t=defect p q*(1-defect p q)/t := by
  letI:=inhabited pp qp
  let f:=flag (p*q)
  let d:=defect p q
  have mean : (𝔼 z,f z)=d:=first pp qp ne
  rw [sample_variance _ mean tp]
  congr 1
  have loc (z : Draw (p*q)) : (f z-d)^2=(1-2*d)*f z+d^2 := by
    dsimp [f,flag]
    split_ifs <;> ring
  change (𝔼 z,(f z-d)^2)=d*(1-d)
  simp_rw [loc]
  rw [expect_add_distrib,←mul_expect,Fintype.expect_const,mean]; ring

/-- Half of the difference between the mass for candidate sums S+4 and S. -/
noncomputable def tolerance (N S : ℕ) : ℚ := (4*(S:ℚ)+8)/((N:ℚ)^2-1)

theorem tolerance_step (N S : ℕ) :
    let proposed (u : ℕ):=((u:ℚ)^2-2*N-2)/((N:ℚ)^2-1)
    proposed (S+4)-proposed S=2*tolerance N S := by
  dsimp [tolerance]; push_cast; ring

/-- A direct arithmetic criterion tests any requested sample count. -/
theorem criterion {p q t : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (tp : 0<t) :
    meanSquare (flag (p*q)) (defect p q) t<(tolerance (p*q) (p+q))^2 ↔
    ((p:ℚ)^2+q^2-2)*((p:ℚ)^2-1)*(q^2-1)<t*(4*((p:ℚ)+q)+8)^2 := by
  have size : (1:ℚ)<(p:ℚ)*q := one_lt_mul_of_lt_of_le (by exact_mod_cast pp.one_lt)
    (by exact_mod_cast qp.one_lt.le)
  have den := sub_pos.mpr (one_lt_pow₀ size (by decide : 2≠0))
  have tr : (0:ℚ)<t:=by exact_mod_cast tp
  rw [iid_error pp qp ne tp,defect,tolerance]
  push_cast
  let D:=((p:ℚ)*q)^2-1
  let M:=(p:ℚ)^2+q^2-2
  let W:=4*((p:ℚ)+q)+8
  change M/D*(1-M/D)/t < (W/D)^2 ↔ _
  have dp : 0<D:=den
  have product : M/D*(1-M/D)=M*((p:ℚ)^2-1)*(q^2-1)/D^2:=by
    field_simp [dp.ne']; dsimp [D,M]; ring
  rw [div_lt_iff₀ tr,product,div_pow,div_mul_eq_mul_div,div_lt_div_iff_of_pos_right (sq_pos_of_pos dp)]
  rw [mul_comm (W^2)]

/-- On the balanced band, empirical RMS below the half-step tolerance
needs strictly more than (N−1)²/128 independent pairs. -/
theorem rms_budget {p q t : ℕ} (pp : p.Prime) (qp : q.Prime) (ord : p<q) (lo : 3≤p)
    (bal : q≤2*p) (tp : 0<t)
    (small : meanSquare (flag (p*q)) (defect p q) t<(tolerance (p*q) (p+q))^2) :
    (p*q-1)^2<128*t := by
  let N:ℚ:=(p:ℚ)*q
  have P : (3:ℚ)≤p:=by exact_mod_cast lo
  have Q : (p:ℚ)≤q:=by exact_mod_cast ord.le
  have B : (q:ℚ)≤2*p:=by exact_mod_cast bal
  have cap:=(criterion pp qp ord.ne tp).mp small
  have t0 : (0:ℚ)≤t:=by positivity
  have p3 : (3:ℚ)≤q:=P.trans Q
  have nn : (1:ℚ)≤N:=by dsimp [N]; nlinarith only [P,Q,mul_nonneg (by linarith : 0≤(p:ℚ)-1) (by linarith : 0≤(q:ℚ)-1)]
  have mark : 2*(N-1)≤(p:ℚ)^2+q^2-2:=by dsimp [N]; nlinarith only [sq_nonneg ((p:ℚ)-q)]
  have good : N^2-1 ≤ 2*(((p:ℚ)^2-1)*(q^2-1)):=by
    have a:=pow_le_pow_left₀ (by norm_num : (0:ℚ)≤3) P 2
    have b:=pow_le_pow_left₀ (by norm_num : (0:ℚ)≤3) p3 2
    dsimp [N]
    nlinarith only [a,b,mul_nonneg (show (0:ℚ)≤(p:ℚ)^2-3 by linarith only [a])
      (show (0:ℚ)≤(q:ℚ)^2-3 by linarith only [b])]
  have base : (N-1)*(N^2-1)≤((p:ℚ)^2+q^2-2)*(((p:ℚ)^2-1)*(q^2-1)) := by
    have s:=mul_le_mul_of_nonneg_left good (sub_nonneg.mpr nn)
    have gg : 0≤((p:ℚ)^2-1)*(q^2-1):=by nlinarith only [good,sq_nonneg (N-1),nn]
    nlinarith only [s,mul_le_mul_of_nonneg_right mark gg]
  have ss : 2*((p:ℚ)+q)^2≤9*N:=by
    dsimp [N]; nlinarith only [mul_nonneg (sub_nonneg.mpr B) (show (0:ℚ)≤2*q-p by linarith)]
  have hi : 3*((p:ℚ)+q+2)≤4*((p:ℚ)+q):=by linarith only [P,p3]
  have bound : (4*((p:ℚ)+q)+8)^2≤128*N:=by
    nlinarith only [ss,pow_le_pow_left₀ (by positivity : 0≤3*((p:ℚ)+q+2)) hi 2]
  have comp : N*(N-1)^2<N*(128*t):=by
    nlinarith only [cap,base,mul_le_mul_of_nonneg_left bound t0,sq_nonneg (N-1)]
  have out := lt_of_mul_lt_mul_left comp (by linarith only [nn] : 0≤N)
  have hn : 1≤p*q:=Nat.succ_le_of_lt (Nat.mul_pos pp.pos qp.pos)
  dsimp [N] at out
  exact_mod_cast (show (((p*q-1:ℕ):ℚ))^2<128*t by rwa [Nat.cast_sub hn,Nat.cast_one,Nat.cast_mul])

/-- Existing selected 221=13·17 control, with the exact threshold for this estimator. -/
theorem example_221 {t : ℕ} (tp : 0<t) :
    meanSquare (flag 221) (defect 13 17) t<(tolerance 221 30)^2 ↔ 1347≤t := by
  have h:=criterion (p:=13) (q:=17) (by decide) (by decide) (by decide) tp
  convert h.trans (show ((13:ℚ)^2+17^2-2)*(13^2-1)*(17^2-1)<t*(4*((13:ℚ)+17)+8)^2 ↔ 1347≤t from ?_) using 1
  norm_num
  constructor
  · intro l
    by_contra! e
    have r : (t:ℚ)≤1346:=by exact_mod_cast (show t≤1346 by omega)
    linarith only [l,r]
  · intro l; have r : (1347:ℚ)≤t:=by exact_mod_cast l
    linarith only [r]

end PrimeFactors.JacobiChordSampleCost
