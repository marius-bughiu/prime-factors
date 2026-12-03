import PrimeFactors.CubicHasseParametricCurves
import PrimeFactors.CubicHasseRandomCurvesBounds

/-! The exact two-prime sample for a common public parameter and the
conditional density charge for a nonconstant curve family. -/
noncomputable section
namespace PrimeFactors.CubicHasseParametricCurvesPopulation
open Finset CubicHasseParametricCurves CubicHasseRandomCurvesBounds
open CubicHasseRandomCurvesPopulation
open scoped Classical
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

noncomputable def lift (co : p.Coprime q) (L : Finset (ZMod p)) (R : Finset (ZMod q)) :=
  (L×ˢR).map (ZMod.chineseRemainder co).symm.toEquiv.toEmbedding

noncomputable def good (co : p.Coprime q) (A : Family p) (B : Family q) := lift co A.domain B.domain
noncomputable def separated (co : p.Coprime q) (A : Family p) (B : Family q) :=
  lift co (hits A) (B.domain \ hits B) ∪ lift co (A.domain \ hits A) (hits B)

omit [Fact p.Prime] [Fact q.Prime] in
theorem mem_lift (co : p.Coprime q) (L : Finset (ZMod p)) (R : Finset (ZMod q)) (t : ZMod (p*q)) :
    t∈lift co L R ↔ ((ZMod.chineseRemainder co) t).1∈L ∧ ((ZMod.chineseRemainder co) t).2∈R := by
  rw [lift,mem_map_equiv,mem_product];rfl

theorem counts (co : p.Coprime q) (A : Family p) (B : Family q) :
    (good co A B).card=A.domain.card*B.domain.card ∧
    (separated co A B).card=(hits A).card*(B.domain.card-(hits B).card)+
      (A.domain.card-(hits A).card)*(hits B).card := by
  have dis : Disjoint (lift co (hits A) (B.domain \ hits B)) (lift co (A.domain \ hits A) (hits B)):=by
    apply disjoint_left.mpr
    intro t h s
    exact (mem_sdiff.mp ((mem_lift ..).mp s).1).2 ((mem_lift ..).mp h).1
  rw [separated,card_union_of_disjoint dis]
  simp [good,lift,card_sdiff (hits_sub _)]

noncomputable def risk (co : p.Coprime q) (A : Family p) (B : Family q) : ℝ :=
  (separated co A B).card/(good co A B).card

theorem probability (co : p.Coprime q) (A : Family p) (B : Family q)
    (pa : 0<A.domain.card) (qb : 0<B.domain.card) :
    risk co A B=(hits A).card/(A.domain.card:ℝ)+(hits B).card/(B.domain.card:ℝ)-
       2*((hits A).card/(A.domain.card:ℝ))*((hits B).card/(B.domain.card:ℝ)) := by
  obtain ⟨total,hit⟩:=counts co A B
  rw [risk,total,hit]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (card_le_card (hits_sub _))]
  have pne : (A.domain.card:ℝ)≠0:=by exact_mod_cast pa.ne'
  have qne : (B.domain.card:ℝ)≠0:=by exact_mod_cast qb.ne'
  field_simp [pne,qne];ring

theorem finite_bound (co : p.Coprime q) (A : Family p) (B : Family q)
    (pa : 0<A.domain.card) (qb : 0<B.domain.card) (lp : 3<p) (lq : 3<q)
    (a : nonconstant A.num A.den) (b : nonconstant B.num B.den) :
    risk co A B ≤ (ss p).card*(max A.num.natDegree A.den.natDegree:ℕ)/(A.domain.card:ℝ)+
      (ss q).card*(max B.num.natDegree B.den.natDegree:ℕ)/(B.domain.card:ℝ) := by
  have x:=parameter_bound lp A a
  have y:=parameter_bound lq B b
  rw [probability co A B pa qb]
  apply le_trans (sub_le_self _ (by positivity))
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ (by positivity);exact_mod_cast x
  · apply div_le_div_of_nonneg_right _ (by positivity);exact_mod_cast y

set_option exponentiation.threshold 8192
private theorem one_factor (p : ℕ) [Fact p.Prime] (pub : Published p) (l : 2^1023≤p)
    (u : p<2^1024) {G d : ℕ} (covered : p≤2*G) (pos : 0<d) :
    ((ss p).card:ℝ)*d/G < (d:ℝ)/2^502 := by
  have dens:=local_density pub l u
  have lo : (2:ℝ)^511≤Real.sqrt p:=by
    apply Real.le_sqrt_of_sq_le
    have le : 2^(511*2)≤p:=le_trans (by decide) l
    exact_mod_cast (show 2^(511*2)≤p from le)
  have pl : 0<(p:ℝ):=by positivity
  have s : 0<Real.sqrt p:=Real.sqrt_pos.mpr pl
  have re : 210/Real.sqrt p < 1/(2:ℝ)^503:=by
    rw [div_lt_div_iff₀ s (by positivity)]
    nlinarith only [lo,show (210:ℝ)*2^503<2^511 by norm_num]
  have z:=(div_lt_div_iff₀ pl (by positivity : 0<(2:ℝ)^503)).mp (dens.trans re)
  have gp : 0<G:=by omega
  have cov : (p:ℝ)≤2*G:=by exact_mod_cast covered
  have zz : ((ss p).card:ℝ)*2^502 < G:=by
    have e : (2:ℝ)^503=2*2^502:=by norm_num
    rw [e] at z
    linarith
  rw [div_lt_div_iff₀ (show (0:ℝ)<G by exact_mod_cast gp) (by positivity)]
  have scale:=mul_lt_mul_of_pos_right zz (show (0:ℝ)<d by exact_mod_cast pos)
  linarith only [scale]

/-- At least half of the parameters are admitted at each prime. The bound
depends on the supplied rational degrees and holds pointwise at full width. -/
theorem full_width (co : p.Coprime q) (A : Family p) (B : Family q)
    (P : Published p) (Q : Published q) (pl : 2^1023≤p) (pu : p<2^1024)
    (ql : 2^1023≤q) (qu : q<2^1024)
    (a : nonconstant A.num A.den) (b : nonconstant B.num B.den) {d : ℕ}
    (degP : max A.num.natDegree A.den.natDegree≤d)
    (degQ : max B.num.natDegree B.den.natDegree≤d) (dp : 0<d)
    (cp : p≤2*A.domain.card) (cq : q≤2*B.domain.card) :
    risk co A B < (d:ℝ)/2^501 := by
  have x:=finite_bound co A B (by omega) (by omega) (by omega) (by omega) a b
  have lp:=one_factor p P pl pu cp dp
  have lq:=one_factor q Q ql qu cq dp
  have mono {n : ℕ} [Fact n.Prime] (J : Family n) (deg : max J.num.natDegree J.den.natDegree≤d) :
      ((ss n).card:ℝ)*(max J.num.natDegree J.den.natDegree:ℕ)/J.domain.card≤
      ((ss n).card:ℝ)*d/J.domain.card:=by
    gcongr
  have cap:=x.trans (add_le_add (mono A degP) (mono B degQ))
  linarith

end PrimeFactors.CubicHasseParametricCurvesPopulation
