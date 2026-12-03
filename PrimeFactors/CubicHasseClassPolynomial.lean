import PrimeFactors.CubicHasseQuadraticCM

/-! Taking a bounded power in a finite monogenic algebra removes the
obstruction from coincident geometric roots, at every characteristic. -/
noncomputable section
namespace PrimeFactors.CubicHasseClassPolynomial

open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type*} [Field K]

private lemma factors_dvd_power (Q : K[X]) (roots : Multiset K)
    (all : ∀u∈roots,Q.IsRoot u) :
    (roots.map (fun x=>X-C x)).prod ∣ Q^roots.card := by
  induction roots using Multiset.induction_on with
  | empty => simp
  | cons u rest ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,pow_succ']
    exact mul_dvd_mul (dvd_iff_isRoot.mpr (all u (Multiset.mem_cons_self ..)))
      (ih fun z hz=>all z (Multiset.mem_cons_of_mem hz))

/-- The exponent is a universal bound on the nilpotence index of a
monogenic algebra. No separability assumption is needed. -/
theorem radical_power [IsAlgClosed K] (H Q : K[X]) (monic : H.Monic) :
    H∣Q^H.natDegree ↔ ∀u,H.IsRoot u→Q.IsRoot u := by
  constructor
  · intro dv u hm
    obtain ⟨B,hB⟩:=dv
    have e:=congrArg (eval u) hB
    rw [eval_mul,hm,zero_mul,eval_pow] at e
    by_contra active
    exact pow_ne_zero _ active e
  · intro all
    have hcard : H.roots.card=H.natDegree := by
      simpa only [map_id] using (natDegree_eq_card_roots (IsAlgClosed.splits H)).symm
    have h:=factors_dvd_power Q H.roots (fun z hz=>all z ((mem_roots monic.ne_zero).mp hz))
    rw [prod_multiset_X_sub_C_of_monic_of_roots_card_eq monic hcard,hcard] at h
    exact h

/-- In a separable algebra no power is necessary. -/
theorem reduced [IsAlgClosed K] (H Q : K[X]) (monic : H.Monic) (sep : H.Separable) :
    H∣Q ↔ ∀u,H.IsRoot u→Q.IsRoot u := by
  constructor
  · rintro ⟨B,rfl⟩ u hu; exact (eval_mul ..).trans ((congrArg (· * B.eval u) hu).trans (zero_mul _))
  · intro all
    have dv:=(radical_power H Q monic).2 all
    exact sep.squarefree.isRadical _ _ dv

/-- The upper exponent cannot be uniformly decreased for general
monogenic rings: X has multiplicity d in X^d. -/
theorem exponent_sharp (d e : ℕ) (less : e<d) :
    (∀u : K,((X:K[X])^d).IsRoot u→(X:K[X]).IsRoot u) ∧ ¬((X:K[X])^d ∣ X^e) := by
  constructor
  · intro u z
    rw [IsRoot,eval_X]
    by_contra ne
    exact pow_ne_zero d ne (by simpa [IsRoot] using z)
  · intro dv
    have b:=natDegree_le_of_dvd dv (pow_ne_zero e (X_ne_zero: (X:K[X])≠0))
    exact (not_le_of_gt less) (by simpa using b)

variable {H : ℤ[X]} (monic : H.Monic)

noncomputable def coordinateGcd (x : AdjoinRoot H) :=
  (range H.natDegree).gcd fun i=>((AdjoinRoot.modByMonicHom monic x).coeff i).natAbs

def IsJ (H : ℤ[X]) (u : K) := H.eval₂ (Int.castRingHom K) u=0

noncomputable def atRoot (u : K) (hr : IsJ H u) : AdjoinRoot H→+*K :=
  AdjoinRoot.lift (Int.castRingHom K) u hr

private theorem representative_zero {p : ℕ} [CharP K p] (pos : 0<H.natDegree) (Q : ℤ[X]) :
    p∣coordinateGcd monic (AdjoinRoot.mk H Q) ↔
      H.map (Int.castRingHom K) ∣ Q.map (Int.castRingHom K) := by
  let f:=Int.castRingHom K
  have sm:=natDegree_modByMonic_lt Q monic
    (show H≠1 by intro e;rw [e,natDegree_one] at pos;omega)
  have cast (a : ℤ) : p∣a.natAbs ↔ (a:K)=0 := by
    rw [CharP.intCast_eq_zero_iff K p,←Int.natAbs_dvd_natAbs];simp
  rw [←modByMonic_eq_zero_iff_dvd (monic.map (Int.castRingHom K)),←map_modByMonic _ monic,
    coordinateGcd,Finset.dvd_gcd_iff,AdjoinRoot.modByMonicHom_mk]
  simp only [mem_range,cast]
  constructor
  · intro all
    ext i
    rw [coeff_zero,coeff_map]
    rcases lt_or_ge i H.natDegree with low|high
    · exact all i low
    · rw [coeff_eq_zero_of_natDegree_lt (sm.trans_le high),map_zero]
  · intro zero i _
    have e:=congrArg (fun P:K[X]=>P.coeff i) zero
    simpa only [coeff_map,coeff_zero,Int.coe_castRingHom] using e

/-- A rank-d algebra element vanishes at every geometric root exactly
when every integer coordinate of its d-th power is divisible by p. -/
theorem coordinate_test {p : ℕ} [CharP K p] [IsAlgClosed K] (pos : 0<H.natDegree) (x : AdjoinRoot H) :
    p∣coordinateGcd monic (x^H.natDegree) ↔ ∀(u:K) (hu:IsJ H u),atRoot u hu x=0 := by
  obtain ⟨Q,rfl⟩:=AdjoinRoot.mk_surjective x
  rw [←map_pow,representative_zero (K:=K) monic pos,Polynomial.map_pow,
    ←monic.natDegree_map (Int.castRingHom K),radical_power _ _ (monic.map _)]
  simp only [IsRoot,eval_map,IsJ,atRoot,AdjoinRoot.lift_mk]

/-- At squarefree class-polynomial reduction the same equivalence holds
for the original coordinates themselves. -/
theorem raw_coordinate_test {p : ℕ} [CharP K p] [IsAlgClosed K] (pos : 0<H.natDegree)
    (sep : (H.map (Int.castRingHom K)).Separable) (x : AdjoinRoot H) :
    p∣coordinateGcd monic x ↔ ∀(u:K) (hu:IsJ H u),atRoot u hu x=0 := by
  obtain ⟨Q,rfl⟩:=AdjoinRoot.mk_surjective x
  rw [representative_zero (K:=K) monic pos,reduced _ _ (monic.map _) sep]
  simp only [IsRoot,eval_map,IsJ,atRoot,AdjoinRoot.lift_mk]

end PrimeFactors.CubicHasseClassPolynomial
