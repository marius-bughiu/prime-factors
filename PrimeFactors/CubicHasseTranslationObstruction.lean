import PrimeFactors.CubicHasseCoefficient
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable

/-! A gap in the middle of a power of a quadratic is incompatible with a
simple nonzero root in the short-exponent characteristic range. -/
noncomputable section
namespace PrimeFactors.CubicHasseTranslationObstruction

open Polynomial
open scoped Polynomial
open CubicHasseCoefficient

variable {K : Type*} [Field K]

private lemma log_order {G A : K[X]} {z : K} {h : ℕ} (ar : A ≠ 0)
    (gz : G.IsRoot z) (simple : G.derivative.eval z ≠ 0)
    (ode : G*A.derivative = C (h:K)*G.derivative*A) :
    (A.rootMultiplicity z : K) = (h:K) := by
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr gz
  obtain ⟨v, hv, nd⟩ := A.exists_eq_pow_rootMultiplicity_mul_and_not_dvd ar z
  let m := A.rootMultiplicity z
  let Y : K[X] := X-C z
  have hn : Y ≠ 0 := X_sub_C_ne_zero z
  have ez : Y.eval z = 0 := by simp [Y]
  have dy : Y.derivative = 1 := by simp [Y]
  have gn : g.eval z ≠ 0 := by
    simpa [hg,derivative_mul] using simple
  have vn : v.eval z ≠ 0 := fun eq => nd (dvd_iff_isRoot.mpr eq)
  have reduce : Y * (Y^m*v).derivative = Y^m * (C (m:K)*v+Y*v.derivative) := by
    cases m with
    | zero => simp
    | succ k =>
      rw [derivative_mul,derivative_pow_succ, dy, pow_succ]
      push_cast
      simp only [map_add,map_one]
      ring
  change A = Y^m*v at hv
  change G = Y*g at hg
  rw [hg, hv, derivative_mul (f:=Y) (g:=g), dy, one_mul] at ode
  have eq : Y^m*(g*(C (m:K)*v+Y*v.derivative)) =
      Y^m*(C (h:K)*(g+Y*g.derivative)*v) := by
    calc
      _ = g * (Y*(Y^m*v).derivative) := by rw [reduce]; ring
      _ = _ := by linear_combination ode
  have e := congrArg (eval z) (mul_left_cancel₀ (pow_ne_zero m hn) eq)
  simp only [eval_mul,eval_add,eval_C,ez,zero_mul,add_zero] at e
  apply (mul_left_inj' (mul_ne_zero gn vn)).mp
  linear_combination e

private def lower (P : K[X]) (h : ℕ) : K[X] :=
  ∑ i ∈ Finset.range h, monomial i (P.coeff i)

private lemma lower_coeff (P : K[X]) (h i : ℕ) :
    (lower P h).coeff i = if i<h then P.coeff i else 0 := by
  classical
  simp [lower,finset_sum_coeff,coeff_monomial]

/-- At least one of the two central coefficients survives. -/
theorem middle_pair {q h : ℕ} [CharP K q] (hh : 0<h) (small : h<q)
    {G : K[X]} (deg : G.natDegree≤2) (unit : G.coeff 0 ≠ 0)
    {z : K} (root : G.IsRoot z) (simple : G.derivative.eval z ≠ 0) :
    (G^h).coeff h ≠ 0 ∨ (G^h).coeff (h+1) ≠ 0 := by
  classical
  by_contra! vanish
  let A := lower (G^h) h
  have low : A.natDegree ≤ h-1 := natDegree_le_iff_coeff_eq_zero.mpr (by
    intro i hi
    rw [show A=lower (G^h) h from rfl,lower_coeff,if_neg (by omega)])
  have ar : A ≠ 0 := by
    intro eq
    have e := congrArg (fun P : K[X] => P.coeff 0) eq
    rw [coeff_zero_eq_eval_zero] at unit
    change (lower (G^h) h).coeff 0 = (0:K[X]).coeff 0 at e
    rw [lower_coeff,if_pos hh,coeff_zero,coeff_zero_eq_eval_zero,eval_pow] at e
    exact pow_ne_zero h unit e
  have gap : (X:K[X])^(h+2) ∣ G^h-A := X_pow_dvd_iff.mpr (by
    intro i hi
    rw [coeff_sub,show A=lower (G^h) h from rfl,lower_coeff]
    split_ifs with lt
    · simp
    · rcases (show i=h ∨ i=h+1 by omega) with rfl|rfl <;> simp [vanish])
  obtain ⟨B,hB⟩ := gap
  let op (P : K[X]) := G*P.derivative-C (h:K)*G.derivative*P
  have zero : op (G^h) = 0 := by
    unfold op
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    rw [derivative_pow_succ,pow_succ]
    push_cast
    simp only [map_add,map_one]
    ring
  have high : (X:K[X])^(h+1) ∣ op ((X:K[X])^(h+2)*B) := by
    refine ⟨G*(C ((h+2:ℕ):K)*B+X*B.derivative)-C (h:K)*G.derivative*X*B, ?_⟩
    unfold op
    rw [derivative_mul,derivative_pow_succ,pow_succ (X:K[X]) (h+1)]
    simp only [derivative_X,mul_one]
    push_cast
    simp only [map_add,map_one]
    norm_num [map_ofNat]
    ring
  have div : (X:K[X])^(h+1) ∣ op A := by
    have sum : op (G^h) = op A + op ((X:K[X])^(h+2)*B) := by
      nth_rw 1 [show G^h=A+X^(h+2)*B by linear_combination hB]
      unfold op
      rw [derivative_add]
      ring
    rw [zero] at sum
    exact (dvd_add_left high).mp (sum ▸ dvd_zero _)
  have dsmall : (op A).natDegree ≤ h := by
    have d1 : (G*A.derivative).natDegree ≤ h := by
      by_cases con : A.natDegree = 0
      · rw [derivative_of_natDegree_zero con,mul_zero,natDegree_zero]; omega
      exact natDegree_mul_le.trans (by have := natDegree_derivative_lt con; omega)
    have d2 : (C (h:K)*G.derivative*A).natDegree ≤ h := by
      have dg := natDegree_derivative_le G
      have dc := natDegree_C_mul_le (h:K) G.derivative
      exact natDegree_mul_le.trans (by omega)
    exact (natDegree_sub_le ..).trans (max_le d1 d2)
  have ode : op A = 0 := by
    apply Classical.byContradiction
    intro nonzero
    have e := natDegree_le_of_dvd div nonzero
    rw [natDegree_X_pow] at e
    omega
  have orders := log_order ar root simple (sub_eq_zero.mp ode)
  have bound := natDegree_le_of_dvd (A.pow_rootMultiplicity_dvd z) ar
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at bound
  have equal := CharP.natCast_injOn_Iio K q
    (show A.rootMultiplicity z<q by omega) small orders
  omega

private lemma translate_hasse (P : K[X]) (k : ℕ) (s : K) :
    hasseDeriv k (taylor s P) = taylor s (hasseDeriv k P) := by
  ext j
  rw [hasseDeriv_coeff,taylor_coeff,taylor_coeff]
  have e := LinearMap.congr_fun (hasseDeriv_comp (R:=K) j k) P
  simp only [LinearMap.comp_apply,LinearMap.smul_apply] at e
  rw [e,nsmul_eq_mul,eval_mul,eval_natCast,Nat.choose_symm_add]

private lemma shift_translate (F : K[X]) (h : ℕ) (s : K) :
    shift (taylor s F) h = taylor s (shift F h) := by
  simpa only [shift,taylor_apply,pow_comp] using translate_hasse (F^h) (2*h) s

private lemma shift_map {L : Type*} [Field L] (φ : K →+* L) (F : K[X]) (h : ℕ) :
    shift (F.map φ) h = (shift F h).map φ := by
  ext j
  simp [shift,hasseDeriv_coeff,← Polynomial.map_pow,coeff_map]

private lemma rooted_shift {q h : ℕ} [CharP K q] (hh : 0<h) (small : h<q)
    (partner : ((2*h+1:ℕ):K) ≠ 0) {G : K[X]} (deg : G.natDegree≤2)
    (unit : G.coeff 0 ≠ 0) {z : K} (root : G.IsRoot z) (simple : G.derivative.eval z ≠ 0) :
    shift (X*G) h ≠ 0 := by
  intro vanish
  rcases middle_pair hh small deg unit root simple with a|b
  · apply a
    have e := congrArg (fun P : K[X] => P.coeff 0) vanish
    simpa [shift,hasseDeriv_coeff,mul_pow,show 2*h=h+h by omega] using e
  · apply b
    have e := congrArg (fun P : K[X] => P.coeff 1) vanish
    simp only [shift,hasseDeriv_coeff,mul_pow,coeff_zero,add_comm 1 (2*h),
      Nat.choose_succ_self_right] at e
    rw [show 2*h+1=h+1+h by omega,coeff_X_pow_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (by simpa only [show h+1+h=2*h+1 by omega] using partner)

private lemma simple_derivative {F : K[X]} (sep : F.Separable) {z : K} (root : F.IsRoot z) :
    F.derivative.eval z ≠ 0 := sep.eval₂_derivative_ne_zero (RingHom.id K) root

private lemma closed_shift [IsAlgClosed K] {q h : ℕ} [CharP K q] (hh : 0<h)
    (small : h<q) (partner : ((2*h+1:ℕ):K) ≠ 0)
    {F : K[X]} (degree : F.natDegree=3) (sep : F.Separable) : shift F h ≠ 0 := by
  obtain ⟨s,root⟩ := IsAlgClosed.exists_root F (fun eq => by
    have bound : F.natDegree=0 := natDegree_eq_zero_iff_degree_le_zero.mpr eq.le
    rw [degree] at bound; contradiction)
  let T := taylor s F
  have tdeg : T.natDegree=3 := (natDegree_taylor ..).trans degree
  have te : T.IsRoot 0 := by simpa [T,IsRoot,taylor_eval] using root
  obtain ⟨G,eq⟩ := dvd_iff_isRoot.mpr te
  simp only [map_zero,sub_zero] at eq
  have nonzero : G ≠ 0 := by intro z; simp [eq,z] at tdeg
  have deg : G.natDegree=2 := by rw [eq,natDegree_mul X_ne_zero nonzero,natDegree_X] at tdeg; omega
  have tder : T.derivative = taylor s F.derivative := by simp [T,taylor_apply,derivative_comp]
  have d0 := simple_derivative sep root
  have unit : G.coeff 0 ≠ 0 := by
    have e : T.derivative.eval 0 ≠ 0 := by simpa [tder,taylor_eval] using d0
    simpa [eq,derivative_mul,coeff_zero_eq_eval_zero] using e
  obtain ⟨z,gz⟩ := IsAlgClosed.exists_root G (fun eq => by
    have bound : G.natDegree=0 := natDegree_eq_zero_iff_degree_le_zero.mpr eq.le
    rw [deg] at bound; contradiction)
  have fz : F.IsRoot (z+s) := by
    have e : T.IsRoot z := by simp [eq,IsRoot,show G.eval z=0 from gz]
    simpa [T,IsRoot,taylor_eval] using e
  have simple : G.derivative.eval z ≠ 0 := by
    have e : T.derivative.eval z ≠ 0 := by simpa [tder,taylor_eval] using simple_derivative sep fz
    intro vanish
    exact e (by simp [eq,derivative_mul,show G.eval z=0 from gz,vanish])
  intro zero
  have v := rooted_shift hh small partner deg.le unit gz simple
  exact v (by rw [←eq,show T=taylor s F from rfl,shift_translate,zero,map_zero])

/-- Every separable cubic survives the partner half-index in characteristic q.
The roots of the cubic need not belong to the ground field. -/
theorem separable_shift {q h : ℕ} [CharP K q] (hh : 0<h) (small : h<q)
    (partner : ¬ q ∣ 2*h+1) {F : K[X]} (degree : F.natDegree=3) (sep : F.Separable) :
    shift F h ≠ 0 := by
  let φ := algebraMap K (AlgebraicClosure K)
  have n : ((2*h+1:ℕ):AlgebraicClosure K) ≠ 0 :=
    fun e => partner ((CharP.cast_eq_zero_iff _ q _).mp e)
  have v := closed_shift hh small n (F:=F.map φ) ((natDegree_map φ).trans degree) sep.map
  intro zero
  exact v (by rw [shift_map,zero,Polynomial.map_zero])

/-- A cubic with a double root and a distinct remaining root survives at the
double root, even for an own-index exponent. The factorization can be used
after scalar extension. -/
theorem double_shift (u v : K) (G : K[X]) (h : ℕ)
    (shape : taylor u G = X^2*(X+C v)) (distinct : v ≠ 0) : shift G h ≠ 0 := by
  intro vanish
  have e := congrArg (fun P : K[X] => P.coeff 0) (shift_translate G h u)
  rw [shape,vanish,map_zero] at e
  simp only [shift,hasseDeriv_coeff,zero_add,Nat.choose_self,Nat.cast_one,one_mul,
    mul_pow,←pow_mul,coeff_zero] at e
  rw [show (X^ (2*h)*(X+C v)^h : K[X]).coeff (2*h) =
    ((X+C v)^h : K[X]).coeff 0 by simpa using coeff_X_pow_mul ((X+C v)^h) (2*h) 0,
    coeff_zero_eq_eval_zero,eval_pow,eval_add,eval_X,eval_C,zero_add] at e
  exact pow_ne_zero h distinct e

/-- At a triple root, the possible failure is exactly a binomial carry. -/
theorem triple_shift_iff {q : ℕ} [CharP K q] (u : K) (h : ℕ) :
    shift ((X-C u)^3) h = 0 ↔ q ∣ (3*h).choose (2*h) := by
  have translate := shift_translate ((X-C u)^3) h u
  have t : taylor u ((X-C u)^3) = X^3 := by simp [taylor_apply,sub_comp,pow_comp]
  rw [t] at translate
  have van : shift ((X-C u)^3) h=0 ↔ shift (X^3:K[X]) h=0 :=
    ⟨fun z => by rw [translate,z,map_zero], fun z => taylor_injective u (by rw [←translate,z,map_zero])⟩
  rw [van,shift,←pow_mul,←monomial_one_right_eq_X_pow,hasseDeriv_monomial,
    monomial_eq_zero_iff,mul_one,CharP.cast_eq_zero_iff K q]

private lemma scale_shift (a : K) (unit : a≠0) (F : K[X]) (h : ℕ) :
    shift (C a*F) h=0 ↔ shift F h=0 := by
  have eq : shift (C a*F) h = C (a^h)*shift F h := by
    ext i
    simp only [shift,mul_pow,←C_pow,hasseDeriv_coeff,coeff_C_mul]
    ring
  rw [eq,mul_eq_zero,or_iff_right (by simpa using pow_ne_zero h unit)]

private lemma node {x y : K} (different : x≠y) (h : ℕ) :
    shift ((X-C x)^2*(X-C y)) h≠0 := by
  apply double_shift x (x-y) _ _ _ (sub_ne_zero.mpr different)
  simp only [taylor_apply,mul_comp,pow_comp,sub_comp,X_comp,C_comp,C_sub]
  ring

private lemma closed_classification [IsAlgClosed K] {q h : ℕ} [CharP K q] (hh : 0<h)
    (small : h<q) (partner : ¬q ∣ 2*h+1) {F : K[X]} (deg : F.natDegree=3) :
    shift F h=0 ↔ (q ∣ (3*h).choose (2*h)) ∧ ∃ x : K, F=C F.leadingCoeff*(X-C x)^3 := by
  classical
  have nz : F ≠ 0 := by intro z; simp [z] at deg
  have lc := leadingCoeff_ne_zero.mpr nz
  constructor
  · intro vanish
    have split := IsAlgClosed.splits F
    have card : F.roots.card=3 := by simpa [deg] using (natDegree_eq_card_roots split).symm
    obtain ⟨x,y,z,roots⟩ := Multiset.card_eq_three.mp card
    have fac := eq_prod_roots_of_splits_id split
    rw [roots] at fac
    simp [Multiset.insert_eq_cons] at fac
    let L (w : K) : K[X] := X-C w
    have factor : F=C F.leadingCoeff*(L x*(L y*L z)) := fac
    have vanish' : shift (L x*(L y*L z)) h=0 :=
      (scale_shift _ lc _ _).mp ((congrArg (fun P => shift P h) factor.symm).trans vanish)
    by_cases xy : x=y
    · subst y
      by_cases xz : x=z
      · subst z
        have triple : F=C F.leadingCoeff*(X-C x)^3 := by calc
          _ = _ := factor
          _ = _ := by unfold L; ring
        exact ⟨(triple_shift_iff x h).mp (by
          change shift (L x^3) h=0
          convert vanish' using 2; ring),x,triple⟩
      · exact (node xz h (by change shift (L x^2*L z) h=0; convert vanish' using 2; ring)).elim
    by_cases xz : x=z
    · subst z
      exact (node xy h (by change shift (L x^2*L y) h=0; convert vanish' using 2; ring)).elim
    by_cases yz : y=z
    · subst z
      exact (node (Ne.symm xy) h (by change shift (L y^2*L x) h=0; convert vanish' using 2; ring)).elim
    have sep : F.Separable := (nodup_roots_iff_of_splits nz split).mp (by simp [roots,xy,xz,yz])
    exact (separable_shift hh small partner deg sep vanish).elim
  · rintro ⟨carry,x,fac⟩
    exact (congrArg (fun P => shift P h) fac).trans ((scale_shift _ lc _ _).mpr ((triple_shift_iff x h).mpr carry))

/-- Complete criterion including singular cubics and arbitrary nonzero leading
coefficient. The triple-root test takes place in the algebraic closure. -/
theorem classification {q h : ℕ} [CharP K q] (hh : 0<h) (small : h<q)
    (partner : ¬q ∣ 2*h+1) {F : K[X]} (deg : F.natDegree=3) :
    shift F h=0 ↔ (q ∣ (3*h).choose (2*h)) ∧
      ∃ x : AlgebraicClosure K, F.map (algebraMap K (AlgebraicClosure K)) =
        C (algebraMap K (AlgebraicClosure K) F.leadingCoeff)*(X-C x)^3 := by
  let φ := algebraMap K (AlgebraicClosure K)
  rw [←Polynomial.map_eq_zero φ,←shift_map]
  simpa only [leadingCoeff_map] using
    closed_classification hh small partner (F:=F.map φ) ((natDegree_map φ).trans deg)

/-- At distinct balanced prime indices the condition on characteristic is automatic. -/
theorem partner_shift {p q h : ℕ} [Fact p.Prime] [Fact q.Prime] (half : p=2*h+1)
    (diff : p≠q) (balanced : p<2*q) {F : (ZMod q)[X]}
    (degree : F.natDegree=3) (sep : F.Separable) : shift F h ≠ 0 := by
  have pp := (Fact.out : p.Prime)
  have no : ¬q∣p := fun dv => diff ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) pp).mp dv).symm
  exact separable_shift (by have := pp.one_lt; omega) (by omega) (half ▸ no) degree sep

end PrimeFactors.CubicHasseTranslationObstruction
