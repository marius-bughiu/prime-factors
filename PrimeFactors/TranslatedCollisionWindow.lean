import PrimeFactors.CollisionInterceptWindow
import PrimeFactors.CollisionVertexLift

/-! Independent pairs of local intercept targets can be assembled by a sum of
fixed CRT toggles. Centering at the full period bounds the baby-index shift
independently of the number of CRT components. -/

namespace PrimeFactors.TranslatedCollisionWindow

open Finset CollisionInterceptWindow

/-- A representative of least absolute value, choosing the positive half at ties. -/
def centered (M x : ℤ) : ℤ := if 2*(x%M)≤M then x%M else x%M-M

theorem center_spec {M : ℤ} (pos : 0<M) (x : ℤ) :
    centered M x ≡ x [ZMOD M] ∧ 2*|centered M x|≤M := by
  have lo := Int.emod_nonneg x pos.ne'
  have hi := Int.emod_lt_of_pos x pos
  unfold centered
  split_ifs with half
  · exact ⟨Int.mod_modEq ..,by rwa [abs_of_nonneg lo]⟩
  · refine ⟨(Int.modEq_of_dvd ⟨1,by ring⟩ : x%M-M ≡ x%M [ZMOD M]).trans (Int.mod_modEq ..),?_⟩
    rw [abs_of_neg (sub_neg.mpr hi)]
    omega

/-- Selected factors lift from the square to the cube. -/
def component {ι : Type*} [DecidableEq ι] (r : ι → ℤ) (U : Finset ι) (i : ι) : ℤ :=
  if i∈U then (r i)^3 else (r i)^2

theorem component_product {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℤ) (U : Finset ι) :
    (∏ i, component r U i)=(∏ i, r i)^2*(∏ i ∈ U, r i) := by
  classical
  have splitFactor (i : ι) : component r U i=(r i)^2*(if i∈U then r i else 1) := by
    by_cases h : i∈U <;> simp [component,h,pow_succ]
  simp_rw [splitFactor]
  rw [Finset.prod_mul_distrib,Finset.prod_pow]
  simp

theorem component_coprime {ι : Type*} [DecidableEq ι] {r : ι → ℤ}
    (cop : Pairwise fun i j => IsCoprime (r i) (r j)) (U : Finset ι) :
    Pairwise fun i j => IsCoprime (component r U i) (component r U j) := by
  intro i j ne
  unfold component
  split_ifs <;> exact (cop ne).pow_left.pow_right

theorem square_dvd {ι : Type*} [DecidableEq ι] (r : ι → ℤ) (U : Finset ι) (i : ι) :
    (r i)^2 ∣ component r U i := by
  by_cases h : i∈U <;> simp [component,h,pow_succ]

/-- Every local congruence together is exactly one congruence at the product. -/
theorem all_components {ι : Type*} [Fintype ι] {d : ι → ℤ} {x y : ℤ}
    (cop : Pairwise fun i j => IsCoprime (d i) (d j)) :
    (∀ i, x ≡ y [ZMOD d i]) ↔ x ≡ y [ZMOD ∏ i, d i] := by
  constructor
  · intro h
    exact Int.modEq_of_dvd (Fintype.prod_dvd_of_coprime cop fun i => (h i).dvd)
  · intro h i
    exact h.of_dvd (Finset.dvd_prod_of_mem _ (mem_univ i))

noncomputable def assembled {ι : Type*} (base : ℤ) (jump : ι → ℤ) (T : Finset ι) : ℤ :=
  base+∑ i ∈ T, jump i

private theorem sum_congr_mod {ι : Type*} (I : Finset ι) (d : ℤ) (f g : ι → ℤ)
    (h : ∀ i ∈ I, f i ≡ g i [ZMOD d]) :
    (∑ i ∈ I, f i) ≡ (∑ i ∈ I, g i) [ZMOD d] := by
  rw [Int.modEq_iff_dvd,←sum_sub_distrib]
  exact dvd_sum fun i hi => (h i hi).dvd

/-- One centered base and one centered jump per CRT component suffice for
arbitrary local pairs, including pairs that are not negatives of each other. -/
theorem paired_choices {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℤ}
    {M : ℤ} (product : M=∏ i, d i) (pos : 0<M)
    (cop : Pairwise fun i j => IsCoprime (d i) (d j)) (low high : ι → ℤ) :
    ∃ base jump, 2*|base|≤M ∧ (∀ i, 2*|jump i|≤M) ∧
      ∀ (T : Finset ι) i, assembled base jump T ≡ (if i∈T then high i else low i) [ZMOD d i] := by
  classical
  let P (i : ι) := ∏ j ∈ univ.erase i, d j
  have bez (i : ι) : IsCoprime (d i) (P i) :=
    IsCoprime.prod_right fun j hj => cop (ne_of_mem_erase hj).symm
  choose x y eq using bez
  let E (i : ι) := y i*P i
  have onComponent (i j : ι) : E j ≡ (if i=j then 1 else 0) [ZMOD d i] := by
    by_cases same : i=j
    · subst j
      rw [if_pos rfl,Int.modEq_iff_dvd]
      exact ⟨x i,by dsimp [E]; linear_combination -(eq i)⟩
    · rw [if_neg same,Int.modEq_zero_iff_dvd]
      exact (dvd_prod_of_mem d (mem_erase.mpr ⟨same,mem_univ i⟩)).trans (dvd_mul_left ..)
  have project (i : ι) (v : ℤ) : centered M v ≡ v [ZMOD d i] :=
    (center_spec pos v).1.of_dvd (product ▸ dvd_prod_of_mem d (mem_univ i))
  let base := centered M (∑ j, low j*E j)
  let jump (j : ι) := centered M ((high j-low j)*E j)
  refine ⟨base,jump,(center_spec pos _).2,fun j => (center_spec pos _).2,?_⟩
  intro T i
  have baseOk : base ≡ low i [ZMOD d i] := by
    apply (project i _).trans
    have H := sum_congr_mod univ (d i) _ _ (fun j _ => (onComponent i j).mul_left (low j))
    simpa [mul_ite] using H
  have delta := sum_congr_mod T (d i) _ _ (fun j _ =>
    (project i _).trans ((onComponent i j).mul_left (high j-low j)))
  have total := baseOk.add delta
  by_cases hit : i∈T <;> simpa [assembled,jump,mul_ite,hit] using total

/-- Locally prescribed lower square residues are precisely what ensures that
the paired target can be substituted for an existing row by an integer shift. -/
theorem square_shift {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℤ} {m S B : ℤ}
    {targets : ι → ℤ} {U : Finset ι} (prod : m=∏ i, r i)
    (cop : Pairwise fun i j => IsCoprime (r i) (r j))
    (localTarget : ∀ i, S ≡ targets i [ZMOD component r U i])
    (compatible : ∀ i, targets i ≡ B [ZMOD (r i)^2]) :
    ∃ z : ℤ, S-B=m^2*z := by
  rw [prod,←Finset.prod_pow]
  exact Fintype.prod_dvd_of_coprime (fun i j ne => (cop ne).pow_left.pow_right)
    fun i => (((localTarget i).of_dvd (square_dvd ..)).trans (compatible i)).symm.dvd

/-- Pairwise coprimality supplies the complementary factor needed to put the
square and the selected local cube together. -/
theorem complementary {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℤ}
    (cop : Pairwise fun i j => IsCoprime (r i) (r j)) (i : ι) :
    ∃ c : ℤ, (∏ j, r j)=r i*c ∧ IsCoprime (r i) c := by
  exact ⟨∏ j ∈ univ.erase i, r j,(mul_prod_erase univ r (mem_univ i)).symm,
    IsCoprime.prod_right fun j hj => cop (ne_of_mem_erase hj).symm⟩

/-- At a component r occurring just once in m, requiring m² and r³ to
divide an integer is equivalent to requiring r*m² to divide it. -/
theorem square_cube {r m co E : ℤ} (rn : r≠0) (factor : m=r*co) (cop : IsCoprime r co) :
    m^2 ∣ E ∧ r^3 ∣ E ↔ r*m^2 ∣ E := by
  constructor
  · rintro ⟨⟨k,hk⟩,⟨u,hu⟩⟩
    have d : r ∣ co^2*k := by
      refine ⟨u,mul_left_cancel₀ (pow_ne_zero 2 rn) ?_⟩
      rw [factor] at hk
      linear_combination hu-hk
    obtain ⟨v,hv⟩ := cop.pow_right.dvd_of_dvd_mul_left d
    exact ⟨v,by rw [hk,hv]; ring⟩
  · intro h
    exact ⟨(dvd_mul_left ..).trans h,(show r^3 ∣ r*m^2 from ⟨co^2,by rw [factor]; ring⟩).trans h⟩

/-- The selected cubic root target at a representative local lane reaches
the requested vertex of the actual globally translated row. -/
theorem vertex_of_cubic {r : ℕ} [Fact r.Prime] {m co N a t j b c j₀ η R S z : ℤ}
    (odd : 2<r) (mn : m≠0) (factor : m=(r:ℤ)*co) (cop : IsCoprime (r:ℤ) co)
    (aw : (a:ZMod r)≠0) (jw : (j:ZMod r)≠0)
    (row : QuadraticCollisionRows.Encodes N m j a b c t)
    (shift : S=QuadraticCollisionRows.intercept m j a b+m^2*z)
    (lane : j₀ ≡ j [ZMOD (r:ℤ)]) (residue : R ≡ S [ZMOD (r:ℤ)^3])
    (cube : (r:ℤ)^3 ∣ 4*a*N*t-R^2-4*a*j₀*η*m^2) :
    CollisionVertexLift.vertex (a:ZMod r) b ((c:ZMod r)+j*z) j=(η:ZMod r) := by
  apply (CollisionVertexLift.lift_iff η z odd mn ⟨co,factor⟩ aw jw row).mp
  rw [←shift]
  apply (square_cube (by exact_mod_cast (show r≠0 by omega)) factor cop).mp
  constructor
  · refine ⟨4*a*c-b^2-2*QuadraticCollisionRows.intercept m j a b*z-m^2*z^2-4*a*j*η,?_⟩
    rw [shift]
    linear_combination -(CollisionVertexLift.discriminant row)
  · obtain ⟨u,hu⟩ := residue.dvd
    obtain ⟨v,hv⟩ := lane.dvd
    obtain ⟨w,hw⟩ := cube
    refine ⟨w-u*(S+R)-4*a*η*co^2*v,?_⟩
    rw [factor] at hw ⊢
    linear_combination hw-(S+R)*hu-4*a*η*((r:ℤ)*co)^2*hv

/-- Global recentering changes the baby translation only by a multiple of L.
The centered representative yields a half-L physical window around the old row. -/
theorem recenter {m S B z : ℤ} {L : ℕ} (period : 0<m^2*(L:ℤ))
    (short : |B|<m^2) (shift : S-B=m^2*z) :
    ∃ v h : ℤ, centered (m^2*(L:ℤ)) S-S=(m^2*(L:ℤ))*h ∧
      centered (m^2*(L:ℤ)) S-B=m^2*v ∧ v=z+(L:ℤ)*h ∧
      v ≡ z [ZMOD (L:ℤ)] ∧ v.natAbs≤(L+1)/2 := by
  have c := center_spec period S
  obtain ⟨h,hh⟩ := c.1.symm.dvd
  let v := z+(L:ℤ)*h
  have hh' : centered (m^2*(L:ℤ)) S-B=m^2*v := by dsimp [v]; linear_combination hh+shift
  exact ⟨v,h,hh,hh',rfl,Int.modEq_of_dvd ⟨-h,by dsimp [v]; ring⟩,
    (shift_bound (by simpa only [mul_comm] using c.2) short hh').2⟩

/-- At the mixed square/cube modulus, recentering preserves every selected
local target and supplies a bounded translation for any compatible old row. -/
theorem centered_targets {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℤ}
    {m S B : ℤ} {L : ℕ} {targets : ι → ℤ} {U : Finset ι}
    (prod : m=∏ i, r i) (selected : (L:ℤ)=∏ i ∈ U, r i) (period : 0<m^2*(L:ℤ))
    (cop : Pairwise fun i j => IsCoprime (r i) (r j))
    (localTarget : ∀ i, S ≡ targets i [ZMOD component r U i])
    (compatible : ∀ i, targets i ≡ B [ZMOD (r i)^2]) (short : |B|<m^2) :
    (∀ i, centered (m^2*(L:ℤ)) S ≡ targets i [ZMOD component r U i]) ∧
    ∃ z v : ℤ, S-B=m^2*z ∧ centered (m^2*(L:ℤ)) S-B=m^2*v ∧
      v ≡ z [ZMOD (L:ℤ)] ∧ v.natAbs≤(L+1)/2 := by
  have full : m^2*(L:ℤ)=∏ i, component r U i := by rw [component_product,←prod,←selected]
  refine ⟨fun i => ((center_spec period S).1.of_dvd
    (full ▸ dvd_prod_of_mem _ (mem_univ i))).trans (localTarget i),?_⟩
  obtain ⟨z,hz⟩ := square_shift prod cop localTarget compatible
  obtain ⟨v,_,_,hv,_,same,cap⟩ := recenter period short hz
  exact ⟨z,v,hz,hv,same,cap⟩

/-- A single centered toggle crosses at most one end of the centered period. -/
theorem toggle_correction {M A Δ C : ℤ} (pos : 0<M)
    (old : 2*|A|≤M) (jump : 2*|Δ|≤M) (newRep : 2*|C|≤M)
    (congruent : A+Δ ≡ C [ZMOD M]) :
    ∃ h : ℤ, (h= -1 ∨ h=0 ∨ h=1) ∧ C=A+Δ+M*h := by
  obtain ⟨h,eq⟩ := Int.modEq_iff_add_fac.mp congruent
  refine ⟨h,?_,eq⟩
  have bound (x : ℤ) (hx : 2*|x|≤M) : -M≤2*x ∧ 2*x≤M := by
    have := abs_le.mp (show |2*x|≤M by simpa only [abs_mul,abs_of_pos (by decide : (0:ℤ)<2)] using hx)
    omega
  obtain ⟨al,au⟩ := bound _ old
  obtain ⟨dl,du⟩ := bound _ jump
  obtain ⟨cl,cu⟩ := bound _ newRep
  by_contra! no
  rcases (show h≤-2 ∨ 2≤h by omega) with small|large
  · nlinarith only [mul_le_mul_of_nonneg_left small pos.le,eq,du,au,cl,pos]
  · nlinarith only [mul_le_mul_of_nonneg_left large pos.le,eq,dl,al,cu,pos]

/-- Adding one subset member requires its fixed jump and at most one period
correction after global centering. Removing it uses the inverse operation. -/
theorem centered_insert {ι : Type*} [DecidableEq ι] {M : ℤ} (pos : 0<M)
    (base : ℤ) (jump : ι → ℤ) (T : Finset ι) {i : ι} (fresh : i∉T)
    (small : 2*|jump i|≤M) :
    ∃ h : ℤ, (h= -1 ∨ h=0 ∨ h=1) ∧ centered M (assembled base jump (insert i T))=
      centered M (assembled base jump T)+jump i+M*h := by
  apply toggle_correction pos (center_spec pos _).2 small (center_spec pos _).2
  have insertEq : assembled base jump (insert i T)=assembled base jump T+jump i := by
    simp [assembled,sum_insert fresh,add_comm,add_assoc,add_left_comm]
  rw [insertEq]
  exact ((center_spec pos _).1.add_right _).trans (center_spec pos _).1.symm

/-- One group multiplication applies the fixed toggle. An additional
multiplication by a precomputed period power or its inverse handles wrapping. -/
theorem toggle_power {G : Type*} [Group G] (g : G) {M A Δ C h : ℤ}
    (eq : C=A+Δ+M*h) (core : ℤ) :
    g^(core+C)=g^(core+A)*g^Δ*(g^M)^h := by
  rw [←zpow_mul,←zpow_add,←zpow_add]
  congr 1
  linear_combination eq

theorem control : centered 675 330=330 ∧ centered 675 100=100 ∧ centered 675 430= -245 ∧
    (330:ℤ) ≡ 6 [ZMOD 27] ∧ (-245:ℤ) ≡ 25 [ZMOD 27] ∧
    (330:ℤ) ≡ 5 [ZMOD 25] ∧ (-245:ℤ) ≡ 5 [ZMOD 25] ∧
    (330:ℤ)-(-120)=15^2*2 := by
  unfold centered
  decide +kernel

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The two lanes in the 4,331 control agree at the selected modulus 5³
and differ at 3². Recentering lowers both baby indices by exactly five. -/
theorem vertex_control :
    centered 1125 958= -167 ∧ centered 1125 833= -292 ∧
    (-167:ℤ) ≡ 83 [ZMOD 125] ∧ (-292:ℤ) ≡ 83 [ZMOD 125] ∧
    (-167:ℤ) ≡ 4 [ZMOD 9] ∧ (-292:ℤ) ≡ 5 [ZMOD 9] ∧
    (-167:ℤ)-58=15^2*(-1) ∧ (-292:ℤ)-158=15^2*(-2) ∧
    CollisionVertexLift.vertex (1:ZMod 5) 4 (212+1*(-1)) 1=2 ∧
    CollisionVertexLift.vertex (1:ZMod 5) 12 (220+11*(-2)) 11=2 := by
  unfold centered CollisionVertexLift.vertex
  repeat' apply And.intro
  all_goals first | apply (div_eq_iff (by decide +kernel)).mpr; decide +kernel | decide +kernel

end PrimeFactors.TranslatedCollisionWindow
