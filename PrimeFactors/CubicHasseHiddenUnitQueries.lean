import PrimeFactors.CubicHasseBooleanMask

/-! An actual one-parameter Hasse family realizes a sharp Boolean query bound:
for inert prime 11, varying a hidden unit selects a single cube orbit or none. -/
noncomputable section
namespace PrimeFactors.CubicHasseHiddenUnitQueries
open Finset Polynomial CubicHasseCoefficient CubicHasseSextic CubicHasseBooleanMask
open scoped Polynomial Classical
open private cube_fiber from PrimeFactors.CubicHasseBooleanMask
open private deg from PrimeFactors.CubicHasseSextic
open private cubes from PrimeFactors.CubicDiscriminantEllipticCM
variable {q : ℕ} [Fact q.Prime]

/-- The nonzero cubes in the split field. -/
noncomputable def classes (q : ℕ) [Fact q.Prime] : Finset (ZMod q) :=
  (univ.erase (0:ZMod q)).image (fun x => x^3)

theorem class_count (split : q%3=1) : 3*(classes q).card=q-1 := by
  let S:=univ.erase (0:ZMod q)
  have into : Set.MapsTo (fun x => x^3) (S : Set (ZMod q)) (classes q) := fun _ h => mem_image_of_mem _ h
  have c:=card_eq_sum_card_fiberwise into
  have each (y : ZMod q) (hy : y∈classes q) : (S.filter fun x => x^3=y).card=3 := by
    obtain ⟨w,hw,eq⟩:=mem_image.mp hy
    have nz : y≠0 := eq ▸ pow_ne_zero _ (mem_erase.mp hw).1
    have E : (S.filter fun x => x^3=y)=cubes y := by
      ext x;simp only [S,cubes,mem_filter,mem_erase,mem_univ,and_true,true_and]
      exact ⟨And.right,fun e => ⟨by rintro rfl; simp_all,e⟩⟩
    rw [E,cube_fiber nz ⟨w,eq⟩ split]
  rw [sum_congr rfl each,sum_const,nsmul_eq_mul] at c
  change (univ.erase (0:ZMod q)).card=(classes q).card*3 at c
  rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card] at c
  omega

/-- At p=11 the cross polynomial has exactly the two possible powers 2 and 5. -/
theorem eleven (b t : ZMod q) :
    (shift (model b) 5).eval t=t^2*(330*b+3003*t^3) := by
  have P : shift (model b) 5=C (330*b)*X^2+C 3003*X^5 := by
    ext i
    rw [coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow,coeff_X_pow]
    by_cases small : i≤5
    · interval_cases i <;> norm_num [shift,hasseDeriv_coeff,CubicHasseSextic.coefficient,
        coeff_add,coeff_C_mul,coeff_X_pow,Nat.choose]
      all_goals ring
    · rw [coeff_eq_zero_of_natDegree_lt ((degree (deg _) _).trans_lt (show 5 < i by omega))]
      simp [show ¬2=i by omega,show ¬5=i by omega,show i≠2 by omega,show i≠5 by omega]
  rw [P];simp;ring

private theorem constants (room : 19≤q) : (330:ZMod q)≠0 ∧ (3003:ZMod q)≠0 := by
  have nz (n : ℕ) (pos : 0<n) (small : n<q) : (n:ZMod q)≠0 := by
    rw [ne_eq,ZMod.natCast_zmod_eq_zero_iff_dvd]; exact Nat.not_dvd_of_pos_of_lt pos small
  have z (x : ℕ) (xp : 0<x) (xs : x≤13) := nz x xp (by omega)
  rw [show (330:ZMod q)=2*3*5*11 by norm_num,show (3003:ZMod q)=3*7*11*13 by norm_num]
  exact ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero (z 2 (by decide) (by decide)) (z 3 (by decide) (by decide)))
    (z 5 (by decide) (by decide))) (z 11 (by decide) (by decide)),
    mul_ne_zero (mul_ne_zero (mul_ne_zero (z 3 (by decide) (by decide)) (z 7 (by decide) (by decide)))
    (z 11 (by decide) (by decide))) (z 13 (by decide) (by decide))⟩

private theorem realizes (room : 19≤q) {y : ZMod q} (nz : y≠0) :
    ∃ b : ZMod q,b≠0 ∧ ∀t,t∈zeroSites 1 b ↔ t=0 ∨ t^3=y := by
  obtain ⟨A,B⟩:=constants room
  let b:=-(3003*y)/330
  refine ⟨b,div_ne_zero (neg_ne_zero.mpr (mul_ne_zero B nz)) A,?_⟩
  intro t
  have eq : 330*b+3003*t^3=3003*(t^3-y) := by dsimp [b]; field_simp;ring
  change t∈univ.filter (fun t => (shift (model b) 5).eval t=0) ↔ _
  simp [eleven,eq,B,sub_eq_zero]

/-- If fewer than `(q-1)/3` positions are tested, one singleton and one
four-element zero mask in the genuine hidden-unit family give the same answers. -/
theorem indistinguishable (split : q%3=1) (room : 19≤q) (queries : Finset (ZMod q))
    (few : 3*queries.card<q-1) : ∃ b c : ZMod q,b≠0 ∧ c≠0 ∧
      (∀t∈queries,t∈zeroSites 1 b ↔ t∈zeroSites 1 c) ∧
      (zeroSites 1 b).card=1 ∧ (zeroSites 1 c).card=4 := by
  have subset : classes q⊆univ.erase 0 := by
    rintro y hy;obtain ⟨w,hw,rfl⟩:=mem_image.mp hy
    exact mem_erase.mpr ⟨pow_ne_zero _ (mem_erase.mp hw).1,mem_univ _⟩
  have noncube : ∃ z : ZMod q,z≠0 ∧ z∉classes q := by
    by_contra! h
    have e : classes q=univ.erase (0:ZMod q) := subset.antisymm (fun z hz => h z (mem_erase.mp hz).1)
    have c := class_count split
    rw [e,card_erase_of_mem (mem_univ _),card_univ,ZMod.card] at c;omega
  obtain ⟨z,zn,znot⟩:=noncube
  obtain ⟨b,bnz,bz⟩:=realizes room zn
  have single : zeroSites 1 b={0} := by
    ext t;rw [bz,mem_singleton];constructor
    · rintro (eq|eq);exact eq
      by_contra tn
      exact znot (mem_image.mpr ⟨t,mem_erase.mpr ⟨tn,mem_univ _⟩,eq⟩)
    · exact Or.inl
  obtain ⟨u,un,agree,_,_⟩:=missing_orbit queries few
  obtain ⟨c,cn,cz⟩:=realizes room (pow_ne_zero 3 un)
  have extended : zeroSites 1 c=insert 0 (cubes (u^3)) := by ext t;simp [cz,cubes]
  have off : 0∉cubes (u^3) := by simpa only [cubes,mem_filter,mem_univ,true_and,zero_pow (by decide : 3≠0)] using (pow_ne_zero 3 un).symm
  refine ⟨b,c,bnz,cn,?_,by rw [single,card_singleton],?_⟩
  · intro t ht;rw [single,mem_singleton,cz]
    refine ⟨Or.inl,?_⟩
    rintro (eq|eq);exact eq
    have rhs : t^2*(t^3-u^3)=0 := by rw [eq,sub_self,mul_zero]
    simpa using (agree t ht).mp rhs
  · rw [extended,card_insert_of_not_mem off,cube_fiber (pow_ne_zero _ un) ⟨u,rfl⟩ split]

/-- One representative per nonzero cube orbit suffices to classify the full
zero set for any two unit twists of the same mixed polynomial. -/
theorem enough (split : q%3=1) (a : ℕ) : ∃Q : Finset (ZMod q),3*Q.card=q-1 ∧
    ∀ b c : ZMod q,(∀t∈Q,t∈zeroSites a b ↔ t∈zeroSites a c) → zeroSites a b=zeroSites a c := by
  let root (y : ↥(classes q)) := Classical.choose (mem_image.mp y.property)
  have hit (y : ↥(classes q)) : (root y)^3=y.val := (Classical.choose_spec (mem_image.mp y.property)).2
  have nz (y : ↥(classes q)) : root y≠0 := (mem_erase.mp (Classical.choose_spec (mem_image.mp y.property)).1).1
  let Q:=univ.image root
  have sz : Q.card=(classes q).card := by
    rw [show Q=univ.image root from rfl,card_image_of_injective _ (fun x y eq =>
      Subtype.ext ((hit x).symm.trans ((congrArg (fun t : ZMod q => t^3) eq).trans (hit y))))]
    simp
  refine ⟨Q,sz ▸ class_count split,?_⟩
  intro b c agree
  ext x
  by_cases z : x=0
  · simp [zeroSites,cross_eval,z]
  let y : ↥(classes q) := ⟨x^3,mem_image.mpr ⟨x,mem_erase.mpr ⟨z,mem_univ _⟩,rfl⟩⟩
  have test := agree (root y) (mem_image_of_mem root (mem_univ y))
  simp only [zeroSites,mem_filter,mem_univ,true_and,cross_eval,mul_eq_zero,
    or_iff_right (pow_ne_zero 2 z),or_iff_right (pow_ne_zero 2 (nz y)),hit] at test ⊢
  exact test

/-- After testing `D` distinct nonzero cube classes, the remaining hidden
nonzero parameters consist of twice as many singleton choices as all classes,
plus one four-root choice for each untested class. -/
theorem transcript_counts (split : q%3=1) (D : Finset (ZMod q)) (within : D⊆classes q) :
    ((univ.erase 0) \ classes q).card = 2*(classes q).card ∧
      (classes q \ D).card = (classes q).card-D.card := by
  have subset : classes q⊆univ.erase 0 := by
    rintro y hy;obtain ⟨w,hw,rfl⟩:=mem_image.mp hy
    exact mem_erase.mpr ⟨pow_ne_zero _ (mem_erase.mp hw).1,mem_univ _⟩
  rw [card_sdiff subset,card_sdiff within,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  have := class_count split
  omega

end PrimeFactors.CubicHasseHiddenUnitQueries
