import PrimeFactors.AffineWindowOccupancy

/-!
# Directions between lifts of a fixed product suffix

For a dyadic radix `h`, write the two potential factors as `u+h*i` and
`v+h*j`. Fix their product modulo `h²` and their two low digits. The
possible points `(i,j)` lie on an affine line modulo `h`. A rectangle of
horizontal and vertical spans `A,B` can contain a collision for at most
`8*A*B` odd low digits `u`, even if its origin varies with the low digit.
-/

namespace PrimeFactors.QuotientStripLiftDirections
open Finset

abbrev Point := ℤ×ℤ
/-- The digit point gives the required product modulo the square of the radix. -/
def Row (h w u v : ℤ) (P : Point) : Prop :=
  (u+h*P.1)*(v+h*P.2) ≡ w [ZMOD h^2]

/-- An inverse of the first low digit gives the affine graph for all lifts. -/
theorem graph {h w u v inv c : ℤ} (hn : h≠0) (carry : w=u*v+h*c)
    (unit : u*inv ≡ 1 [ZMOD h]) (P : Point) :
    Row h w u v P ↔ P.2 ≡ (-inv*v)*P.1+inv*c [ZMOD h] :=
  AffineWindowOccupancy.factor_graph hn carry unit (Int.ModEq.refl _) (Int.ModEq.refl _) P.1 P.2

theorem base {h w u v : ℤ} {P : Point} (p : Row h w u v P) : h∣w-u*v := by
  obtain ⟨n,hn⟩ := Int.modEq_iff_dvd.mp p
  exact ⟨h*n+u*P.2+v*P.1+h*P.1*P.2,by linear_combination hn⟩

/-- Every displacement between lifts satisfies the homogeneous congruence. -/
theorem difference {h w u v : ℤ} {P Q : Point} (hn : h≠0)
    (p : Row h w u v P) (q : Row h w u v Q) :
    h∣u*(Q.2-P.2)+v*(Q.1-P.1) := by
  obtain ⟨s,hs⟩ := Int.modEq_iff_dvd.mp p
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp q
  refine ⟨s-t-Q.1*Q.2+P.1*P.2,?_⟩
  apply mul_left_cancel₀ hn
  linear_combination hs-ht

/-- Eliminating the second low digit yields a quadratic constraint on the first. -/
theorem clear {h w u v d e : ℤ} (base : h∣w-u*v) (line : h∣u*e+v*d) :
    u^2*e ≡ -(w*d) [ZMOD h] := by
  obtain ⟨s,hs⟩ := base
  obtain ⟨t,ht⟩ := line
  exact Int.modEq_iff_dvd.mpr ⟨-u*t-d*s,by linear_combination -u*ht-d*hs⟩

/-- Two displacements in the same unit class have determinant divisible by the radix. -/
theorem determinant {h u v d e f g : ℤ} (unit : IsCoprime h u)
    (left : h∣u*e+v*d) (right : h∣u*g+v*f) : h∣d*g-e*f := by
  apply unit.dvd_of_dvd_mul_left
  obtain ⟨s,hs⟩ := left
  obtain ⟨t,ht⟩ := right
  exact ⟨d*t-f*s,by linear_combination d*ht-f*hs⟩

theorem short_collinear {h u v d e f g A B : ℤ} (unit : IsCoprime h u)
    (left : h∣u*e+v*d) (right : h∣u*g+v*f)
    (da : |d|≤A) (fa : |f|≤A) (eb : |e|≤B) (gb : |g|≤B)
    (small : 2*A*B<h) : d*g-e*f=0 := by
  apply Int.eq_zero_of_abs_lt_dvd (determinant unit left right)
  calc |d*g-e*f| ≤ |d*g|+|e*f| := abs_sub ..
       _ ≤ A*B+B*A := by
         rw [abs_mul,abs_mul]
         exact add_le_add (mul_le_mul da gb (abs_nonneg _) ((abs_nonneg _).trans da))
           (mul_le_mul eb fa (abs_nonneg _) ((abs_nonneg _).trans eb))
       _ < h := by linarith only [small]

/-- For a pair of consecutive displacements sorted by horizontal
coordinate, their horizontal lengths *sum* to the horizontal diameter. -/
theorem box_collinear {h u v d e f g A B : ℤ} (unit : IsCoprime h u)
    (left : h∣u*e+v*d) (right : h∣u*g+v*f)
    (dp : 0≤d) (fp : 0≤f) (span : d+f≤A) (eb : |e|≤B) (gb : |g|≤B)
    (small : A*B<h) : d*g-e*f=0 := by
  apply Int.eq_zero_of_abs_lt_dvd (determinant unit left right)
  calc |d*g-e*f| ≤ |d*g|+|e*f| := abs_sub ..
       _ ≤ d*B+B*f := by
         rw [abs_mul,abs_mul,abs_of_nonneg dp,abs_of_nonneg fp]
         exact add_le_add (mul_le_mul_of_nonneg_left gb dp) (mul_le_mul_of_nonneg_right eb fp)
       _ = (d+f)*B := by ring
       _ ≤ A*B := mul_le_mul_of_nonneg_right span ((abs_nonneg _).trans eb)
       _ < h := small

/-- Three points with strictly increasing horizontal coordinates have determinant
strictly smaller than the product of the box spans if the endpoints differ vertically. -/
theorem strict_area {P Q R : Point} {A B y : ℤ} (pq : P.1<Q.1) (qr : Q.1<R.1)
    (span : R.1-P.1≤A) (py : y≤P.2) (ph : P.2≤y+B) (qy : y≤Q.2) (qh : Q.2≤y+B)
    (ry : y≤R.2) (rh : R.2≤y+B) (ends : P.2≠R.2) :
    |(Q.1-P.1)*(R.2-Q.2)-(Q.2-P.2)*(R.1-Q.1)|<A*B := by
  have l : |Q.2-P.2|≤B := by rw [abs_le]; omega
  have r : |R.2-Q.2|≤B := by rw [abs_le]; omega
  have strict : |Q.2-P.2|<B ∨ |R.2-Q.2|<B := by rw [abs_lt,abs_lt]; omega
  have dx : 0<Q.1-P.1 := by omega
  have fx : 0<R.1-Q.1 := by omega
  calc
    _ ≤ |(Q.1-P.1)*(R.2-Q.2)|+|(Q.2-P.2)*(R.1-Q.1)| := abs_sub ..
    _ = (Q.1-P.1)*|R.2-Q.2|+|Q.2-P.2| * (R.1-Q.1) := by
      rw [abs_mul,abs_mul,abs_of_pos dx,abs_of_pos fx]
    _ < (Q.1-P.1)*B+B*(R.1-Q.1) := by
      rcases strict with sl|sr
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left r dx.le) (mul_lt_mul_of_pos_right sl fx)
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left sr dx) (mul_le_mul_of_nonneg_right l fx.le)
    _ = (R.1-P.1)*B := by ring
    _ ≤ A*B := mul_le_mul_of_nonneg_right span ((abs_nonneg _).trans l)

/-- At area h+1 collinearity can fail on three distinct lifts of one odd
product residue. Here h=8 and the digit box has both spans 3. -/
theorem next_area_control :
    let P : Point := (0,0)
    let Q : Point := (1,3)
    let R : Point := (3,1)
    Row 8 5 1 5 P ∧ Row 8 5 1 5 Q ∧ Row 8 5 1 5 R ∧
      (Q.1-P.1)*(R.2-P.2)-(Q.2-P.2)*(R.1-P.1)= -8 ∧ 3*3=8+1 := by
  unfold Row Int.ModEq
  decide

abbrev U (k : ℕ) := (ZMod (2^k))ˣ
/-- The unit representative of `w/u²`. The graph in `(i,j)` coordinates has slope `-w/u²`. -/
noncomputable def slope {k : ℕ} (w u : U k) : ℕ := (w*u⁻¹^2 : U k).val.val

theorem slope_rel {k : ℕ} (w u : U k) {w' u' d e : ℤ}
    (wc : (w' : ZMod (2^k))=w.val) (uc : (u' : ZMod (2^k))=u.val)
    (cleared : u'^2*e ≡ -(w'*d) [ZMOD (2^k:ℕ)]) :
    d*(slope w u:ℤ) ≡ -e [ZMOD (2^k:ℕ)] := by
  have eq := (ZMod.intCast_eq_intCast_iff _ _ _).mpr cleared
  push_cast at eq
  rw [uc,wc] at eq
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  simp only [slope,Int.cast_mul,Int.cast_natCast,Int.cast_neg,ZMod.natCast_zmod_val,
    Units.val_mul,Units.val_pow_eq_pow_val]
  have inv : u.val^2*(u⁻¹:U k).val^2=1 := by rw [←mul_pow,u.mul_inv,one_pow]
  linear_combination ((u⁻¹:U k).val)^2*eq-(e:ZMod (2^k))*inv

private theorem rect {R A B : ℕ} (ap : A<R) (bp : B<R) (S : Finset ℕ)
    (cover : ∀ s∈S, s<R ∧ R.Coprime s ∧ ∃ d e : ℤ, (d≠0 ∨ e≠0) ∧
      d.natAbs≤A ∧ e.natAbs≤B ∧ d*s ≡ e [ZMOD R]) : S.card≤2*A*B := by
  have rp : 0<R := by omega
  have vanish {z : ℤ} (sz : z.natAbs<R) (dvd : (R:ℤ)∣z) : z=0 := by
    apply Int.eq_zero_of_abs_lt_dvd dvd
    rw [←Int.natCast_natAbs]
    exact_mod_cast sz
  have inside : S⊆(Icc 1 A).biUnion (WeightSlopeCover.fixed R B) := by
    intro s sm
    obtain ⟨sr,unit,d,e,nz,smallD,smallE,eqn⟩ := cover s sm
    have dn : d≠0 := by
      rintro rfl
      have dvd : (R:ℤ)∣e := Int.modEq_zero_iff_dvd.mp (by simpa using eqn.symm)
      exact nz.elim (fun h => h rfl) (fun h => h (vanish (smallE.trans_lt bp) dvd))
    have en : e≠0 := by
      rintro rfl
      have dvd : (R:ℤ)∣d := Int.dvd_of_dvd_mul_left_of_gcd_one (Int.modEq_zero_iff_dvd.mp eqn)
        (by exact_mod_cast unit.gcd_eq_one : Int.gcd (R:ℤ) s=1)
      exact dn (vanish (smallD.trans_lt ap) dvd)
    apply mem_biUnion.mpr
    refine ⟨d.natAbs,mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr dn),smallD⟩,?_⟩
    by_cases pos : 0≤d
    · apply WeightSlopeCover.mem_fixed rp sr en smallE
      simpa only [Int.natCast_natAbs,abs_of_nonneg pos] using eqn
    · apply WeightSlopeCover.mem_fixed rp sr (neg_ne_zero.mpr en) (by simpa using smallE : (-e).natAbs≤B)
      simpa only [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge pos),neg_mul] using eqn.neg
  calc S.card ≤ _ := card_le_card inside
       _ ≤ (Icc 1 A).card*(2*B) := card_biUnion_le_card_mul _ _ _ (fun a _ => WeightSlopeCover.fixed_bound rp)
       _ = 2*A*B := by
         rw [Nat.card_Icc]
         cases A with
         | zero => simp
         | succ a => simp; ring

/-- All unit low residues that admit any nonzero displacement in a signed
A-by-B rectangle, for one fixed product residue. -/
theorem box_fibers {k A B : ℕ} (w : U k) (T : Finset (U k)) (ap : A<2^k) (bp : B<2^k)
    (cover : ∀ u∈T, ∃ d e : ℤ, (d≠0 ∨ e≠0) ∧ d.natAbs≤A ∧ e.natAbs≤B ∧
      d*(slope w u:ℤ) ≡ e [ZMOD (2^k:ℕ)]) : T.card≤8*A*B := by
  classical
  let S := T.image (slope w)
  have cap : S.card≤2*A*B := by
    apply rect ap bp S
    intro s sm
    obtain ⟨u,um,rfl⟩ := mem_image.mp sm
    exact ⟨ZMod.val_lt _,(ZMod.val_coe_unit_coprime _).symm,cover u um⟩
  have bound := AffineWindowOccupancy.dyadic_fibers k w S T (fun u um => mem_image_of_mem _ um)
  exact bound.trans ((Nat.mul_le_mul_left 4 cap).trans_eq (by ring))

/-- A single displacement loses at most the gcd of the horizontal
coordinate with the dyadic modulus, times the four unit square roots. -/
theorem fixed_fibers {k : ℕ} (w : U k) (T : Finset (U k)) (d e : ℤ)
    (cover : ∀ u∈T, d*(slope w u:ℤ) ≡ e [ZMOD (2^k:ℕ)]) :
    T.card≤4*(2^k).gcd d.natAbs := by
  let b := if 0≤d then e else -e
  let S := WeightSlopeCover.fiber (2^k) d.natAbs b
  have into (u : U k) (um : u∈T) : slope w u∈S := by
    let s := slope w u
    refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),?_⟩
    change (d.natAbs:ℤ)*s ≡ b [ZMOD (2^k:ℕ)]
    rcases le_or_gt 0 d with pos|neg
    · simpa only [b,if_pos pos,Int.natCast_natAbs,abs_of_nonneg pos] using cover u um
    · simpa only [b,if_neg (not_le.mpr neg),Int.natCast_natAbs,abs_of_neg neg,neg_mul] using (cover u um).neg
  have bound := AffineWindowOccupancy.dyadic_fibers k w S T into
  exact bound.trans (Nat.mul_le_mul_left _ (WeightSlopeCover.fiber_bound (by positivity) b))

/-- These are actual distinct integer lifts, all meeting the same product
residue modulo h². The two bounding rectangles can be translated
independently in each low class. -/
theorem collision_classes {k A B : ℕ} (w : ℕ) (wo : Odd w) (S : Finset ℕ)
    (ap : A<2^k) (bp : B<2^k)
    (cover : ∀ u∈S, u<2^k ∧ Odd u ∧ ∃ (v : ℤ) (P Q : Point), P≠Q ∧
      Row (2^k:ℕ) w u v P ∧ Row (2^k:ℕ) w u v Q ∧
      (Q.1-P.1).natAbs≤A ∧ (Q.2-P.2).natAbs≤B) : S.card≤8*A*B := by
  classical
  let W : U k := ZMod.unitOfCoprime w (wo.coprime_two_right.pow_right k)
  let enc (x : ℕ) : U k := if h : Odd x then ZMod.unitOfCoprime x (h.coprime_two_right.pow_right k) else 1
  have val {x : ℕ} (odd : Odd x) : (enc x).val=(x:ZMod (2^k)) := by
    simp [enc,odd,ZMod.coe_unitOfCoprime]
  have inject : Set.InjOn enc (S:Set ℕ) := by
    intro x hx y hy same
    obtain ⟨xl,xo,_⟩ := cover x hx
    obtain ⟨yl,yo,_⟩ := cover y hy
    have h := congrArg Units.val same
    rw [val xo,val yo] at h
    exact ((ZMod.natCast_eq_natCast_iff ..).mp h).eq_of_lt_of_lt xl yl
  rw [←card_image_of_injOn inject]
  apply box_fibers W _ ap bp
  intro unit hm
  obtain ⟨u,um,rfl⟩ := mem_image.mp hm
  obtain ⟨_,uo,v,P,Q,ne,rp,rq,ds,es⟩ := cover u um
  have hn : ((2^k:ℕ):ℤ)≠0 := by positivity
  have eq := clear (base rp) (difference hn rp rq)
  refine ⟨Q.1-P.1,-(Q.2-P.2),?_,ds,by simpa only [Int.natAbs_neg] using es,?_⟩
  · by_cases first : Q.1-P.1=0
    · right
      intro second
      exact ne (Prod.ext (by omega) (by omega))
    · exact Or.inl first
  · have wc : ((w:ℤ) : ZMod (2^k))=W.val := by simp [W,ZMod.coe_unitOfCoprime]
    have uc : ((u:ℤ) : ZMod (2^k))=(enc u).val := by simpa only [Int.cast_natCast] using (val uo).symm
    exact slope_rel W (enc u) wc uc eq

end PrimeFactors.QuotientStripLiftDirections
