import PrimeFactors.QuotientStripNeighborCertificate

/-!
# Residue classes inside an integer trace rectangle

For a fixed residue class of the two factor coordinates, each weighted sum has
one residue modulo the same modulus. A matrix of determinant ±1 makes this
equivalence reversible, even when the modulus shares factors with the weights.
At a fixed first sum, the second sum varies over a finite arithmetic progression.
Its endpoints bound the possible squared gaps. A candidate attaining the exact
square yields factors when both inverse coordinates are positive.
-/

namespace PrimeFactors.QuotientStripResidueRectangle
open QuotientStripNeighborCertificate

/-- Both weighted sums preserve and determine the ordered pair of coordinate residues. -/
theorem trace_residues {a b u v z w x₀ y₀ m : ℤ} (unit : (a*v-b*u)^2=1) :
    (z ≡ a*x₀+b*y₀ [ZMOD m] ∧ w ≡ u*x₀+v*y₀ [ZMOD m]) ↔
      (coordX a b u v z w ≡ x₀ [ZMOD m] ∧ coordY a b u v z w ≡ y₀ [ZMOD m]) := by
  constructor
  · rintro ⟨hz,hw⟩
    obtain ⟨rx,ry⟩ := recovers unit x₀ y₀
    constructor
    · rw [←rx]
      exact ((hz.mul_left v).sub (hw.mul_left b)).mul_left _
    · rw [←ry]
      exact ((hw.mul_left a).sub (hz.mul_left u)).mul_left _
  · rintro ⟨hx,hy⟩
    obtain ⟨rz,rw'⟩ := inverse unit z w
    exact ⟨rz ▸ (hx.mul_left a).add (hy.mul_left b), rw' ▸ (hx.mul_left u).add (hy.mul_left v)⟩

theorem inverse_product_residue {a b u v z w x₀ y₀ m N : ℤ} (unit : (a*v-b*u)^2=1)
    (product : x₀*y₀ ≡ N [ZMOD m])
    (hz : z ≡ a*x₀+b*y₀ [ZMOD m]) (hw : w ≡ u*x₀+v*y₀ [ZMOD m]) :
    coordX a b u v z w*coordY a b u v z w ≡ N [ZMOD m] := by
  obtain ⟨hx,hy⟩ := (trace_residues unit).mp ⟨hz,hw⟩
  exact (hx.mul hy).trans product

/-- Once a first coordinate has a modular inverse, its partner is uniquely
specified by the product modulo the same modulus. -/
theorem partner_of_inverse {m N x y inv : ℤ} (product : x*y ≡ N [ZMOD m])
    (unit : x*inv ≡ 1 [ZMOD m]) : y ≡ N*inv [ZMOD m] := by
  calc y ≡ (x*inv)*y [ZMOD m] := by simpa only [one_mul] using unit.symm.mul_right y
       _ = (x*y)*inv := by ring
       _ ≡ N*inv [ZMOD m] := product.mul_right inv

/-- If the input is coprime to the modulus, every actual factor pair is covered
by a first-coordinate unit and the partner obtained from its normalized inverse. -/
theorem unit_cover {m N x y : ℤ} (mp : 0<m) (cop : IsCoprime N m) (product : x*y=N) :
    ∃ inv : ℤ, 0 ≤ inv ∧ inv<m ∧ (x%m)*inv ≡ 1 [ZMOD m] ∧ y%m=(N*inv)%m := by
  obtain ⟨s,t,eqn⟩ := cop
  let inv := (s*y)%m
  have residue (z : ℤ) : z%m ≡ z [ZMOD m] := Int.emod_emod ..
  have unit : x*(s*y) ≡ 1 [ZMOD m] := by
    rw [←product] at eqn
    exact Int.modEq_iff_dvd.mpr ⟨t,by linear_combination -eqn⟩
  have invUnit : x*inv ≡ 1 [ZMOD m] := ((residue (s*y)).mul_left x).trans unit
  have xy : x*y ≡ N [ZMOD m] := by rw [product]
  exact ⟨inv,Int.emod_nonneg _ mp.ne',Int.emod_lt_of_pos _ mp,
    ((residue x).mul_right inv).trans invUnit,(partner_of_inverse xy invUnit).eq⟩

/-- First integer of residue r on or above the lower endpoint. -/
def first (m r lo : ℤ) := lo+(r-lo)%m

/-- Last integer of residue r on or below the upper endpoint. -/
def last (m r hi : ℤ) := hi-(hi-r)%m

/-- Members of a closed integer interval in one residue class. -/
noncomputable def lane (m r lo hi : ℤ) : Finset ℤ :=
  (Finset.Icc lo hi).filter fun w => w ≡ r [ZMOD m]

theorem mem_lane {m r lo hi w : ℤ} :
    w∈lane m r lo hi ↔ lo≤w ∧ w≤hi ∧ w ≡ r [ZMOD m] := by
  simp only [lane,Finset.mem_filter,Finset.mem_Icc,and_assoc]

private theorem mod_le {x m : ℤ} (mp : 0<m) (xp : 0≤x) : x%m≤x := by
  calc x%m ≤ x%m+m*(x/m) := le_add_of_nonneg_right (mul_nonneg mp.le (Int.ediv_nonneg xp mp.le))
       _ = x := Int.emod_add_ediv ..

theorem endpoint_residues (m r lo hi : ℤ) :
    first m r lo ≡ r [ZMOD m] ∧ last m r hi ≡ r [ZMOD m] := by
  have residue (t : ℤ) : t%m ≡ t [ZMOD m] := Int.emod_emod ..
  constructor
  · simpa only [first,add_sub_cancel] using (Int.ModEq.refl lo).add (residue (r-lo))
  · simpa only [last,sub_sub_cancel] using (Int.ModEq.refl hi).sub (residue (hi-r))

/-- Moving both endpoints to their residue class preserves exactly the same integers. -/
theorem aligned_mem {m r lo hi w : ℤ} (mp : 0<m) :
    w∈lane m r lo hi ↔ first m r lo≤w ∧ w≤last m r hi ∧ w ≡ r [ZMOD m] := by
  rw [mem_lane]
  constructor
  · rintro ⟨wl,wh,hw⟩
    have left := mod_le mp (sub_nonneg.mpr wl)
    have right := mod_le mp (sub_nonneg.mpr wh)
    rw [(hw.sub (Int.ModEq.refl lo)).eq] at left
    rw [((Int.ModEq.refl hi).sub hw).eq] at right
    unfold first last
    exact ⟨by omega,by omega,hw⟩
  · rintro ⟨wl,wh,hw⟩
    have left := Int.emod_nonneg (r-lo) mp.ne'
    have right := Int.emod_nonneg (hi-r) mp.ne'
    unfold first last at *
    exact ⟨by omega,by omega,hw⟩

theorem lane_nonempty {m r lo hi : ℤ} (mp : 0<m) :
    (lane m r lo hi).Nonempty ↔ first m r lo≤last m r hi := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨wl,wh,_⟩ := (aligned_mem mp).mp hw
    exact wl.trans wh
  · intro fits
    exact ⟨first m r lo,(aligned_mem mp).mpr ⟨le_rfl,fits,(endpoint_residues m r lo hi).1⟩⟩

/-- The entire lane is indexed by consecutive integers starting at zero. -/
theorem lane_index {m r lo hi w : ℤ} (mp : 0<m) :
    w∈lane m r lo hi ↔ ∃ i : ℤ, 0 ≤ i ∧ i≤(last m r hi-first m r lo)/m ∧ w=first m r lo+m*i := by
  rw [aligned_mem mp]
  have er := (endpoint_residues m r lo hi).1
  constructor
  · rintro ⟨wl,wh,wr⟩
    obtain ⟨i,hi'⟩ := (er.trans wr.symm).dvd
    have ip : 0 ≤ i := nonneg_of_mul_nonneg_right (hi' ▸ sub_nonneg.mpr wl) mp
    refine ⟨i,ip,(Int.le_ediv_iff_mul_le mp).mpr ?_,by omega⟩
    rw [mul_comm,←hi']
    omega
  · rintro ⟨i,ip,small,rfl⟩
    have pos := mul_nonneg mp.le ip
    have bound := (Int.le_ediv_iff_mul_le mp).mp small
    rw [mul_comm] at bound
    refine ⟨by omega,by omega,?_⟩
    apply Int.ModEq.trans _ er
    exact Int.modEq_iff_dvd.mpr ⟨-i,by ring⟩

/-- Exact number of candidate second traces, including empty and reversed intervals. -/
theorem lane_card {m r lo hi : ℤ} (mp : 0<m) :
    (lane m r lo hi).card=((last m r hi-first m r lo)/m+1).toNat := by
  let f (i : ℤ) := first m r lo+m*i
  let indices := Finset.Icc 0 ((last m r hi-first m r lo)/m)
  have eqn : lane m r lo hi=indices.image f := by
    ext w
    rw [lane_index mp]
    simp only [indices,Finset.mem_image,Finset.mem_Icc,f]
    constructor
    · rintro ⟨i,ip,small,eq⟩
      exact ⟨i,⟨ip,small⟩,eq.symm⟩
    · rintro ⟨i,⟨ip,small⟩,eq⟩
      exact ⟨i,ip,small,eq.symm⟩
  have inj : Function.Injective f := fun i j same =>
    mul_left_cancel₀ mp.ne' (add_left_cancel (show first m r lo+m*i=first m r lo+m*j from same))
  rw [eqn,Finset.card_image_of_injective _ inj]
  simp only [indices,Int.card_Icc,sub_zero]

/-- If the aligned interval spans less than one full modulus, its first
element is its only possible member. Empty intervals are allowed. -/
theorem short_lane {m r lo hi w : ℤ} (mp : 0<m)
    (short : last m r hi-first m r lo<m) (wm : w∈lane m r lo hi) : w=first m r lo := by
  obtain ⟨wl,wh,wr⟩ := (aligned_mem mp).mp wm
  have er := (endpoint_residues m r lo hi).1.trans wr.symm
  have small : |w-first m r lo|<m := by rw [abs_of_nonneg (sub_nonneg.mpr wl)]; omega
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd er.dvd small)

/-- Every factor pair in the requested coordinate residues and trace intervals
lies in the two aligned lanes. Its residues meet the product congruence. -/
theorem factor_lanes {m N a b u v x y x₀ y₀ zl zh wl wh : ℤ}
    (prod : x*y=N) (hx : x ≡ x₀ [ZMOD m]) (hy : y ≡ y₀ [ZMOD m])
    (zlo : zl≤a*x+b*y) (zhi : a*x+b*y≤zh) (wlo : wl≤u*x+v*y) (whi : u*x+v*y≤wh) :
    x₀*y₀ ≡ N [ZMOD m] ∧ a*x+b*y∈lane m (a*x₀+b*y₀) zl zh ∧
      u*x+v*y∈lane m (u*x₀+v*y₀) wl wh := by
  exact ⟨prod ▸ (hx.mul hy).symm,
    mem_lane.mpr ⟨zlo,zhi,(hx.mul_left a).add (hy.mul_left b)⟩,
    mem_lane.mpr ⟨wlo,whi,(hx.mul_left u).add (hy.mul_left v)⟩⟩

/-- At fixed first trace the signed gap changes with slope 2ab. -/
theorem gap_step (a b u v z w t : ℤ) :
    projectedGap a b u v z (w+t)=projectedGap a b u v z w+2*(a*b)*t := by
  unfold projectedGap
  ring

theorem gap_mono {a b : ℤ} (kp : 0≤a*b) (u v z : ℤ) :
    Monotone (projectedGap a b u v z) := fun _ _ le =>
  sub_le_sub_right (mul_le_mul_of_nonneg_left le (by omega : 0≤2*(a*b))) _

/-- In one aligned second-trace lane, every exact product obeys these bounds
on the discriminant at the chosen first trace. -/
theorem square_range {m r lo hi N a b u v z w : ℤ} (mp : 0<m)
    (unit : (a*v-b*u)^2=1) (kp : 0≤a*b) (wm : w∈lane m r lo hi)
    (product : coordX a b u v z w*coordY a b u v z w=N) :
    let l := projectedGap a b u v z (first m r lo)
    let h := projectedGap a b u v z (last m r hi)
    (lowerAbs l h)^2≤z^2-4*(a*b)*N ∧ z^2-4*(a*b)*N≤(upperAbs l h)^2 := by
  obtain ⟨wl,wh,_⟩ := (aligned_mem mp).mp wm
  have mono := gap_mono kp u v z
  obtain ⟨low,high⟩ := abs_bounds (mono wl) (mono wh)
  have e := gap_identity unit z w
  rw [product] at e
  have square : z^2-4*(a*b)*N=(projectedGap a b u v z w)^2 := by linarith only [e]
  rw [square]
  exact ⟨(pow_le_pow_left₀ (le_max_left ..) low 2).trans_eq (sq_abs _),
    (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) high 2)⟩

/-- A discriminant outside the endpoint bounds rules out every member of
the entire lane, even when the discriminant itself is a perfect square. -/
theorem reject_lane {m r lo hi N a b u v z : ℤ} (mp : 0<m)
    (unit : (a*v-b*u)^2=1) (kp : 0≤a*b)
    (outside :
      let l := projectedGap a b u v z (first m r lo)
      let h := projectedGap a b u v z (last m r hi)
      z^2-4*(a*b)*N<(lowerAbs l h)^2 ∨ (upperAbs l h)^2<z^2-4*(a*b)*N) :
    ∀ w∈lane m r lo hi, coordX a b u v z w*coordY a b u v z w≠N := by
  intro w wm product
  obtain ⟨low,high⟩ := square_range mp unit kp wm product
  exact outside.elim (not_lt_of_ge low) (not_lt_of_ge high)

/-- Equality at an actual integer lane member is sufficient for the product.
Positive inverse coordinates give exactly the positive factors in these traces
and residues. The two coordinate residues must match even for composite m. -/
theorem certificate_iff {N a b u v z w x₀ y₀ m : ℤ} (unit : (a*v-b*u)^2=1)
    (nonzero : a*b≠0) (zr : z ≡ a*x₀+b*y₀ [ZMOD m]) (wr : w ≡ u*x₀+v*y₀ [ZMOD m]) :
    (0<coordX a b u v z w ∧ 0<coordY a b u v z w ∧
      z^2-4*(a*b)*N=(projectedGap a b u v z w)^2) ↔
    ∃ x y : ℤ, 0<x ∧ 0<y ∧ x*y=N ∧ x ≡ x₀ [ZMOD m] ∧ y ≡ y₀ [ZMOD m] ∧
      a*x+b*y=z ∧ u*x+v*y=w := by
  have eqn := gap_identity unit z w
  constructor
  · rintro ⟨xp,yp,square⟩
    have product : coordX a b u v z w*coordY a b u v z w=N := by
      apply mul_left_cancel₀ (mul_ne_zero (by decide : (4:ℤ)≠0) nonzero)
      linarith only [eqn,square]
    obtain ⟨hx,hy⟩ := (trace_residues unit).mp ⟨zr,wr⟩
    exact ⟨_,_,xp,yp,product,hx,hy,inverse unit z w⟩
  · rintro ⟨x,y,xp,yp,prod,_,_,rfl,rfl⟩
    obtain ⟨cx,cy⟩ := recovers unit x y
    rw [cx,cy,prod] at eqn
    exact ⟨by rwa [cx],by rwa [cy],by linarith only [eqn]⟩

/-- On a nonempty lane narrower than one modulus, a single candidate is an
exact decision for existence of the requested positive pair at the fixed first trace. -/
theorem short_certificate_iff {N a b u v z x₀ y₀ m lo hi : ℤ} (mp : 0<m)
    (unit : (a*v-b*u)^2=1) (nonzero : a*b≠0) (zr : z ≡ a*x₀+b*y₀ [ZMOD m])
    (fits : first m (u*x₀+v*y₀) lo≤last m (u*x₀+v*y₀) hi)
    (short : last m (u*x₀+v*y₀) hi-first m (u*x₀+v*y₀) lo<m) :
    let w := first m (u*x₀+v*y₀) lo
    (0<coordX a b u v z w ∧ 0<coordY a b u v z w ∧
      z^2-4*(a*b)*N=(projectedGap a b u v z w)^2) ↔
    ∃ x y : ℤ, 0<x ∧ 0<y ∧ x*y=N ∧ x ≡ x₀ [ZMOD m] ∧ y ≡ y₀ [ZMOD m] ∧
      a*x+b*y=z ∧ lo≤u*x+v*y ∧ u*x+v*y≤hi := by
  let r := u*x₀+v*y₀
  let w := first m r lo
  have wr : w ≡ r [ZMOD m] := (endpoint_residues m r lo hi).1
  have wm : w∈lane m r lo hi := (aligned_mem mp).mpr ⟨le_rfl,fits,wr⟩
  have cert := certificate_iff (N:=N) unit nonzero zr wr
  constructor
  · intro pass
    obtain ⟨x,y,xp,yp,prod,xr,yr,hz,hw⟩ := cert.mp pass
    obtain ⟨low,high,_⟩ := mem_lane.mp wm
    exact ⟨x,y,xp,yp,prod,xr,yr,hz,by rwa [hw],by rwa [hw]⟩
  · rintro ⟨x,y,xp,yp,prod,xr,yr,hz,wl,wh⟩
    have member : u*x+v*y∈lane m r lo hi := mem_lane.mpr
      ⟨wl,wh,(xr.mul_left u).add (yr.mul_left v)⟩
    exact cert.mpr ⟨x,y,xp,yp,prod,xr,yr,hz,short_lane mp short member⟩

/-- Composite modulus six shares factors with 4ab. For 91=7·13 the selected
residue class has exactly one member on each axis, giving gap −4. Moving the
second-trace interval to the next lane member rules out the same square 16. -/
theorem control :
    first 6 8 70=74 ∧ last 6 8 78=74 ∧ first 6 3 24=27 ∧ last 6 3 30=27 ∧
      coordX 5 3 2 1 74 27=7 ∧ coordY 5 3 2 1 74 27=13 ∧
      projectedGap 5 3 2 1 74 27= -4 ∧ (74:ℤ)^2-4*(5*3)*91=16 ∧
      first 6 3 28=33 ∧ last 6 3 34=33 ∧ 16<(projectedGap 5 3 2 1 74 33)^2 := by
  decide

theorem excluded_control :
    ∀ w∈lane 6 3 28 34, coordX 5 3 2 1 74 w*coordY 5 3 2 1 74 w≠91 := by
  apply reject_lane (by decide) (by decide) (by decide)
  exact Or.inl (by decide)

end PrimeFactors.QuotientStripResidueRectangle
