import PrimeFactors.QuotientStripResidueRectangle
import PrimeFactors.QuotientStripTraceWidth
import Mathlib.Data.ZMod.Units

/-!
# Product residues attained by a complete mesh of trace indices

In one coordinate residue class modulo `m`, the two weighted sums lie on
progressions of step `m`. If the first coordinate is a unit modulo `m`,
any block of `L` consecutive indices on each axis already attains every
compatible product residue modulo `m*L`. The moduli may share factors.
The witnesses certify integer congruences; their products and signs can vary.
-/

namespace PrimeFactors.QuotientStripMeshResidues
open QuotientStripNeighborCertificate QuotientStripResidueRectangle

/-- A base unit lifts to a unit at the higher modulus. Its inverse gives the
second coordinate of any prescribed compatible target, including nonunits. -/
theorem lift_coordinates {m L : ℕ} (mp : 0<m) (lp : 0<L) {x₀ y₀ T : ℤ}
    (xu : IsUnit (x₀ : ZMod m)) (compatible : x₀*y₀ ≡ T [ZMOD (m:ℤ)]) :
    ∃ x y : ℤ, x ≡ x₀ [ZMOD (m:ℤ)] ∧ y ≡ y₀ [ZMOD (m:ℤ)] ∧
      x*y ≡ T [ZMOD ((m*L:ℕ):ℤ)] := by
  let n := m*L
  letI : NeZero n := ⟨(Nat.mul_pos mp lp).ne'⟩
  have divides : m∣n := dvd_mul_right ..
  obtain ⟨X,Xred⟩ := ZMod.unitsMap_surjective divides xu.unit
  let Y := (X⁻¹).val*(T:ZMod n)
  let x : ℤ := X.val.val
  let y : ℤ := Y.val
  have bigX : (x:ZMod n)=X.val := by simp [x]
  have bigY : (y:ZMod n)=Y := by simp [y]
  have smallX : (x:ZMod m)=(x₀:ZMod m) := calc
    _ = ZMod.castHom divides (ZMod m) (x:ZMod n) := (map_intCast ..).symm
    _ = (ZMod.unitsMap divides X).val := by rw [bigX]; rfl
    _ = _ := (congrArg Units.val Xred).trans xu.unit_spec
  have prod : x*y ≡ T [ZMOD (n:ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff ..).mp
    rw [Int.cast_mul,bigX,bigY]
    simp [Y,←mul_assoc]
  have agree : x*y ≡ x₀*y₀ [ZMOD (m:ℤ)] :=
    (prod.of_dvd (by exact_mod_cast divides : (m:ℤ)∣n)).trans compatible.symm
  have reduced := (ZMod.intCast_eq_intCast_iff ..).mpr agree
  rw [Int.cast_mul,Int.cast_mul,smallX] at reduced
  exact ⟨x,y,(ZMod.intCast_eq_intCast_iff ..).mp smallX,
    (ZMod.intCast_eq_intCast_iff ..).mp (xu.mul_left_cancel reduced),prod⟩

/-- A complete period of mesh indices contains a representative of every
lift of the base residue modulo mL. The starting value may be negative. -/
theorem representative {m L base t : ℤ} (lp : 0<L) (agree : t ≡ base [ZMOD m]) :
    ∃ i : ℤ, 0 ≤ i ∧ i<L ∧ base+m*i ≡ t [ZMOD m*L] := by
  obtain ⟨k,eq⟩ := agree.symm.dvd
  refine ⟨k%L,Int.emod_nonneg _ lp.ne',Int.emod_lt_of_pos _ lp,?_⟩
  apply Int.modEq_iff_dvd.mpr
  refine ⟨k/L,?_⟩
  linear_combination eq-m*(Int.emod_add_ediv k L)

/-- Any independent translates of full mesh periods on the two trace axes
attain a prescribed compatible scalar product residue. -/
theorem full_mesh {m L : ℕ} (mp : 0<m) (lp : 0<L) {x₀ y₀ T a b u v z₀ w₀ : ℤ}
    (xu : IsUnit (x₀ : ZMod m)) (unit : (a*v-b*u)^2=1)
    (zr : z₀ ≡ a*x₀+b*y₀ [ZMOD (m:ℤ)]) (wr : w₀ ≡ u*x₀+v*y₀ [ZMOD (m:ℤ)])
    (compatible : x₀*y₀ ≡ T [ZMOD (m:ℤ)]) :
    ∃ i j : ℤ, 0 ≤ i ∧ i<L ∧ 0≤j ∧ j<L ∧
      let z := z₀+m*i
      let w := w₀+m*j
      coordX a b u v z w*coordY a b u v z w ≡ T [ZMOD ((m*L:ℕ):ℤ)] := by
  obtain ⟨x,y,hx,hy,prod⟩ := lift_coordinates mp lp xu compatible
  have lp' : 0<(L:ℤ) := by exact_mod_cast lp
  obtain ⟨i,il,ih,zi⟩ := representative lp' (((hx.mul_left a).add (hy.mul_left b)).trans zr.symm)
  obtain ⟨j,jl,jh,wj⟩ := representative lp' (((hx.mul_left u).add (hy.mul_left v)).trans wr.symm)
  rw [←Nat.cast_mul] at zi wj
  obtain ⟨xnew,ynew⟩ := (trace_residues unit).mp ⟨zi,wj⟩
  exact ⟨i,j,il,ih,jl,jh,(xnew.mul ynew).trans prod⟩

private theorem index_in_lane {m L : ℕ} (mp : 0<m) {r lo hi i : ℤ}
    (count : L≤(lane m r lo hi).card) (il : 0 ≤ i) (ih : i<L) :
    first m r lo+m*i∈lane m r lo hi := by
  have mp' : 0<(m:ℤ) := by exact_mod_cast mp
  rw [lane_card mp'] at count
  apply (lane_index mp').mpr
  exact ⟨i,il,by omega,rfl⟩

/-- For actual bounded trace lanes, product congruence modulo mL is attainable
exactly when the base coordinates meet the target congruence modulo m.
Each lane needs at least L members; the two starting points are arbitrary. -/
theorem lane_products_iff {m L : ℕ} (mp : 0<m) (lp : 0<L) {x₀ y₀ T a b u v zl zh wl wh : ℤ}
    (xu : IsUnit (x₀ : ZMod m)) (unit : (a*v-b*u)^2=1)
    (zcount : L≤(lane m (a*x₀+b*y₀) zl zh).card)
    (wcount : L≤(lane m (u*x₀+v*y₀) wl wh).card) :
    (∃ z∈lane m (a*x₀+b*y₀) zl zh, ∃ w∈lane m (u*x₀+v*y₀) wl wh,
      coordX a b u v z w*coordY a b u v z w ≡ T [ZMOD ((m*L:ℕ):ℤ)]) ↔ x₀*y₀ ≡ T [ZMOD (m:ℤ)] := by
  have divides : (m:ℤ)∣((m*L:ℕ):ℤ) := by exact_mod_cast (dvd_mul_right m L)
  constructor
  · rintro ⟨z,zm,w,wm,prod⟩
    obtain ⟨hx,hy⟩ := (trace_residues unit).mp ⟨(mem_lane.mp zm).2.2,(mem_lane.mp wm).2.2⟩
    exact (hx.mul hy).symm.trans (prod.of_dvd divides)
  · intro compatible
    have zr := (endpoint_residues (m:ℤ) (a*x₀+b*y₀) zl zh).1
    have wr := (endpoint_residues (m:ℤ) (u*x₀+v*y₀) wl wh).1
    obtain ⟨i,j,il,ih,jl,jh,prod⟩ := full_mesh mp lp xu unit zr wr compatible
    exact ⟨_,index_in_lane mp zcount il ih,_,index_in_lane mp wcount jl jh,prod⟩

/-- Every closed interval with `m*S` integer slots contains at least `S`
members of each residue class modulo `m`. -/
theorem lane_population {m r lo hi : ℤ} (mp : 0<m) (S : ℕ)
    (wide : m*S≤hi-lo+1) : S≤(lane m r lo hi).card := by
  calc S = (Finset.range S).card := (Finset.card_range _).symm
       _ ≤ _ := by
         apply Finset.card_le_card_of_injOn (fun i : ℕ => first m r lo+m*(i:ℤ))
         · intro i im
           have small : (i:ℤ)+1≤S := by exact_mod_cast (Finset.mem_range.mp im)
           have mul := mul_le_mul_of_nonneg_left small mp.le
           rw [mul_add,mul_one] at mul
           have low := Int.emod_nonneg (r-lo) mp.ne'
           have high := Int.emod_lt_of_pos (r-lo) mp
           have pos : 0≤m*(i:ℤ) := mul_nonneg mp.le (Int.natCast_nonneg _)
           apply mem_lane.mpr
           refine ⟨by unfold first; omega,by unfold first; omega,?_⟩
           apply Int.ModEq.trans _ (endpoint_residues m r lo hi).1
           exact Int.modEq_iff_dvd.mpr ⟨-(i:ℤ),by ring⟩
         · intro i _ j _ same
           have eq := mul_left_cancel₀ mp.ne' (add_left_cancel same)
           exact_mod_cast eq

/-- Pairs of traces passing the coordinate classes and the scalar product residue. -/
noncomputable def candidates (m L : ℕ) (a b u v x₀ y₀ zl zh wl wh T : ℤ) : Finset (ℤ×ℤ) :=
  ((lane m (a*x₀+b*y₀) zl zh) ×ˢ (lane m (u*x₀+v*y₀) wl wh)).filter fun pt =>
    coordX a b u v pt.1 pt.2*coordY a b u v pt.1 pt.2 ≡ T [ZMOD ((m*L:ℕ):ℤ)]

/-- Each complete period in either physical trace interval multiplies the
guaranteed number of distinct pairs attaining a compatible target. -/
theorem population {m L : ℕ} (mp : 0<m) (lp : 0<L) {x₀ y₀ N a b u v zl zh wl wh : ℤ}
    (xu : IsUnit (x₀ : ZMod m)) (unit : (a*v-b*u)^2=1)
    (compatible : x₀*y₀ ≡ N [ZMOD (m:ℤ)]) (S T : ℕ)
    (zwide : ((m*L:ℕ):ℤ)*S≤zh-zl+1) (wwide : ((m*L:ℕ):ℤ)*T≤wh-wl+1) :
    S*T≤(candidates m L a b u v x₀ y₀ zl zh wl wh N).card := by
  let n : ℤ := ((m*L:ℕ):ℤ)
  have np : 0<n := by dsimp only [n]; exact_mod_cast Nat.mul_pos mp lp
  have div : (m:ℤ)∣n := by dsimp only [n]; exact_mod_cast (dvd_mul_right m L)
  obtain ⟨x,y,xr,yr,prod⟩ := lift_coordinates mp lp xu compatible
  let Z := lane n (a*x+b*y) zl zh
  let W := lane n (u*x+v*y) wl wh
  have included : Z ×ˢ W ⊆ candidates m L a b u v x₀ y₀ zl zh wl wh N := by
    intro pt pm
    obtain ⟨zm,wm⟩ := Finset.mem_product.mp pm
    obtain ⟨zlo,zhi,zr⟩ := mem_lane.mp zm
    obtain ⟨wlo,whi,wr⟩ := mem_lane.mp wm
    have rr := (trace_residues unit).mp ⟨zr,wr⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,(rr.1.mul rr.2).trans prod⟩
    · exact mem_lane.mpr ⟨zlo,zhi,(zr.of_dvd div).trans ((xr.mul_left a).add (yr.mul_left b))⟩
    · exact mem_lane.mpr ⟨wlo,whi,(wr.of_dvd div).trans ((xr.mul_left u).add (yr.mul_left v))⟩
  calc S*T ≤ Z.card*W.card := Nat.mul_le_mul (lane_population np S zwide) (lane_population np T wwide)
       _ = _ := (Finset.card_product Z W).symm
       _ ≤ _ := Finset.card_le_card included

/-- Force an incorrect integer product by realizing N+mL modulo 2mL.
The same witnesses still pass the target scalar test modulo mL. -/
theorem false_population {m L : ℕ} (mp : 0<m) (lp : 0<L) {x₀ y₀ N a b u v zl zh wl wh : ℤ}
    (xu : IsUnit (x₀ : ZMod m)) (unit : (a*v-b*u)^2=1)
    (compatible : x₀*y₀ ≡ N [ZMOD (m:ℤ)]) (S T : ℕ)
    (zwide : ((m*(2*L):ℕ):ℤ)*S≤zh-zl+1) (wwide : ((m*(2*L):ℕ):ℤ)*T≤wh-wl+1) :
    S*T≤((candidates m L a b u v x₀ y₀ zl zh wl wh N).filter fun pt =>
      coordX a b u v pt.1 pt.2*coordY a b u v pt.1 pt.2≠N).card := by
  let n : ℤ := ((m*L:ℕ):ℤ)
  have np : 0<n := by dsimp only [n]; exact_mod_cast Nat.mul_pos mp lp
  have twice : ((m*(2*L):ℕ):ℤ)=2*n := by dsimp [n]; push_cast; ring
  have lift (h : ℤ) (dv : h∣n) : N+n ≡ N [ZMOD h] := Int.modEq_iff_dvd.mpr (by simpa using dvd_neg.mpr dv)
  have comp := compatible.trans (lift m (by dsimp only [n]; exact_mod_cast dvd_mul_right m L)).symm
  apply (population mp (Nat.mul_pos (by decide) lp) xu unit comp S T zwide wwide).trans
  apply Finset.card_le_card
  intro pt pm
  obtain ⟨member,prod⟩ := Finset.mem_filter.mp pm
  change coordX a b u v pt.1 pt.2*coordY a b u v pt.1 pt.2 ≡ N+n [ZMOD ((m*(2*L):ℕ):ℤ)] at prod
  rw [twice] at prod
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨member,(prod.of_dvd (dvd_mul_left n 2)).trans
    (lift n (dvd_refl _))⟩,?_⟩
  intro same
  rw [same] at prod
  have dvd : 2*n∣n := by simpa using prod.dvd
  exact np.ne' (Int.eq_zero_of_abs_lt_dvd dvd (by rw [abs_of_pos np]; omega))

private theorem nonzero_rows {a b u v : ℕ} (unit : ((a:ℤ)*v-b*u)^2=1) :
    0<a+b ∧ 0<u+v := by
  have zp : 0<a+b := by
    by_contra! h
    have az : a=0 := by omega
    have bz : b=0 := by omega
    simp [az,bz] at unit
  have wp : 0<u+v := by
    by_contra! h
    have uz : u=0 := by omega
    have vz : v=0 := by omega
    simp [uz,vz] at unit
  exact ⟨zp,wp⟩

set_option exponentiation.threshold 4096 in
/-- In each of the 32 public ratio bins, a single compatible coordinate class
already gives at least 2^1978 distinct pairs passing the scalar residue test.
At least 2^1976 of those pairs have integer product different from the input. -/
theorem bin_population {N c a b u v : ℕ} {x₀ y₀ : ℤ}
    (width : 2^2047≤N) (lc : 32≤c) (uc : c<64) (xu : IsUnit (x₀ : ZMod 64))
    (unit : ((a:ℤ)*v-b*u)^2=1) (compatible : x₀*y₀ ≡ N [ZMOD 64]) :
    let K := Real.sqrt N
    let lo := QuotientStripTraceWidth.lowerTrace K (c/32) ((c+1)/32)
    let hi := QuotientStripTraceWidth.upperTrace K (c/32) ((c+1)/32)
    let C := candidates 64 1021 a b u v x₀ y₀ (lo a b) (hi a b) (lo u v) (hi u v) N
    2^1978≤C.card ∧ 2^1976≤(C.filter fun pt =>
      coordX a b u v pt.1 pt.2*coordY a b u v pt.1 pt.2≠N).card := by
  obtain ⟨zp,wp⟩ := nonzero_rows unit
  have zw := QuotientStripTraceWidth.full_width width lc uc zp
  have ww := QuotientStripTraceWidth.full_width width lc uc wp
  have room {lo hi : ℤ} (bound : (2:ℤ)^1005≤hi-lo) :
      ((64*1021:ℕ):ℤ)*((2^989:ℕ):ℤ)≤hi-lo+1 ∧ ((64*(2*1021):ℕ):ℤ)*((2^988:ℕ):ℤ)≤hi-lo+1 := by
    have w : (2:ℤ)^1005≤hi-lo+1 := by omega
    exact ⟨(by decide +kernel : ((64*1021:ℕ):ℤ)*((2^989:ℕ):ℤ)≤2^1005).trans w,
      (by decide +kernel : ((64*(2*1021):ℕ):ℤ)*((2^988:ℕ):ℤ)≤2^1005).trans w⟩
  constructor
  · rw [show (2:ℕ)^1978=2^989*2^989 by decide +kernel]
    exact population (by decide) (by decide) xu unit compatible _ _ (room zw).1 (room ww).1
  · rw [show (2:ℕ)^1976=2^988*2^988 by decide +kernel]
    exact false_population (by decide) (by decide) xu unit compatible _ _ (room zw).2 (room ww).2

/-- The scalar screen admits at least four trace pairs, including at least
one with incorrect integer product, on every ratio interval in [1,2] of
width at least 2⁻⁴⁹⁹ at full input size. -/
theorem precision_499 {N a b u v : ℕ} {x₀ y₀ : ℤ} {low high : ℝ}
    (width : 2^2047≤N) (one : 1≤low) (two : high≤2) (size : 1/(2:ℝ)^499≤high-low)
    (xu : IsUnit (x₀ : ZMod 64)) (unit : ((a:ℤ)*v-b*u)^2=1)
    (compatible : x₀*y₀ ≡ N [ZMOD 64]) :
    let K := Real.sqrt N
    let lo := QuotientStripTraceWidth.lowerTrace K low high
    let hi := QuotientStripTraceWidth.upperTrace K low high
    let C := candidates 64 1021 a b u v x₀ y₀ (lo a b) (hi a b) (lo u v) (hi u v) N
    4≤C.card ∧ 1≤(C.filter fun pt =>
      coordX a b u v pt.1 pt.2*coordY a b u v pt.1 pt.2≠N).card := by
  have big : (2:ℝ)^1023≤Real.sqrt N := by
    apply Real.le_sqrt_of_sq_le
    exact (by norm_num : ((2:ℝ)^1023)^2≤2^2047).trans (by exact_mod_cast width)
  obtain ⟨zp,wp⟩ := nonzero_rows unit
  have zw := QuotientStripTraceWidth.precision_499 big one two size zp
  have ww := QuotientStripTraceWidth.precision_499 big one two size wp
  have room {lo hi : ℤ} (span : 171195≤hi-lo) :
      ((64*1021:ℕ):ℤ)*((2:ℕ):ℤ)≤hi-lo+1 ∧ ((64*(2*1021):ℕ):ℤ)*((1:ℕ):ℤ)≤hi-lo+1 := by
    norm_num
    omega
  exact ⟨population (by decide) (by decide) xu unit compatible 2 2 (room zw).1 (room ww).1,
    false_population (by decide) (by decide) xu unit compatible 1 1 (room zw).2 (room ww).2⟩

/-- Here m=6 and L=10 share a factor. The first residue 5 is a unit modulo
6 and a nonunit modulo 60. The lift (11,44) at the indicated traces has
product 484, which represents the compatible nonunit target 4 modulo 60. -/
theorem shared_factor_control :
    (5:ℤ)*2 ≡ 4 [ZMOD 6] ∧
      66=12+(6:ℤ)*9 ∧ 55=7+(6:ℤ)*8 ∧
      coordX 2 1 1 1 66 55=11 ∧ coordY 2 1 1 1 66 55=44 ∧
      (11:ℤ)*44=484 ∧ (484:ℤ) ≡ 4 [ZMOD 60] ∧ 5 ∣ (60:ℕ) := by
  decide

/-- If both base coordinates are even, an entire two-by-two mesh can miss
a target which agrees with their product modulo two. -/
theorem nonunit_control :
    (0:ℤ)*0 ≡ 2 [ZMOD 2] ∧
    ∀ i j : ℤ, ¬((2*i)*(2*j) ≡ 2 [ZMOD 4]) := by
  refine ⟨by decide,?_⟩
  intro i j h
  have zero : (2*i)*(2*j) ≡ 0 [ZMOD 4] := Int.modEq_zero_iff_dvd.mpr ⟨i*j,by ring⟩
  exact (by decide : ¬((0:ℤ) ≡ 2 [ZMOD 4])) (zero.symm.trans h)

/-- A short second lane can miss a compatible target even with a unit first
coordinate. With m=4 and L=2, the second coordinate 8 gives only residue 0. -/
theorem short_control :
    (1:ℤ)*0 ≡ 4 [ZMOD 4] ∧ IsUnit ((1:ℤ):ZMod 4) ∧
      ∀ i : ℤ, ¬((1+4*i)*8 ≡ 4 [ZMOD 8]) := by
  refine ⟨by decide,by simp,?_⟩
  intro i h
  have zero : (1+4*i)*8 ≡ 0 [ZMOD 8] := Int.modEq_zero_iff_dvd.mpr (dvd_mul_left ..)
  exact (by decide : ¬((0:ℤ) ≡ 4 [ZMOD 8])) (zero.symm.trans h)

end PrimeFactors.QuotientStripMeshResidues
