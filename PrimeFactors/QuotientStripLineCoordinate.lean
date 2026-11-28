import PrimeFactors.GeometricWheelBlocks
import Mathlib.Data.Nat.ModEq

/-! # Recovering a factor coordinate from one weighted line

For N = xy and z = ux + vy, reducing modulo v gives ux ≡ z. Multiplying
the trace by x and reducing modulo u gives zx ≡ vN. For coprime positive
weights, put g = gcd(z,u). A genuine line forces g to divide N. Dividing
the second congruence by g gives an invertible coefficient modulo u/g.
The two congruences determine x modulo (u/g)v, including for composite N.

Only coordinates in the resulting progression need a product check. The
interval is half-open, with width counting all its integer positions.
-/
namespace PrimeFactors.QuotientStripLineCoordinate
open Finset GeometricWheelBlocks

/-- Any common divisor of the trace and u divides the partner coordinate. -/
theorem divides_ordinate {u v x y z : ℕ} (cop : u.Coprime v) (label : z=u*x+v*y) :
    z.gcd u ∣ y := by
  have l := Nat.gcd_dvd_left z u
  have r := Nat.gcd_dvd_right z u
  have d : z.gcd u ∣ v*y := by
    have sum : z.gcd u ∣ u*x+v*y := label ▸ l
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left r x)).mpr sum
  have c : (z.gcd u).Coprime v := cop.of_dvd_left r
  exact c.dvd_of_dvd_mul_left d

/-- Cancelling the full gcd gives a unit linear congruence for x. -/
theorem reduced_congruence {u v x y N z : ℕ} (up : 0<u) (cop : u.Coprime v)
    (prod : N=x*y) (label : z=u*x+v*y) :
    let g := z.gcd u
    g ∣ N ∧ (z/g)*x ≡ v*(N/g) [MOD u/g] ∧ (u/g).Coprime (z/g) := by
  dsimp only
  let g := z.gcd u
  have ydiv : g∣y := divides_ordinate cop label
  have ndiv : g∣N := prod ▸ dvd_mul_of_dvd_right ydiv x
  have dz : g∣z := Nat.gcd_dvd_left ..
  have du : g∣u := Nat.gcd_dvd_right ..
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ up
  have Z := Nat.div_mul_cancel dz
  have U := Nat.div_mul_cancel du
  have N' := Nat.div_mul_cancel ndiv
  have eq : z/g*x = (u/g)*x^2+v*(N/g) := by
    apply Nat.eq_of_mul_eq_mul_right gp
    calc
      _ = (z/g*g)*x := by ring
      _ = z*x := by rw [Z]
      _ = u*x^2+v*N := by rw [label,prod]; ring
      _ = _ := by nth_rw 1 [←U]; nth_rw 1 [←N']; ring
  refine ⟨ndiv,?_,(Nat.coprime_div_gcd_div_gcd (m:=z) (n:=u) gp).symm⟩
  change z/g*x ≡ v*(N/g) [MOD u/g]
  rw [eq]
  simp [Nat.ModEq,Nat.add_mod]

/-- Rejecting this label loses no solution even when N has repeated factors. -/
theorem reject {u v N z : ℕ} (cop : u.Coprime v) (outside : ¬z.gcd u ∣ N) :
    ¬∃ x y : ℕ, N=x*y ∧ z=u*x+v*y := by
  rintro ⟨x,y,prod,label⟩
  exact outside (prod ▸ dvd_mul_of_dvd_right (divides_ordinate cop label) x)

theorem unit_reject {u v N z : ℕ} (cop : u.Coprime v) (Nunit : u.Coprime N)
    (nonunit : ¬z.Coprime u) : ¬∃ x y : ℕ, N=x*y ∧ z=u*x+v*y := by
  apply reject cop
  intro div
  exact nonunit (Nat.dvd_one.mp (Nunit ▸ Nat.dvd_gcd (Nat.gcd_dvd_right ..) div))

/-- Solve a unit linear congruence by a modular inverse. For fixed a,m, the
inverse multiplying each new right-hand side can be reused. -/
noncomputable def solveLinear (a b m : ℕ) : ℕ := (((a:ZMod m)⁻¹)*(b:ZMod m)).val

theorem solves {m a b x : ℕ} (mp : 0<m) (unit : a.Coprime m)
    (eqn : a*x ≡ b [MOD m]) : x ≡ solveLinear a b m [MOD m] := by
  haveI : NeZero m := ⟨mp.ne'⟩
  rw [←ZMod.natCast_eq_natCast_iff] at eqn ⊢
  rw [solveLinear,ZMod.natCast_zmod_val,←eqn,Nat.cast_mul,←mul_assoc,mul_comm _ (a:ZMod m),
    ZMod.coe_mul_inv_eq_one _ unit,one_mul]

def period (u v z : ℕ) := u/(z.gcd u)*v

private theorem reduced_dvd (u z : ℕ) : u/(z.gcd u) ∣ u := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right z u)

noncomputable def residue (n u v z : ℕ) (cop : u.Coprime v) : ℕ :=
  let g := z.gcd u
  (Nat.chineseRemainder (cop.of_dvd_left (reduced_dvd u z))
    (solveLinear (z/g) (v*(n/g)) (u/g)) (solveLinear u z v)).val

theorem linear_to_coordinate {n u v z x : ℕ} (up : 0<u) (vp : 0<v)
    (cop : u.Coprime v) (unit : (z/(z.gcd u)).Coprime (u/(z.gcd u)))
    (first : (z/(z.gcd u))*x ≡ v*(n/(z.gcd u)) [MOD u/(z.gcd u)])
    (second : u*x ≡ z [MOD v]) : x ≡ residue n u v z cop [MOD period u v z] := by
  have gpos := Nat.gcd_pos_of_pos_right z up
  have divisor : z.gcd u ≤ u := Nat.le_of_dvd up (Nat.gcd_dvd_right ..)
  apply Nat.chineseRemainder_modEq_unique
  · exact solves (Nat.div_pos divisor gpos) unit first
  · exact solves vp cop second

theorem period_pos {u v z : ℕ} (up : 0<u) (vp : 0<v) : 0<period u v z :=
  Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd up (Nat.gcd_dvd_right z u)) (Nat.gcd_pos_of_pos_right z up)) vp

/-- A proposed canonical remainder can be certified by the two small
congruences, independently of how the modular inverses were evaluated. -/
theorem residue_eq {n u v z r : ℕ} (up : 0<u) (vp : 0<v) (cop : u.Coprime v)
    (small : r<period u v z)
    (first : (z/(z.gcd u))*r ≡ v*(n/(z.gcd u)) [MOD u/(z.gcd u)])
    (second : u*r ≡ z [MOD v]) : residue n u v z cop = r := by
  have gp := Nat.gcd_pos_of_pos_right z up
  have pos : 0<u/(z.gcd u) := Nat.div_pos (Nat.le_of_dvd up (Nat.gcd_dvd_right ..)) gp
  have unit := Nat.coprime_div_gcd_div_gcd (m:=z) (n:=u) gp
  have eq := linear_to_coordinate up vp cop unit first second
  exact (eq.eq_of_lt_of_lt small (Nat.chineseRemainder_lt_mul _ _ _ pos.ne' vp.ne')).symm

/-- Combine residues a modulo h and b modulo v with a previously obtained
inverse of v. If h divides u, an inverse computed once modulo u is sufficient
for every reduced h = u/g on that slope. -/
noncomputable def merge (h v a b inv : ℕ) : ℕ :=
  b + v * (((a:ZMod h)-(b:ZMod h))*(inv:ZMod h)).val

theorem merge_eq {u h v a b inv : ℕ} (hp : 0<h) (vp : 0<v) (below : b<v)
    (cop : u.Coprime v) (div : h∣u) (inverse : v*inv ≡ 1 [MOD u]) :
    merge h v a b inv = (Nat.chineseRemainder (cop.of_dvd_left div) a b).val := by
  haveI : NeZero h := ⟨hp.ne'⟩
  have reduced : (v:ZMod h)*(inv:ZMod h)=1 := by
    simpa only [Nat.cast_mul,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (inverse.of_dvd div)
  let k := (((a:ZMod h)-(b:ZMod h))*(inv:ZMod h)).val
  have ksmall : k<h := ZMod.val_lt _
  have under : b+v*k < h*v := by
    calc
      b+v*k < v+v*k := Nat.add_lt_add_right below _
      _ = (k+1)*v := by ring
      _ ≤ h*v := Nat.mul_le_mul_right v ksmall
  have left : merge h v a b inv ≡ a [MOD h] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [merge,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
    linear_combination ((a:ZMod h)-b) * reduced
  have right : merge h v a b inv ≡ b [MOD v] := by simp [merge,Nat.ModEq,Nat.add_mod]
  exact (Nat.chineseRemainder_modEq_unique (cop.of_dvd_left div) left right).eq_of_lt_of_lt
    under (Nat.chineseRemainder_lt_mul _ _ _ hp.ne' vp.ne')

/-- Every genuine factor row has the recovered residue. The proof needs
coprime weights; it places no coprimality requirement on the input product. -/
theorem coordinate {n u v z x y : ℕ} (up : 0<u) (vp : 0<v) (cop : u.Coprime v)
    (prod : n=x*y) (label : z=u*x+v*y) : x ≡ residue n u v z cop [MOD period u v z] := by
  obtain ⟨_,first,unit⟩ := reduced_congruence up cop prod label
  apply linear_to_coordinate up vp cop unit.symm first
  rw [label]
  simp [Nat.ModEq,Nat.add_mod]

/-- When z is a unit modulo u, the full weight product is the stride. -/
theorem unit_period {u v z : ℕ} (unit : z.Coprime u) : period u v z=u*v := by
  simp only [period,unit, Nat.div_one]

/-- Least nonnegative offset from a block's first candidate to the residue. -/
noncomputable def offset (start m r : ℕ) := ((r:ZMod m)-(start:ZMod m)).val

noncomputable def positions (start width m r : ℕ) : Finset ℕ :=
  let off := offset start m r
  (range (laneLength m width off)).image (fun j => start+off+m*j)

theorem offset_mod {start m r j : ℕ} (mp : 0<m) :
    start+j ≡ r [MOD m] ↔ j%m=offset start m r := by
  haveI : NeZero m := ⟨mp.ne'⟩
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_add]
  have hj := ZMod.val_natCast m j
  constructor
  · intro h
    have eq : (j:ZMod m)=(r:ZMod m)-start := by rw [←h]; abel
    exact hj.symm.trans (congrArg ZMod.val eq)
  · intro h
    have eq : (j:ZMod m)=(r:ZMod m)-start := ZMod.val_injective _ (hj.trans h)
    rw [eq]; abel

theorem mem_positions {start width m r x : ℕ} (mp : 0<m) :
    x∈positions start width m r ↔ start≤x ∧ x<start+width ∧ x≡r [MOD m] := by
  haveI : NeZero m := ⟨mp.ne'⟩
  have small : offset start m r < m := ZMod.val_lt _
  simp only [positions,mem_image,mem_range]
  constructor
  · rintro ⟨j,inRange,rfl⟩
    have offset_ok := (index_lt small width j).mpr inRange
    refine ⟨by omega,by omega,?_⟩
    rw [Nat.add_assoc]
    apply (offset_mod mp).mpr
    simp [Nat.mod_eq_of_lt small]
  · rintro ⟨le,hi,mod⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
    have eq := (offset_mod mp).mp mod
    have full := Nat.mod_add_div j m
    rw [eq] at full
    exact ⟨j/m,(index_lt small width _).mp (by omega),by omega⟩

/-- The ceiling of width/m counts complete and incomplete periods. -/
def probeBound (width m : ℕ) := width/m + if width%m=0 then 0 else 1

theorem card_positions (start width m r : ℕ) (mp : 0<m) :
    (positions start width m r).card = laneLength m width (offset start m r) := by
  rw [positions,Finset.card_image_of_injective,Finset.card_range]
  intro i j eq
  exact Nat.eq_of_mul_eq_mul_left mp (Nat.add_left_cancel eq)

theorem positions_le (start width m r : ℕ) (mp : 0<m) :
    (positions start width m r).card ≤ probeBound width m := by
  rw [card_positions _ _ _ _ mp]
  unfold laneLength probeBound
  split_ifs <;> omega

theorem short {m width : ℕ} (mp : 0<m) (lim : width≤m) : probeBound width m≤1 := by
  unfold probeBound
  rcases lim.eq_or_lt with rfl|lt
  · simp [Nat.div_self mp]
  · rw [Nat.div_eq_of_lt lt]
    split_ifs <;> omega

/-- Generate only the positions in the recovered progression, returning the
empty set when the gcd already rules out the line. -/
noncomputable def candidates (n u v z start width : ℕ) (cop : u.Coprime v) : Finset ℕ :=
  if z.gcd u ∣ n then positions start width (period u v z) (residue n u v z cop) else ∅

/-- Even a nonunit trace needs at most one probe per period, plus the possible
last partial period. This bound counts product checks, apart from setup. -/
theorem probes {n u v z start width : ℕ} (up : 0<u) (vp : 0<v) (cop : u.Coprime v) :
    (candidates n u v z start width cop).card ≤ probeBound width (period u v z) := by
  unfold candidates
  split
  · exact positions_le _ _ _ _ (period_pos up vp)
  · simp

theorem one_probe {n u v z start width : ℕ} (up : 0<u) (vp : 0<v) (cop : u.Coprime v)
    (fits : width≤period u v z) : (candidates n u v z start width cop).card≤1 :=
  (probes up vp cop).trans (short (period_pos up vp) fits)

/-- With u≥v, a denominator v whose square covers the block is sufficient in
the unit case. The upper cap on the schedule's denominator alone gives no
lower bound on v. -/
theorem one_of_large_denominator {n u v z start width : ℕ} (up : 0<u) (vp : 0<v)
    (cop : u.Coprime v) (unit : z.Coprime u) (slope : v≤u) (fits : width≤v^2) :
    (candidates n u v z start width cop).card≤1 := by
  apply one_probe up vp cop
  rw [unit_period unit]
  exact fits.trans (by simpa only [pow_two] using Nat.mul_le_mul_right v slope)

/-- A division by the known weight v gives a possible partner. The two
equalities certify the original equation and product using integers. -/
def lineCheck (n u v z x : ℕ) : Bool :=
  let y := (z-u*x)/v
  decide (z=u*x+v*y ∧ n=x*y)

theorem lineCheck_iff {n u v z x : ℕ} (vp : 0<v) :
    lineCheck n u v z x = true ↔ ∃ y : ℕ, n=x*y ∧ z=u*x+v*y := by
  simp only [lineCheck,decide_eq_true_eq]
  constructor
  · rintro ⟨label,prod⟩
    exact ⟨_,prod,label⟩
  · rintro ⟨y,prod,label⟩
    have same : (z-u*x)/v = y := by rw [label,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ vp]
    exact same ▸ ⟨label,prod⟩

/-- The restricted search and one final product check preserve exactly the
factor rows in the original block for an arbitrary natural input. -/
theorem checked_iff {n u v z start width x : ℕ} (up : 0<u) (vp : 0<v) (cop : u.Coprime v) :
    x∈(candidates n u v z start width cop).filter (fun a => lineCheck n u v z a) ↔
      start≤x ∧ x<start+width ∧ ∃ y : ℕ, n=x*y ∧ z=u*x+v*y := by
  rw [Finset.mem_filter,lineCheck_iff vp]
  constructor
  · rintro ⟨mem,y,prod,label⟩
    have gdiv := (reduced_congruence up cop prod label).1
    rw [candidates,if_pos gdiv] at mem
    obtain ⟨left,right,_⟩ := (mem_positions (period_pos up vp)).mp mem
    exact ⟨left,right,y,prod,label⟩
  · rintro ⟨left,right,y,prod,label⟩
    have gdiv := (reduced_congruence up cop prod label).1
    rw [candidates,if_pos gdiv]
    exact ⟨(mem_positions (period_pos up vp)).mpr ⟨left,right,coordinate up vp cop prod label⟩,
      y,prod,label⟩

/-- The unit direction supplies no coordinate sieve and keeps every position. -/
theorem unit_slope (n z start width : ℕ) :
    (candidates n 1 1 z start width (by decide)).card=width := by
  rw [candidates,if_pos (by simp),card_positions _ _ _ _ (period_pos (by decide) (by decide))]
  simp [laneLength,period,Nat.mod_one]

/-- The published 119423 block has exactly one candidate on its successful
label and none on the adjacent label. The third check uses a nonunit trace. -/
theorem examples :
    residue 119423 5 4 3091 (by decide) = 7 ∧
    candidates 119423 5 4 3091 301 14 (by decide) = {307} ∧
    lineCheck 119423 5 4 3091 307 = true ∧
    candidates 119423 5 4 3092 301 14 (by decide) = ∅ ∧
    period 6 5 57 = 10 ∧ candidates 21 6 5 57 6 4 (by decide) = {7} ∧
    lineCheck 21 6 5 57 7 = true ∧ candidates 22 6 5 57 6 4 (by decide) = ∅ := by
  have a : residue 119423 5 4 3091 (by decide) = 7 :=
    residue_eq (by decide) (by decide) _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b : residue 119423 5 4 3092 (by decide) = 16 :=
    residue_eq (by decide) (by decide) _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c : residue 21 6 5 57 (by decide) = 7 :=
    residue_eq (by decide) (by decide) _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [candidates, a, b, c]
  decide +kernel

end PrimeFactors.QuotientStripLineCoordinate
