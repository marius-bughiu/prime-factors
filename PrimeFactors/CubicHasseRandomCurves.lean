import PrimeFactors.CubicHasseSextic

/-! Uniform nonsingular short models give exactly the same weight to each
rational j-invariant, including j=0 and j=1728. -/
noncomputable section
namespace PrimeFactors.CubicHasseRandomCurves
open Polynomial
open scoped Polynomial Classical
variable {K : Type*} [Field K]

abbrev Row (K : Type*) := K×K
def delta (r : Row K) := 4*r.1^3+27*r.2^2
def label (r : Row K) := 4*r.1^3/delta r
def good (K : Type*) [Field K] := {r : Row K // delta r≠0}

private def c (j : K) := 27*j/(4*(1-j))
def row (j u : K) : Row K :=
  if j=0 then (0,u) else if j=1 then (u,0) else (c j*u^2,c j*u^3)

private theorem c_ne (four : (4:K)≠0) (twenty : (27:K)≠0) {j : K} (z : j≠0) (one : j≠1) :
    c j≠0 := div_ne_zero (mul_ne_zero twenty z) (mul_ne_zero four (sub_ne_zero.mpr one.symm))

private theorem c_den (four : (4:K)≠0) {j : K} (one : j≠1) : 4*c j+27=27/(1-j) := by
  unfold c;field_simp [four,sub_ne_zero.mpr one.symm];ring

theorem row_good (four : (4:K)≠0) (twenty : (27:K)≠0) (j : K) {u : K} (unit : u≠0) :
    delta (row j u)≠0 := by
  by_cases z : j=0
  · simp [row,z,delta,twenty,unit]
  by_cases o : j=1
  · simp [row,o,delta,four,unit]
  have eq : delta (row j u)=(c j)^2*u^6*(4*c j+27):=by simp [row,z,o,delta];ring
  rw [eq,c_den four o]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (c_ne four twenty z o)) (pow_ne_zero _ unit))
    (div_ne_zero twenty (sub_ne_zero.mpr (Ne.symm o)))

theorem row_label (four : (4:K)≠0) (twenty : (27:K)≠0) (j : K) {u : K} (unit : u≠0) :
    label (row j u)=j := by
  by_cases z : j=0
  · simp [row,z,label,delta]
  by_cases o : j=1
  · simp [row,o,label,delta,four,unit]
  apply (div_eq_iff (row_good four twenty j unit)).mpr
  simp only [row,if_neg z,if_neg o,delta]
  have ce : 4*(1-j)*c j=27*j:=by rw [c];field_simp [four, sub_ne_zero.mpr (Ne.symm o)]
  linear_combination u^6*(c j)^2*ce

private def coordinate (r : Row K) := if r.1=0 then r.2 else if r.2=0 then r.1 else r.2/r.1

private theorem coord_ne {r : Row K} (sm : delta r≠0) : coordinate r≠0 := by
  unfold coordinate;split_ifs with a b
  · intro b;exact sm (by simp [delta,a,b])
  · assumption
  · exact div_ne_zero b a

private theorem coord_row (four : (4:K)≠0) (twenty : (27:K)≠0) (j : K) {u : K} (unit : u≠0) :
    coordinate (row j u)=u := by
  by_cases z : j=0
  · simp [z,row,coordinate]
  by_cases o : j=1
  · simp [o,row,coordinate,unit]
  simp [row,z,o,coordinate,c_ne four twenty z o,unit]
  field_simp [c_ne four twenty z o,unit];ring

private theorem recover (four : (4:K)≠0) (twenty : (27:K)≠0) {r : Row K} (sm : delta r≠0) :
    row (label r) (coordinate r)=r := by
  rcases r with ⟨a,b⟩
  by_cases A : a=0
  · simp [A,row,label,coordinate,delta]
  by_cases B : b=0
  · simp [B,A,row,label,coordinate,delta,four]
  have z : label (a,b)≠0:=div_ne_zero (mul_ne_zero four (pow_ne_zero _ A)) sm
  have one : label (a,b)≠1:=by
    intro eq
    have e:=(div_eq_iff sm).mp eq
    dsimp only [delta] at e
    exact (mul_ne_zero twenty (pow_ne_zero 2 B)) (by linear_combination -e)
  have hc : c (label (a,b))=a^3/b^2:=by
    have e : 1-label (a,b)=27*b^2/delta (a,b):=by
      unfold label;field_simp [sm];simp [delta]
    rw [c,e,label];dsimp only
    field_simp [sm,A,B,four,twenty];ring
  simp only [row,if_neg z,if_neg one,hc,coordinate,if_neg A,if_neg B]
  apply Prod.ext <;> dsimp <;> field_simp <;> ring

/-- Normalized j equals j/1728. The second coordinate ranges over all nonzero
field elements and runs through each model above that j exactly once. -/
def coordinates (four : (4:K)≠0) (twenty : (27:K)≠0) : good K ≃ K×Kˣ where
  toFun r := (label r.val,Units.mk0 (coordinate r.val) (coord_ne r.property))
  invFun v := ⟨row v.1 v.2,row_good four twenty _ v.2.ne_zero⟩
  left_inv r := Subtype.ext (recover four twenty r.property)
  right_inv v := Prod.ext (row_label four twenty _ v.2.ne_zero)
    (Units.ext (coord_row four twenty _ v.2.ne_zero))

def poly (r : Row K) : K[X] := X^3+C r.1*X+C r.2
def own (h : ℕ) (r : Row K) : K := ((poly r)^h).coeff (2*h)

/-- Away from the two exceptional invariants, the remaining unit varies by
the ordinary quadratic-twist weights. -/
theorem weighted (h : ℕ) (a b : K) {u : K} (unit : u≠0) :
    own h (a*u^2,b*u^3)=u^h*own h (a,b) := by
  have eq : (poly (a*u^2,b*u^3)).comp (C u*X)=C (u^3)*poly (a,b):=by simp [poly];ring
  have id:=congrArg (fun Q : K[X]=>Q.coeff (2*h)) (congrArg (fun Q : K[X]=>Q^h) eq)
  simp only [←pow_comp,comp_C_mul_X_coeff,mul_pow,←map_pow,coeff_C_mul] at id
  apply mul_right_cancel₀ (pow_ne_zero (2*h) unit)
  change _=(u^h*((poly (a,b))^h).coeff (2*h))*u^(2*h)
  rw [own,id,←pow_mul,show 3*h=h+2*h by omega,pow_add];ring

private theorem x_axis (h : ℕ) (a : K) :
    own h (a,0)=if 2∣h then a^(h-h/2)*(h.choose (h/2):K) else 0 := by
  have shape : poly (a,0)=X*(expand K 2 (X+C a)):=by simp [poly];ring
  rw [own,shape,mul_pow,show 2*h=h+h by omega,coeff_X_pow_mul,←map_pow,coeff_expand (by decide : 0<2)]
  split_ifs <;> simp [coeff_X_add_C_pow]

/-- Every model over a fixed rational j has the same vanishing status,
including all sextic twists at zero and all quartic twists at 1728. -/
theorem row_zero (h : ℕ) (j : K) {u : K} (unit : u≠0) :
    own h (row j u)=0 ↔ own h (row j 1)=0 := by
  by_cases z : j=0
  · simp only [row,if_pos z,own,poly,C_0,zero_mul,add_zero]
    change ((CubicHasseSextic.model u)^h).coeff (2*h)=0 ↔ ((CubicHasseSextic.model (1:K))^h).coeff (2*h)=0
    rw [CubicHasseSextic.coefficient,CubicHasseSextic.coefficient (1:K)]
    split_ifs <;> simp [unit]
  by_cases o : j=1
  · simp only [row,if_neg z,if_pos o,x_axis]
    split_ifs <;> simp [unit]
  simp [row,z,o,weighted h _ _ unit,unit]

end PrimeFactors.CubicHasseRandomCurves
