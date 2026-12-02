import PrimeFactors.OddGridCosineMoment
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! A bounded odd polynomial of degree 25. Its derivative is a square
and its squared mean on any sufficiently wide prime sine grid is rational. -/
namespace PrimeFactors.OddGridPolynomialCertificate

open Finset OddPrefixSineWave

def denominator : ℕ := 46804002688989

/-- Numerators of the odd-power coefficients. -/
def coeff : Fin 13 → ℤ :=
  ![346393510588125,-4433836935528000,42640843214249280,-270735512471424000,
    1169085167490240000,-3531781764725760000,7592827691344896000,-11678917484233359360,
    12757894310633472000,-9663456565002240000,4824802728345600000,-1427989044658176000,
    189763877490130944]

noncomputable def poly (x : ℝ) : ℝ := (∑ i : Fin 13,(coeff i : ℝ)*x^(2*i.val+1))/denominator

private noncomputable def kernel (x : ℝ) :=
  455 - 8736*x^2 + 56160*x^4 - 166400*x^6 + 249600*x^8 - 184320*x^10 + 53248*x^12

private theorem derivative (x : ℝ) :
    HasDerivAt poly ((1673196525:ℝ)*(kernel x)^2/denominator) x := by
  let f (i : Fin 13) (y : ℝ) := (coeff i : ℝ)*y^(2*i.val+1)
  let f' (i : Fin 13) := (coeff i : ℝ)*((2*i.val+1:ℕ)*x^(2*i.val))
  have der (i : Fin 13) : HasDerivAt (f i) (f' i) x := by
    simpa [f,f'] using (hasDerivAt_pow (2*i.val+1) x).const_mul (coeff i : ℝ)
  have joined := (HasDerivAt.sum (u:=univ) (A:=f) (A':=f') (fun i _ => der i)).div_const (denominator:ℝ)
  convert joined using 1
  norm_num [Fin.sum_univ_succ,f',coeff,kernel,denominator]
  ring

theorem monotone : Monotone poly := monotone_of_deriv_nonneg
  (fun x => (derivative x).differentiableAt) (fun x => by
    rw [(derivative x).deriv]; exact div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Nat.cast_nonneg _))

theorem zero : poly 0=0 := by simp [poly]

theorem neg (x : ℝ) : poly (-x)= -poly x := by
  simp only [poly,Even.neg_pow (even_two_mul _) x,pow_succ,mul_neg,Finset.sum_neg_distrib,neg_div]

theorem at_one : poly 1=1 := by norm_num [poly,coeff,denominator,Fin.sum_univ_succ]

theorem bounded {x : ℝ} (hx : |x|≤1) : |poly x|≤1 := by
  obtain ⟨lo,hi⟩ := abs_le.mp hx
  have lower := monotone lo
  have upper := monotone hi
  rw [neg,at_one] at lower
  rw [at_one] at upper
  exact abs_le.mpr ⟨lower,upper⟩

/-- Numerators after writing the polynomial as x times powers of 1-x². -/
private def cosCoeff : Fin 13 → ℤ :=
  ![46804002688989,23361008029632,21456114249024,-147404950318080,2861892920839680,
    -26811302832857088,150551660640116736,-532734297211404288,1217834990181089280,
    -1793226310082887680,1641339151454306304,-849177485223395328,189763877490130944]

private theorem cosine_form (x : ℝ) : poly x = x*(∑ i : Fin 13,(cosCoeff i : ℝ)*(1-x^2)^i.val)/denominator := by
  unfold poly
  congr 1
  norm_num [coeff,cosCoeff,Fin.sum_univ_succ]
  ring

private noncomputable def central (n : ℕ) : ℚ := ((2*n).choose n : ℚ)/4^n

/-- Exact first 26 even cosine moments are used in this single rational calculation. -/
private theorem numeric :
    (∑ i : Fin 13, ∑ j : Fin 13, (cosCoeff i:ℚ)*(cosCoeff j:ℚ)*
      (central (i.val+j.val)-central (i.val+j.val+1))) / (denominator:ℚ)^2 =
      6028273201849191775271/6531729387101783027522 := by decide +kernel

noncomputable abbrev energy : ℚ := 6028273201849191775271/6531729387101783027522

theorem large_energy : (11:ℚ)/12 < energy := by decide +kernel

/-- Exact for the finite grid at every nonzero dilation. -/
theorem square_mean {d : ℕ} [Fact d.Prime] (large : 50<d) (a : (ZMod d)ˣ) :
    ∑ t : ZMod d, (poly (sine (t*a.val)))^2 = (d:ℝ)*(energy:ℝ) := by
  let x (t : ZMod d) := sine (t*a.val)
  let Y (t : ZMod d) := 1-(x t)^2
  let c (i : Fin 13) : ℝ := cosCoeff i
  have m (k : ℕ) (hk : k≤25) : (∑t : ZMod d,(Y t)^k) = (d:ℝ)*(central k:ℝ) := by
    have eq := OddGridCosineMoment.moment (m:=k) (by omega : 2*k<d) a
    change (4:ℝ)^k*(∑t : ZMod d,(Y t)^k)=_ at eq
    unfold central; push_cast
    rw [←mul_div_assoc]
    exact (eq_div_iff (pow_ne_zero _ (by norm_num))).mpr (by rwa [mul_comm] at eq)
  have row (i j : Fin 13) : (∑t : ZMod d,(x t)^2*(Y t)^(i.val+j.val))=
      (d:ℝ)*((central (i.val+j.val):ℝ)-(central (i.val+j.val+1):ℝ)) := by
    have id (t : ZMod d) : (x t)^2*(Y t)^(i.val+j.val)=(Y t)^(i.val+j.val)-(Y t)^(i.val+j.val+1) := by
      rw [pow_succ]; dsimp [Y]; ring
    simp only [id,sum_sub_distrib,m _ (by omega : i.val+j.val≤25),m _ (by omega : i.val+j.val+1≤25),
      mul_sub]
  have point (t : ZMod d) : (poly (x t))^2*(denominator:ℝ)^2 =
      ∑ i : Fin 13, ∑ j : Fin 13,(c i*c j)*((x t)^2*(Y t)^(i.val+j.val)) := by
    rw [cosine_form,div_pow,div_mul_cancel₀ _ (by norm_num [denominator]),mul_pow]
    rw [sq (∑ i : Fin 13,_),sum_mul]
    simp only [mul_sum]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    dsimp [c,Y]; rw [pow_add]; ring
  have exactCalc := congrArg (fun z : ℚ => (z:ℝ)) numeric
  push_cast at exactCalc
  calc
    _ = (∑ t : ZMod d, (poly (x t))^2*(denominator:ℝ)^2)/(denominator:ℝ)^2 := by
      rw [←sum_mul,mul_div_cancel_right₀ _ (by norm_num [denominator])]
    _ = (∑ i : Fin 13, ∑ j : Fin 13,(c i*c j)*((d:ℝ)*
        ((central (i.val+j.val):ℝ)-(central (i.val+j.val+1):ℝ))))/(denominator:ℝ)^2 := by
      congr 1
      simp only [point]
      rw [sum_comm]
      apply sum_congr rfl; intro i _
      rw [sum_comm]; apply sum_congr rfl; intro j _
      rw [←mul_sum,row]
    _ = _ := by
      have e : (∑ i : Fin 13, ∑ j : Fin 13,(c i*c j)*
          ((central (i.val+j.val):ℝ)-(central (i.val+j.val+1):ℝ)))/(denominator:ℝ)^2=(energy:ℝ) := by
        simpa [energy,c] using exactCalc
      rw [←e,←mul_div_assoc,mul_sum]
      congr 1; apply sum_congr rfl; intro i _; rw [mul_sum]
      apply sum_congr rfl; intro j _; ring

end PrimeFactors.OddGridPolynomialCertificate
