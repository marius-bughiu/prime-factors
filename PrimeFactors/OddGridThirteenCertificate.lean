import PrimeFactors.OddGridAbsoluteSineMean
import PrimeFactors.OddGridSpectralReading

/-! An odd degree-thirteen polynomial tangent to one at three rational nodes.
Two positive-coefficient identities certify its bounds on the full interval.
The normalized first-half sine sums give its finite absolute-mean bound. -/
namespace PrimeFactors.OddGridThirteenCertificate

open Finset OddPrefixSineWave
open private sine_neg from PrimeFactors.OddPrefixSineSites
open private half_grid from PrimeFactors.OddGridAbsoluteSineMean
open private C cos_double from PrimeFactors.OddGridSpectralReading

def denominator : ℕ := 1107193336113448800

def coeff : Fin 7→ℤ :=
  ![6173894268264854376,-39879006624427061210,164340996530574363053,-377853968538184268340,
    481007368519464119121,-316991296845748168200,84309206026169610000]

noncomputable def poly (x : ℝ) := (∑ i : Fin 7,(coeff i:ℝ)*x^(2*i.val+1))/denominator

private def residual : Fin 7→ℕ :=
  ![3417263383066200,22711323236658326,66714485183717390,108049706102651283,
    100189415341027701,49961010978470880,10408543953848100]

private def bernstein : Fin 13→ℕ :=
  ![6173894268264854376,74086731219178252512,367598015081053327606,959466672773997350620,
    1425863361222459524723,1418971437779112225016,1553780847064940486468,1776186585593203961800,
    998553869248325569751,142821853113356058172,115713012660617321276,12947706376757074880,
    1107193336113448800]

private theorem factor (x : ℝ) :
    1-poly x=(1-x)*(x-1/3)^2*(x-2/3)^2*(x-9/10)^2*
      (∑i : Fin 7,(residual i:ℝ)*x^i.val)/136690535322648 := by
  norm_num [poly,Fin.sum_univ_succ,coeff,residual,denominator]; ring

private theorem positive_basis (x : ℝ) :
    poly x=x*(∑i : Fin 13,(bernstein i:ℝ)*x^i.val*(1-x)^(12-i.val))/denominator := by
  norm_num [poly,Fin.sum_univ_succ,coeff,bernstein,denominator]; ring

theorem zero : poly 0=0 := by simp [poly]

theorem neg (x : ℝ) : poly (-x)= -poly x := by
  simp only [poly,Even.neg_pow (even_two_mul _) x,pow_succ,mul_neg,sum_neg_distrib,neg_div]

/-- The factorization and positive Bernstein expansion bound the polynomial
on the right half of the interval. Its oddness supplies the left half. -/
theorem nonnegative_unit {x : ℝ} (lo : 0≤x) (hi : x≤1) : 0≤poly x ∧ poly x≤1 := by
  have t : 0≤1-x := sub_nonneg.mpr hi
  constructor
  · rw [positive_basis]; positivity
  · have h : 0≤1-poly x := by rw [factor]; positivity
    linarith

theorem bounded {x : ℝ} (hx : |x|≤1) : |poly x|≤1 := by
  by_cases xp : 0≤x
  · have p := nonnegative_unit xp ((le_abs_self x).trans hx)
    simpa [abs_of_nonneg p.1] using p.2
  · have p := nonnegative_unit (x:= -x) (by linarith) ((neg_le_abs x).trans hx)
    rw [neg] at p
    rw [abs_of_nonpos (by linarith : poly x≤0)]; exact p.2

/-- At every site the approximant is the true sine times a nonnegative scale. -/
theorem scaled {x : ℝ} (hx : |x|≤1) : ∃s : ℝ, 0≤s ∧ poly x=x*s := by
  by_cases z : x=0
  · subst x; exact ⟨0,le_rfl,by simp [zero]⟩
  refine ⟨poly x/x,?_,by field_simp⟩
  rcases lt_or_gt_of_ne z with hn|hp
  · have h := (nonnegative_unit (x:=-x) (by linarith) ((neg_le_abs x).trans hx)).1
    rw [neg] at h
    rw [←neg_div_neg_eq]; exact div_nonneg h (by linarith)
  · exact div_nonneg (nonnegative_unit hp.le ((le_abs_self _).trans hx)).1 hp.le

def scale : ℕ := 283441494045042892800

def amplitude : Fin 7→ℕ :=
  ![355347504407163743462,110251333134081279721,57486741528081092309,33952831388815535271,
    20288681571233505321,10746594315174233925,5269325376635600625]

private noncomputable def oddSine (x : ℝ) : ℕ→ℝ
  | 0 => x
  | 1 => (3-4*x^2)*x
  | n+2 => 2*(1-2*x^2)*oddSine x (n+1)-oddSine x n

private theorem pair {d : ℕ} [NeZero d] (t x : ZMod d) :
    sine (t+2*x)+sine (t-2*x)=2*(1-2*(sine x)^2)*sine t := by
  have h : sine (t+2*x)+sine (t-2*x)=2*C (2*x)*sine t := by
    simp only [sub_eq_add_neg,sine,C,AddChar.map_add_eq_mul,←conjugate,Complex.mul_im,
      Complex.conj_re,Complex.conj_im]; ring
  rwa [cos_double] at h

private theorem multiple {d : ℕ} [NeZero d] (x : ZMod d) (n : ℕ) :
    oddSine (sine x) n=sine (((2*n+1:ℕ):ZMod d)*x) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [oddSine]
  | one =>
    have h := pair x x
    rw [show x+2*x=3*x by ring,show x-2*x= -x by ring,sine_neg] at h
    norm_num [oddSine]; linarith only [h]
  | more n h j =>
    rw [oddSine,j,h]
    let t : ZMod d := ((2*(n+1)+1:ℕ):ZMod d)*x
    have h' := pair t x
    have add' : t+2*x=((2*(n+2)+1:ℕ):ZMod d)*x := by dsimp [t]; push_cast; ring
    have sub' : t-2*x=((2*n+1:ℕ):ZMod d)*x := by dsimp [t]; push_cast; ring
    rw [add',sub'] at h'
    change 2*(1-2*(sine x)^2)*sine t-_= _
    linarith only [h']

/-- The seven positive coefficients compute the same polynomial on the grid. -/
theorem real_spectrum {d : ℕ} [NeZero d] (x : ZMod d) :
    (scale:ℝ)*poly (sine x)=∑i : Fin 7,(amplitude i:ℝ)*sine (((2*i.val+1:ℕ):ZMod d)*x) := by
  simp_rw [←multiple]
  norm_num [Fin.sum_univ_succ,poly,coeff,amplitude,scale,denominator,oddSine]; ring

private theorem numeric : (923:ℚ)/1000*scale ≤ ∑i : Fin 7,(amplitude i:ℚ)*
    ((7/11:ℚ)/(2*i.val+1)-(11/14:ℚ)*(2*i.val+1)/51^2) := by decide +kernel

/-- At every width above fifty, the complete absolute mean is at least 0.923. -/
theorem absolute_mean {d : ℕ} [Fact d.Prime] (od : Odd d) (wide : 50<d) (u : (ZMod d)ˣ) :
    (d:ℝ)*(923/1000:ℝ) ≤ ∑ t : ZMod d, |poly (sine (t*u.val))| := by
  let f (t : ZMod d) := |poly (sine t)|
  have per := Equiv.sum_comp u.mulRight f
  change (∑t : ZMod d, f (t*u.val))=∑t : ZMod d,f t at per
  change _ ≤ ∑t : ZMod d, f (t*u.val)
  rw [per,half_grid od f (by simp [f,sine,zero]) (fun x=>by simp [f,sine_neg,neg])]
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_le_sum (s:=range (d/2)) (fun (j : ℕ) _=>le_abs_self (poly (sine ((j:ZMod d)+1))))) (by norm_num : (0:ℝ)≤2))
  have sc : (0:ℝ)<scale := by norm_num [scale]
  apply le_of_mul_le_mul_left (a:=(scale:ℝ)) _ sc
  have calc' := Rat.cast_le (K:=ℝ) |>.mpr numeric
  push_cast at calc'
  calc (scale:ℝ)*((d:ℝ)*(923/1000:ℝ)) = d*(923/1000*scale) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left calc' (show (0:ℝ)≤d by positivity)
       _ ≤ ∑i : Fin 7, (amplitude i:ℝ)*(2*∑j∈range (d/2),sine (((2*i.val+1:ℕ):ZMod d)*((j:ZMod d)+1))) := by
         rw [mul_sum]; apply sum_le_sum; intro i _
         have h := OddGridHalfSineMoment.lower od wide (show Odd (2*i.val+1) from ⟨i.val,rfl⟩) (by omega : 2*i.val+1≤25)
         push_cast at h
         simpa only [mul_left_comm,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (amplitude i): (0:ℝ)≤_)
       _ = _ := by
         conv_rhs => rw [mul_left_comm,mul_sum]
         simp only [mul_sum,real_spectrum]
         rw [sum_comm]
         apply sum_congr rfl; intro j _
         apply sum_congr rfl; intro i _; ring

end PrimeFactors.OddGridThirteenCertificate
