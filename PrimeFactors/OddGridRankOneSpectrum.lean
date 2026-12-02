import PrimeFactors.OddGridPolynomialCertificate

/-! # Exact signed spectrum of the degree-25 bounded approximation

All thirteen positive sine coefficients have a common denominator.
The Laurent polynomial identity is checked over the complex numbers. -/
namespace PrimeFactors.OddGridRankOneSpectrum

open Finset OddGridPolynomialCertificate OddPrefixSineWave

abbrev Mode := Bool × Fin 13

/-- Common denominator for the real sine series. -/
def scale : ℕ := 57147744431

def amplitude (j : Fin 13) : ℕ :=
  ![72319272025,22999812550,12629671450,7932871925,5207543275,3438884100,
    2230928700,1392900355,817550525,436336450,200211550,70438225,13810511] j

def index (u : Mode) : ℤ := if u.1 then (2*u.2.val+1:ℕ) else -((2*u.2.val+1:ℕ):ℤ)
def signed (u : Mode) : ℤ := if u.1 then (amplitude u.2:ℤ) else -(amplitude u.2:ℤ)

theorem index_abs (u : Mode) : (index u).natAbs=2*u.2.val+1 := by
  rcases u with ⟨s,j⟩; cases s <;> simp only [index,Bool.false_eq_true,if_false,if_true,Int.natAbs_neg,Int.natAbs_natCast]

theorem index_inj : Function.Injective index := by
  rintro ⟨a,i⟩ ⟨b,j⟩ eq
  have ab:=congrArg Int.natAbs eq
  rw [index_abs,index_abs] at ab
  have ij : i=j:=Fin.ext (by dsimp only at ab; omega)
  subst j
  cases a <;> cases b <;> simp [index] at eq ⊢ <;> omega

/-- Absolute numerator on odd harmonic n, extended by zero above 25.
Between adjacent odd harmonics this uses the right-hand value at even n. -/
def weight (n : ℕ) : ℕ := if h : n/2<13 then amplitude ⟨n/2,h⟩ else 0

theorem weight_antitone : Antitone weight := by
  intro u v le
  have monotone : ∀ i j : Fin 13,i≤j → amplitude j≤amplitude i:=by decide +kernel
  unfold weight
  split_ifs with vh uh uh
  · exact monotone _ _ (Nat.div_le_div_right le)
  · omega
  · exact Nat.zero_le _
  · exact le_rfl

theorem weight_at (u : Mode) : weight (index u).natAbs=amplitude u.2 := by
  rw [index_abs]; unfold weight
  have eq : (2*u.2.val+1)/2=u.2.val:=by omega
  simp only [eq,dif_pos u.2.isLt,Fin.eta]

theorem signed_abs (u : Mode) : (signed u).natAbs=amplitude u.2 := by
  rcases u with ⟨s,j⟩; cases s <;> simp [signed]

theorem index_odd (u : Mode) : Odd (index u) := by
  rcases u with ⟨s,j⟩; cases s
  · use -(j.val:ℤ)-1; simp [index]; ring
  · use (j.val:ℤ); simp [index]

theorem mode_of_odd (m : ℤ) (odd : Odd m) (small : m.natAbs≤25) : ∃u : Mode,index u=m := by
  let i : Fin 13:=⟨m.natAbs/2,by omega⟩
  obtain ⟨q,hq⟩:=odd
  by_cases pos : 0≤m
  · refine ⟨(true,i),?_⟩
    have h : (m.natAbs:ℤ)=m:=by rw [Int.natCast_natAbs,abs_of_nonneg pos]
    simp only [index,if_true,i,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]; omega
  · refine ⟨(false,i),?_⟩
    have h : (m.natAbs:ℤ)= -m:=by rw [Int.natCast_natAbs,abs_of_neg (by omega)]
    simp only [index,Bool.false_eq_true,if_false,i,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]; omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem polynomial_identity (z : ℂ) :
    (scale:ℂ)*(∑ i : Fin 13,(coeff i:ℂ)*(-1:ℂ)^i.val*4^(12-i.val)*
      (z^2-1)^(2*i.val+1)*z^(24-2*i.val))=
    (denominator:ℂ)*4^12*(∑ i : Fin 13,(amplitude i:ℂ)*(z^(26+2*i.val)-z^(24-2*i.val))) := by
  norm_num [Fin.sum_univ_succ,coeff,amplitude,scale,denominator]
  ring

private theorem scale_moment (x : ℝ) (i : ℕ) :
    (2*Complex.I)*(x:ℂ)^(2*i+1)=(-1/4:ℂ)^i*(2*Complex.I*(x:ℂ))^(2*i+1) := by
  have h : (-1/4:ℂ)*(2*Complex.I)^2=1:=by rw [mul_pow,Complex.I_sq]; norm_num
  have hi:=congrArg (·^i) h
  simp only [mul_pow,one_pow] at hi
  rw [mul_pow,pow_succ ((2:ℂ)*Complex.I),pow_mul]
  linear_combination -(2*Complex.I)*(x:ℂ)^(2*i+1)*hi

private theorem anti (z : ℂ) (nz : z≠0) (i : Fin 13) :
    (z-z⁻¹)^(2*i.val+1)*z^25=(z^2-1)^(2*i.val+1)*z^(24-2*i.val) := by
  have e : 25=(2*i.val+1)+(24-2*i.val):=by omega
  calc _ = ((z-z⁻¹)*z)^(2*i.val+1)*z^(24-2*i.val) := by
         conv_lhs => rhs; rw [e,pow_add]
         rw [mul_pow]; ring
       _ = _ := by rw [sub_mul,inv_mul_cancel₀ nz,←sq]

private theorem frequencies (z : ℂ) (nz : z≠0) (i : Fin 13) :
    (z^(2*i.val+1)-(z⁻¹)^(2*i.val+1))*z^25=z^(26+2*i.val)-z^(24-2*i.val) := by
  rw [sub_mul,←pow_add,show 2*i.val+1+25=26+2*i.val by omega]
  congr 1
  conv_lhs => rhs; rw [show 25=(2*i.val+1)+(24-2*i.val) by omega,pow_add]
  rw [←mul_assoc,←mul_pow,inv_mul_cancel₀ nz,one_pow,one_mul]

/-- Signed complex Fourier coefficients scaled so the denominator of each
is 2i times the common real sine denominator. -/
theorem fourier {p : ℕ} [NeZero p] (x : ZMod p) :
    2*Complex.I*scale*(poly (sine x):ℂ)=
      ∑ u : Mode,(signed u:ℂ)*ZMod.stdAddChar ((index u:ZMod p)*x) := by
  let z:=ZMod.stdAddChar x
  have nz : z≠0:=by simp [z,ZMod.stdAddChar_apply]
  have zneg : ZMod.stdAddChar (-x)=z⁻¹:=AddChar.map_neg_eq_inv ..
  have zd : z-z⁻¹=2*Complex.I*(sine x:ℂ):=by simpa only [zneg] using difference x
  have clear (i : Fin 13) : (-1/4:ℂ)^i.val*4^12=(-1:ℂ)^i.val*4^(12-i.val) := by
    conv_lhs => rhs; rw [show 12=i.val+(12-i.val) by omega,pow_add]
    rw [←mul_assoc,←mul_pow]; norm_num
  have exp (i : Fin 13) : ZMod.stdAddChar (((2*i.val+1:ℕ):ZMod p)*x)=z^(2*i.val+1) := by
    rw [←nsmul_eq_mul,AddChar.map_nsmul_eq_pow]
  have expn (i : Fin 13) : ZMod.stdAddChar (-((2*i.val+1:ℕ):ZMod p)*x)=(z⁻¹)^(2*i.val+1) := by
    rw [neg_mul,AddChar.map_neg_eq_inv,exp,inv_pow]
  have right : (∑ u : Mode,(signed u:ℂ)*ZMod.stdAddChar ((index u:ZMod p)*x))=
      ∑ i : Fin 13,(amplitude i:ℂ)*(z^(2*i.val+1)-(z⁻¹)^(2*i.val+1)) := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool,←sum_add_distrib]
    apply sum_congr rfl; intro i _
    simp only [signed,index,Bool.not_eq_true,Bool.false_eq_true,if_false,if_true,Int.cast_neg,
      Int.cast_natCast,exp,expn]
    ring
  rw [right]
  have hc : (denominator:ℂ)≠0:=by norm_num [denominator]
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hc (by norm_num : (4:ℂ)^12≠0)) (pow_ne_zero _ nz))
  simp only [poly,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast,
    Complex.ofReal_natCast,Complex.ofReal_pow]
  calc _ = (scale:ℂ)*(∑ i : Fin 13,(coeff i:ℂ)*(-1:ℂ)^i.val*4^(12-i.val)*
      (z^2-1)^(2*i.val+1)*z^(24-2*i.val)) := by
         have simplify (w : ℂ) : 2*Complex.I*scale*(w/denominator)*(denominator*4^12*z^25)=
             (scale:ℂ)*((2*Complex.I*w)*4^12*z^25) := by field_simp; ring
         rw [simplify]
         congr 1
         simp only [mul_sum,sum_mul]
         apply sum_congr rfl; intro i _
         have H:=scale_moment (sine x) i.val
         rw [←zd] at H
         calc
           _ = ((coeff i:ℂ)*((-1/4:ℂ)^i.val*4^12))*((z-z⁻¹)^(2*i.val+1)*z^25) := by
                 linear_combination (coeff i:ℂ)*4^12*z^25*H
           _ = _ := by rw [clear,anti z nz]; ring
       _ = _ := polynomial_identity z
       _ = _ := by
         simp only [mul_sum,sum_mul]
         apply sum_congr rfl; intro i _
         linear_combination -(denominator:ℂ)*4^12*(amplitude i:ℂ)*(frequencies z nz i)

end PrimeFactors.OddGridRankOneSpectrum
