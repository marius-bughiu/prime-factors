import PrimeFactors.DivisorWindowSignal
import PrimeFactors.ExtensionTrace
import PrimeFactors.JacobiProgressionWeights

/-! A uniform Fourier approximation to every signed Jacobi prefix must keep
many frequencies if exact recovery proceeds by rounding. -/

namespace PrimeFactors.JacobiPrefixFourierBudget

open Finset
open scoped ComplexConjugate
open private PrimeFactors.DivisorWindowSignal.translate from PrimeFactors.DivisorWindowSignal

variable {N : ℕ} [NeZero N]

private theorem conj_char (x : ZMod N) : conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  change conj (ZMod.toCircle x : ℂ) = (ZMod.toCircle (-x) : ℂ)
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

/-- Cyclic autocorrelation, using the unnormalized sum. -/
noncomputable def correlation (f : ZMod N → ℂ) (h : ZMod N) : ℂ :=
  ∑ y, f (y+h) * conj (f y)

private theorem spectral (f : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (correlation f) k = (‖ZMod.dft f k‖^2 : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, ZMod.dft_apply, ZMod.dft_apply]
  rw [mul_comm (conj _) _]
  simp only [correlation, smul_eq_mul, map_sum, map_mul, conj_char, neg_neg, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  refine Fintype.sum_equiv (Equiv.addRight y) _ _ (fun h => ?_)
  change _ = ZMod.stdAddChar (-((h+y)*k))*f (h+y)*(ZMod.stdAddChar (y*k)*conj (f y))
  rw [add_comm h y]
  have ch : ZMod.stdAddChar (y*k) * ZMod.stdAddChar (-((y+h)*k)) =
      ZMod.stdAddChar (-(h*k)) := by rw [← AddChar.map_add_eq_mul]; congr 1; ring
  linear_combination (norm := ring) -(f (y+h)*conj (f y))*ch

/-- Parseval in Mathlib's unnormalized convention. -/
theorem parseval (f : ZMod N → ℂ) :
    ∑ k, ‖ZMod.dft f k‖^2 = N * ∑ x, ‖f x‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  simp_rw [←spectral]
  rw [←ZMod.dft_apply_zero, ZMod.dft_dft]
  change (N:ℂ)*correlation f (-0) = _
  rw [neg_zero,correlation]
  congr 1
  apply sum_congr rfl
  intro x _
  simp [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, mul_comm]

/-- The public Jacobi symbol on the canonical residue representative. -/
def jacobi (N : ℕ) (x : ZMod N) : ℤ := jacobiSym x.val N

private theorem local_corr {p : ℕ} [Fact p.Prime] (odd : p≠2) (h : ZMod p) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x+h)*quadraticChar (ZMod p) x =
      (if h=0 then (p : ℤ) else 0)-1 := by
  by_cases zero : h=0
  · subst h
    have term (x : ZMod p) : quadraticChar (ZMod p) x * quadraticChar (ZMod p) x =
        1-(if x=0 then 1 else 0) := by
      split_ifs with z
      · simp [z]
      · simpa [←sq] using quadraticChar_sq_one z
    simp only [add_zero,term,sum_sub_distrib,ite_true,card_univ,sum_const,nsmul_eq_mul,
      mul_one,ZMod.card,sum_ite_eq',mem_univ,if_true]
  · simpa [map_mul,zero] using
      phaseCharacters_shift_sum (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n]) (a:=h) (b:=0) zero

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

private theorem integer_correlation (ne : p ≠ q) (op : p≠2) (oq : q≠2)
    (h : ZMod (p*q)) :
    ∑ x, jacobi (p*q) (x+h) * jacobi (p*q) x =
     ((if p∣h.val then (p : ℤ) else 0)-1)*((if q∣h.val then (q : ℤ) else 0)-1) := by
  let e := ZMod.chineseRemainder ((Nat.coprime_primes hp.out hq.out).mpr ne)
  have crt (x : ZMod (p*q)) : (e x).1=(x.val : ZMod p) ∧ (e x).2=(x.val : ZMod q) := by
    have rep := congrArg e (ZMod.natCast_zmod_val x)
    rw [map_natCast] at rep
    exact ⟨(congrArg Prod.fst rep).symm,(congrArg Prod.snd rep).symm⟩
  have split (x : ZMod (p*q)) : jacobi (p*q) x =
      quadraticChar (ZMod p) (e x).1 * quadraticChar (ZMod q) (e x).2 := by
    simp [jacobi, ExtensionTrace.jacobi_crt, (crt x).1,(crt x).2]
  rw [ExtensionTrace.separated e.toEquiv _
    (fun x => quadraticChar (ZMod p) (x+(e h).1)*quadraticChar (ZMod p) x)
    (fun x => quadraticChar (ZMod q) (x+(e h).2)*quadraticChar (ZMod q) x)]
  · simp only [local_corr op,local_corr oq,(crt h).1,(crt h).2,ZMod.natCast_zmod_eq_zero_iff_dvd]
  · intro x
    simp only [split, map_add, Prod.fst_add, Prod.snd_add, RingEquiv.toEquiv_eq_coe,
      RingEquiv.coe_toEquiv]
    ring

private theorem spectral_jacobi [NeZero (p*q)] (ne : p≠q) (op : p≠2) (oq : q≠2)
    (k : ZMod (p*q)) :
    (‖ZMod.dft (fun x => (jacobi (p*q) x : ℂ)) k‖^2 : ℝ) ≤ p*q := by
  let f (x : ZMod (p*q)) : ℂ := jacobi (p*q) x
  let u (x : ZMod (p*q)) : ℂ := (1 : DirichletCharacter ℂ (p*q)) x
  have equ : correlation f = ZMod.dft u := by
    funext h
    have corr := integer_correlation ne op oq h
    have ram := principal_dft_at_nat hp.out hq.out ne h.val
    rw [ZMod.natCast_zmod_val] at ram
    rw [ram]
    simpa [f,correlation,apply_ite] using congrArg (Int.castRingHom ℂ) corr
  have ps := spectral f k
  rw [equ, ZMod.dft_dft] at ps
  change ((p*q:ℕ):ℂ) * u (-k) = _ at ps
  by_cases unit : IsUnit (-k)
  · rw [show u (-k) = 1 from MulChar.one_apply unit,mul_one] at ps
    exact le_of_eq (by exact_mod_cast ps.symm)
  · rw [show u (-k) = 0 from MulChar.map_nonunit _ unit,mul_zero] at ps
    have z : ‖ZMod.dft f k‖^2 = 0 := by exact_mod_cast ps.symm
    change ‖ZMod.dft f k‖^2 ≤ _
    rw [z]
    positivity


/-- The energy in a function is divided between the retained and omitted
modes. The approximation may choose arbitrary coefficients on its support. -/
private theorem supported_energy (f g : ZMod N → ℂ) (A : Finset (ZMod N)) (B : ℝ)
    (cap : ∀ k, ‖ZMod.dft f k‖^2 ≤ B) (support : ∀ k ∉ A, ZMod.dft g k=0)
    (error : ∀ x, ‖f x-g x‖<1) :
    (N:ℝ)*(∑ x, ‖f x‖^2) < A.card*B + N^2 := by
  let d := f-g
  have mode (k : ZMod N) : ‖ZMod.dft f k‖^2 ≤
      (if k∈A then B else 0) + ‖ZMod.dft d k‖^2 := by
    by_cases h : k∈A
    · rw [if_pos h]
      linarith only [cap k, sq_nonneg ‖ZMod.dft d k‖]
    · simp [d, h, support k h]
  have total := Finset.sum_le_sum (fun k (_ : k∈univ) => mode k)
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    sum_const,nsmul_eq_mul, parseval,parseval] at total
  have err : ∑ x, ‖d x‖^2 < N := by
    calc
      _ < ∑ _ : ZMod N, (1:ℝ) := by
        apply sum_lt_sum_of_nonempty univ_nonempty
        intro x _
        have h : ‖d x‖ < 1 := error x
        nlinarith only [h, norm_nonneg (d x), mul_pos (sub_pos.mpr h) (by positivity : 0 < 1+‖d x‖)]
      _ = _ := by simp
  have pos : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  nlinarith only [total,mul_lt_mul_of_pos_left err pos]

private theorem window_energy [NeZero (p*q)] (ne : p≠q) (op : p≠2) (oq : q≠2) :
    ∑ x : ZMod (p*q), ‖((jacobi (p*q) x+jacobi (p*q) (x-1) : ℤ):ℂ)‖^2 =
      2*((p:ℝ)-1)*(q-1)+2 := by
  let J := jacobi (p*q)
  have zero : ∑ x, J x*J x = ((p:ℤ)-1)*(q-1) := by
    simpa [J] using integer_correlation ne op oq (0 : ZMod (p*q))
  have one : ∑ x, J (x+1)*J x = 1 := by
    have big : 1<p*q := by have := hp.out.one_lt; have := hq.out.one_lt; nlinarith
    simpa [J, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt big,
      hp.out.not_dvd_one,hq.out.not_dvd_one] using integer_correlation ne op oq (1 : ZMod (p*q))
  have trans (F : ZMod (p*q) → ℤ) : (∑ x, F (x-1)) = ∑ x, F x :=
    (Equiv.subRight 1).sum_comp F
  have cross : ∑ x, J x*J (x-1) = 1 := by
    simpa using (trans (fun x => J (x+1)*J x)).trans one
  have shifted := (trans (fun x => J x*J x)).trans zero
  have energy : ∑ x, (J x+J (x-1))^2 = 2*((p:ℤ)-1)*(q-1)+2 := by
    simp_rw [show ∀ (a b:ℤ), (a+b)^2=a*a+2*(a*b)+b*b by intros; ring]
    rw [sum_add_distrib,sum_add_distrib,←mul_sum,zero,cross,shifted]
    ring
  have cast (z : ℤ) : ‖(z:ℂ)‖^2 = ((z^2:ℤ):ℝ) := by
    rw [← norm_pow, ← Int.cast_pow, Complex.norm_intCast, Int.cast_pow]
    exact abs_of_nonneg (sq_nonneg _)
  simp_rw [cast]
  exact_mod_cast energy

/-- Every retained complex frequency counts once. The strict half-unit error
is required at every residue. A cyclic prefix is identified by its increments. -/
theorem rounding_budget [NeZero (p*q)] (ne : p≠q) (op : p≠2) (oq : q≠2)
    (S P : ZMod (p*q) → ℂ) (A : Finset (ZMod (p*q)))
    (increment : ∀ x, S x-S (x-1)=jacobi (p*q) x)
    (support : ∀ k∉A, ZMod.dft P k=0)
    (rounds : ∀ x, ‖S x-P x‖ < 1/2) :
    (p:ℤ)*q-2*p-2*q+4 < 4*A.card := by
  let J (x : ZMod (p*q)) : ℂ := jacobi (p*q) x
  let W := J + (fun x => J (x-1))
  let V := P - (fun x => P (x-2))
  have spectrum (k) : ‖ZMod.dft W k‖^2 ≤ 4*((p:ℝ)*q) := by
    have bound := spectral_jacobi ne op oq k
    have tri : ‖ZMod.dft W k‖ ≤ 2*‖ZMod.dft J k‖ := by
      simp only [W,map_add,Pi.add_apply,PrimeFactors.DivisorWindowSignal.translate]
      calc
        _ ≤ ‖ZMod.dft J k‖+‖ZMod.stdAddChar (-(1*k))*ZMod.dft J k‖ := norm_add_le ..
        _ = _ := by simp [norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,two_mul]
    have sqle := pow_le_pow_left₀ (norm_nonneg _) tri 2
    change ‖ZMod.dft J k‖^2 ≤ _ at bound
    nlinarith only [sqle,bound]
  have clean (k) (absent : k∉A) : ZMod.dft V k = 0 := by
    simp [V,map_sub,PrimeFactors.DivisorWindowSignal.translate,support k absent]
  have small (x) : ‖W x-V x‖ < 1 := by
    have equal : W x - V x = (S x-P x)-(S (x-2)-P (x-2)) := by
      change (jacobi (p*q) x:ℂ) + jacobi (p*q) (x-1) - (P x - P (x-2)) = _
      rw [←increment,←increment, show x-1-1=x-2 by ring]
      ring
    rw [equal]
    have h := norm_sub_le (S x-P x) (S (x-2)-P (x-2))
    linarith only [h,rounds x,rounds (x-2)]
  have eb := supported_energy W V A _ spectrum clean small
  have en : ∑ x, ‖W x‖^2 = 2*((p:ℝ)-1)*(q-1)+2 := by
    simpa only [W,J,Pi.add_apply,Int.cast_add] using window_energy ne op oq
  rw [en] at eb
  push_cast at eb
  have pos : 0<(p:ℝ)*q := by exact_mod_cast Nat.mul_pos hp.out.pos hq.out.pos
  have h : (p:ℝ)*q-2*p-2*q+4 < 4*A.card := by
    apply (lt_of_mul_lt_mul_left (a:=(p:ℝ)*q) (by nlinarith only [eb]) pos.le)
  exact_mod_cast h


/-- Ordinary integer prefix through the canonical representative (both
endpoints included), embedded in the complex numbers for the comparison. -/
noncomputable def ordinary (N : ℕ) (x : ZMod N) : ℂ :=
  JacobiProgressionWeights.prefixSum N (x.val+1)

private theorem ordinary_increment [NeZero (p*q)] (ne : p≠q) (op : p≠2) (oq : q≠2)
    (x : ZMod (p*q)) : ordinary (p*q) x-ordinary (p*q) (x-1)=jacobi (p*q) x := by
  have big : 1<p*q := hp.out.one_lt.trans_le (Nat.le_mul_of_pos_right p hq.out.pos)
  have one : (1 : ZMod (p*q)).val=1 := by rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt big]
  by_cases zero : x=0
  · subst x
    have sf := (Nat.squarefree_mul ((Nat.coprime_primes hp.out hq.out).mpr ne)).mpr
      ⟨hp.out.squarefree,hq.out.squarefree⟩
    have ns : ¬IsSquare (p*q) := by
      rintro ⟨r,eq⟩
      have unit := Nat.isUnit_iff.mp (sf r ⟨1,by simp [eq]⟩)
      rw [unit] at eq
      omega
    have h := NegativeEightTamePair.progression_zero_of_coprime
      (n:=p*q) (U:=1) (by simp) ((hp.out.odd_of_ne_two op).mul (hq.out.odd_of_ne_two oq)) ns 0
    have all : JacobiProgressionWeights.prefixSum (p*q) (p*q)=0 := by
      simpa [JacobiProgressionWeights.prefixSum] using h
    have nz : (1 : ZMod (p*q))≠0 := by
      intro z
      have := congrArg ZMod.val z
      simp [one] at this
    have last : ((0 : ZMod (p*q))-1).val+1=p*q := by
      rw [zero_sub,ZMod.neg_val,if_neg nz,one]
      omega
    unfold ordinary
    rw [last,all]
    simp [JacobiProgressionWeights.prefixSum,jacobi]
  · have nz : 0<x.val := Nat.pos_of_ne_zero (fun eq => zero ((ZMod.val_eq_zero x).mp eq))
    have prev : (x-1).val+1=x.val := by
      rw [ZMod.val_sub (by simpa [one] using nz),one]
      omega
    simp [ordinary,prev,JacobiProgressionWeights.prefixSum,sum_range_succ,jacobi]

/-- For primes of size at least 20, even one fifth of the full frequency grid
cannot uniformly supply every exact signed prefix by half-unit rounding. -/
theorem ordinary_one_fifth [NeZero (p*q)] (ne : p≠q) (largeP : 20≤p) (largeQ : 20≤q)
    (P : ZMod (p*q) → ℂ) (A : Finset (ZMod (p*q)))
    (support : ∀ k∉A, ZMod.dft P k=0)
    (rounds : ∀ x, ‖ordinary (p*q) x-P x‖ < 1/2) : p*q < 5*A.card := by
  have bound := rounding_budget ne (by omega) (by omega) _ P A
    (ordinary_increment ne (by omega) (by omega)) support rounds
  have a : 20≤(p:ℤ) := by exact_mod_cast largeP
  have b : 20≤(q:ℤ) := by exact_mod_cast largeQ
  have h : (p:ℤ)*q < 5*A.card := by
    nlinarith only [bound, mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b), a, b]
  exact_mod_cast h

end PrimeFactors.JacobiPrefixFourierBudget
