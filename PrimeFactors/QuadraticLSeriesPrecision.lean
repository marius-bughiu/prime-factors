import PrimeFactors.QuadraticEulerPrefixPopulation
import PrimeFactors.SmoothedClassNumberTail
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Data.Nat.Factorization.Induction

/-! # Uniform indistinguishability of quadratic L-series in a right half-plane

A common prefix of Euler factors fixes every coefficient through the cutoff.
A telescoping bound then controls the entire complex Dirichlet series, even
when the imaginary part and the choice between discriminants vary. -/

namespace PrimeFactors.QuadraticLSeriesPrecision

set_option exponentiation.threshold 4096
set_option maxRecDepth 4096

open Finset Filter
open scoped Topology
open QuadraticEulerPrefixPopulation
open private PrimeFactors.SmoothedClassNumberTail.character_bound from PrimeFactors.SmoothedClassNumberTail

noncomputable section

noncomputable def sites (B : ℕ) : Finset ℕ := (range (B+1)).filter fun l => l.Prime ∧ Odd l

noncomputable def coeff (N : ℕ) (eight : Bool) (n : ℕ) : ℂ := SmoothedClassNumberTail.character N eight n

private theorem bounded (N : ℕ) (eight : Bool) (n : ℕ) : ‖coeff N eight n‖≤1 := by
  simpa [coeff,Real.norm_eq_abs] using PrimeFactors.SmoothedClassNumberTail.character_bound N eight n

private theorem same_symbol {B N : ℕ} (localValues : ∀ l∈sites B, jacobiSym N l=1)
    (n : ℕ) (odd : Odd n) (small : n≤B) : jacobiSym N n=1 := by
  revert odd small
  refine Nat.prime_composite_induction (P:=fun n => Odd n → n≤B → jacobiSym N n=1) ?_ ?_ ?_ ?_ n
  · simp
  · simp
  · intro l lp lo lh
    exact localValues l (mem_filter.mpr ⟨mem_range.mpr (by omega),lp,lo⟩)
  · intro a ab ia b bb ib odd small
    obtain ⟨ao,bo⟩ := Nat.odd_mul.mp odd
    have al := Nat.le_mul_of_pos_right a (by omega : 0<b)
    have bl := Nat.le_mul_of_pos_left b (by omega : 0<a)
    rw [jacobiSym.mul_right' _ (by omega) (by omega),ia ao (al.trans small),ib bo (bl.trans small),one_mul]

private theorem even_sign {n : ℕ} (eight : Bool) (even : Even n) :
    SmoothedClassNumberTail.sign eight n=0 := by
  have parity := Nat.even_iff.mp even
  cases eight <;> simp only [SmoothedClassNumberTail.sign, Bool.false_eq_true, if_false, if_true,
    ZMod.χ₄_nat_eq_if_mod_four, ZMod.χ₈'_nat_eq_if_mod_eight] <;> split_ifs <;> norm_cast

theorem coefficient_prefix {B a N : ℕ} (ha : a=1 ∨ a=3 ∨ a=5 ∨ a=7)
    (member : N∈matchingProducts (sites B) a) (eight : Bool) {n : ℕ} (small : n≤B) :
    coeff N eight n=coeff 1 eight n := by
  have obs := readings (fun l h => (mem_filter.mp h).2.1) ha member
  by_cases odd : Odd n
  · have h := same_symbol (fun l hl => (obs.2.2.2.2 l hl).1) n odd small
    have mod4 : N%4=1 := by have := obs.1; omega
    have sym := jacobiSym.quadratic_reciprocity_one_mod_four' odd mod4
    simp [coeff,SmoothedClassNumberTail.character,sym,h]
  · simp [coeff,SmoothedClassNumberTail.character,even_sign eight (Nat.not_odd_iff_even.mp odd)]

private theorem periodic {N u v : ℕ} (b : Bool) (eq : u≡v [MOD 8*N]) :
    coeff N b u=coeff N b v := by
  have j := jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr (eq.of_dvd (dvd_mul_left N 8)))
  have e8 := (ZMod.natCast_eq_natCast_iff u v 8).mpr (eq.of_dvd (dvd_mul_right 8 N))
  have e4 := (ZMod.natCast_eq_natCast_iff u v 4).mpr (eq.of_dvd ((by decide : 4∣8).trans (dvd_mul_right 8 N)))
  cases b <;> simp only [coeff,SmoothedClassNumberTail.character,SmoothedClassNumberTail.sign,
    Bool.false_eq_true,if_false,if_true,j,e8,e4]

private theorem coeff_mul (N : ℕ) (b : Bool) (u v : ℕ) :
    coeff N b (u*v)=coeff N b u * coeff N b v := by
  cases b <;>
    simp only [coeff,SmoothedClassNumberTail.character,SmoothedClassNumberTail.sign, Bool.false_eq_true,
      if_false,if_true,Nat.cast_mul,jacobiSym.mul_left,map_mul,Int.cast_mul,Complex.ofReal_mul] <;> ring

/-- The two coefficient sequences give genuine Dirichlet characters at the
common level 8N. The conductor-four branch is viewed at this larger level. -/
noncomputable def dirichlet (N : ℕ) [NeZero N] (b : Bool) : DirichletCharacter ℂ (8*N) where
  toFun x := coeff N b x.val
  map_one' := by
    have base := periodic (N:=N) b (Nat.mod_modEq 1 (8*N))
    rw [show (1:ZMod (8*N)).val=1%(8*N) by simpa using (ZMod.val_natCast (8*N) 1),base]
    cases b <;> simp only [coeff,SmoothedClassNumberTail.character,SmoothedClassNumberTail.sign,
      Bool.false_eq_true,if_false,if_true,Nat.cast_one,jacobiSym.one_left,map_one,
      Int.cast_one,mul_one,Complex.ofReal_one]
  map_mul' u v := by
    rw [ZMod.val_mul,periodic b (Nat.mod_modEq _ _),coeff_mul]
  map_nonunit' x hx := by
    have bad : ¬x.val.Coprime (8*N) := fun h => hx (by
      simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime x.val (8*N)).mpr h)
    by_cases odd : Odd x.val
    · have jac : jacobiSym x.val N=0 := by
        apply jacobiSym.eq_zero_iff_not_coprime.mpr
        intro eq
        have cop : x.val.Coprime N := by simpa only [Int.gcd_eq_natAbs,Int.natAbs_natCast] using eq
        exact bad (Nat.coprime_mul_iff_right.mpr ⟨odd.coprime_two_right.pow_right 3,cop⟩)
      unfold coeff SmoothedClassNumberTail.character
      rw [jac]
      simp only [Int.cast_zero,zero_mul,Complex.ofReal_zero]
    · simp only [coeff,SmoothedClassNumberTail.character,even_sign b (Nat.not_odd_iff_even.mp odd),
        mul_zero,Complex.ofReal_zero]

theorem dirichlet_coeff (N : ℕ) [NeZero N] (b : Bool) (n : ℕ) :
    dirichlet N b n=coeff N b n := by
  change coeff N b (n:ZMod (8*N)).val=_
  rw [ZMod.val_natCast]
  exact periodic b (Nat.mod_modEq ..)

theorem actual_function (N : ℕ) [NeZero N] (b : Bool) {s : ℂ} (right : 1<s.re) :
    (dirichlet N b).LFunction s=LSeries (coeff N b) s := by
  rw [DirichletCharacter.LFunction_eq_LSeries _ right]
  exact congrArg (fun f => LSeries f s) (funext fun n => dirichlet_coeff N b n)

private theorem telescope {x : ℝ} (pos : 0<x) {k : ℕ} (kp : 0<k) :
    (k:ℝ)/(x+1)^(k+1) ≤ 1/x^k - 1/(x+1)^k := by
  have inv : 0≤1/x := by positivity
  have bern := one_add_mul_le_pow (show (-2:ℝ)≤1/x by linarith) k
  rw [show 1+1/x=(x+1)/x by field_simp,div_pow] at bern
  have rhs : (1+(k:ℝ)*(1/x))*x^k≤(x+1)^k := (le_div_iff₀ (by positivity)).mp bern
  have bound : (k:ℝ)/(x+1)≤(k:ℝ)/x := by gcongr; linarith
  have aux : (1+(k:ℝ)/(x+1))*x^k ≤ (x+1)^k := by
    refine le_trans ?_ rhs
    gcongr
    simpa [div_eq_mul_inv] using bound
  have diff : (k:ℝ)/(x+1) ≤ (x+1)^k/x^k-1 := by
    linarith only [(le_div_iff₀ (by positivity : 0<x^k)).mpr aux]
  calc (k:ℝ)/(x+1)^(k+1) = ((k:ℝ)/(x+1))/(x+1)^k := by
         rw [pow_succ,mul_comm ((x+1)^k),div_mul_eq_div_div]
       _ ≤ ((x+1)^k/x^k-1)/(x+1)^k := by gcongr
       _ = _ := by field_simp [pos.ne', show x+1≠0 by positivity]

/-- A common prefix of two bounded coefficient sequences forces a uniform
bound throughout the half-plane, with no constraint on the imaginary part. -/
theorem tail {f g : ℕ → ℂ} {s : ℂ} {B k : ℕ} (bp : 0<B) (kp : 0<k)
    (right : (k:ℝ)+1≤s.re) (fb : ∀ n, ‖f n‖≤1) (gb : ∀ n, ‖g n‖≤1)
    (agree : ∀ n≤B, f n=g n) :
    ‖LSeries f s - LSeries g s‖ ≤ 2 / ((k:ℝ)*(B:ℝ)^k) := by
  let h (n : ℕ) := LSeries.term f s n - LSeries.term g s n
  have kpos : 0<(k:ℝ) := by exact_mod_cast kp
  have zero : ∑ n∈range (B+1), h n = 0 := by
    apply sum_eq_zero
    intro n hn
    have eq := agree n (by have := mem_range.mp hn; omega)
    simp [h,LSeries.term,eq]
  have coeffBound (f : ℕ → ℂ) (bound : ∀ n, ‖f n‖≤1) (n : ℕ) (np : 0<n) :
      ‖LSeries.term f s n‖ ≤ 1/(n:ℝ)^(k+1) := by
    rw [LSeries.norm_term_eq,if_neg np.ne']
    have pow : (n:ℝ)^(k+1) ≤ (n:ℝ)^s.re := by
      rw [←Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast np)
      simpa using right
    gcongr
    exact bound n
  have finite_bound (j : ℕ) :
      ‖∑ n∈range (B+1+j), h n‖ ≤ (2/(k:ℝ)) * (1/(B:ℝ)^k - 1/((B+j:ℕ):ℝ)^k) := by
    induction j with
    | zero => simp [zero]
    | succ j ih =>
      let n := B+1+j
      have np : 0<n := by dsimp [n]; omega
      have point := (norm_sub_le (LSeries.term f s n) (LSeries.term g s n)).trans
        (add_le_add (coeffBound f fb n np) (coeffBound g gb n np))
      have xp : 0<((B+j:ℕ):ℝ) := by positivity
      have telesc := telescope xp kp
      have cast : (n:ℝ)=((B+j:ℕ):ℝ)+1 := by dsimp [n]; push_cast; ring
      have u := mul_le_mul_of_nonneg_left telesc (show 0≤2/(k:ℝ) by positivity)
      rw [show (2/(k:ℝ))*((k:ℝ)/(((B+j:ℕ):ℝ)+1)^(k+1)) = 2/(((B+j:ℕ):ℝ)+1)^(k+1) by field_simp] at u
      rw [show B+1+(j+1)=(B+1+j)+1 by omega,sum_range_succ]
      calc _ ≤ _ := norm_add_le _ _
           _ ≤ _ := add_le_add ih (show ‖h n‖ ≤ _ from point)
           _ ≤ _ := by
             rw [cast]
             push_cast at u ⊢
             rw [←add_assoc (B:ℝ) (j:ℝ) 1]
             rw [←add_div (1:ℝ) 1,show (1:ℝ)+1=2 by norm_num]
             exact (add_le_add_left u _).trans_eq (by ring)
  have conv {f : ℕ → ℂ} (bound : ∀ n, ‖f n‖≤1) :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => bound n) (by linarith : 1<s.re)
  have lim := ((conv fb).hasSum.sub (conv gb).hasSum).tendsto_sum_nat.norm
  apply le_of_tendsto lim
  filter_upwards [eventually_ge_atTop (B+1)] with M hm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  refine (finite_bound j).trans ?_
  rw [div_mul_eq_div_div,div_eq_mul_one_div (2 / (k:ℝ)) ((B:ℝ)^k)]
  have nonneg : 0≤1/((B+j:ℕ):ℝ)^k := by positivity
  gcongr
  exact sub_le_self _ nonneg

/-- The very same products simultaneously approximate both analytic functions
throughout the half-plane. The common functions are the conductor-four and
conductor-eight series obtained at N=1. -/
theorem same_functions (bm : PrimeResidueRealization.BMOR) {B a : ℕ}
    (ha : a=1 ∨ a=3 ∨ a=5 ∨ a=7) (bp : 0<B) (budget : (sites B).card≤995) :
    2^(1994-(sites B).card)<(matchingProducts (sites B) a).card ∧
      ∀ N∈matchingProducts (sites B) a, ∀ eight : Bool, ∀ k : ℕ, 0<k → ∀ s : ℂ,
        (k:ℝ)+1≤s.re →
          ‖LSeries (coeff N eight) s-LSeries (coeff 1 eight) s‖ ≤ 2/((k:ℝ)*(B:ℝ)^k) :=
  ⟨fixed_list_count bm ha budget, fun _ mem eight _ kp _ re =>
    tail bp kp re (bounded _ _) (bounded _ _) (fun _ hn => coefficient_prefix ha mem eight hn)⟩

/-- Twenty blocks modulo 210 give a small reproducible upper bound on
the number of sites, without enumerating the primes through 4096. -/
theorem tested_sites : (sites 4096).card≤964 := by
  let units := (range 210).filter fun r => Nat.Coprime 210 r
  let other := (sites 4096).filter fun p => ¬p∣210
  have cover : sites 4096 ⊆ (210:ℕ).primeFactors ∪ other := by
    intro p hp
    by_cases div : p∣210
    · exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2.1,div,by decide⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,div⟩)
  have size : other.card ≤ ((range 20) ×ˢ units).card := by
    apply card_le_card_of_injOn (fun p : ℕ => (p/210,p%210))
    · intro p hp
      obtain ⟨site,div⟩ := mem_filter.mp hp
      obtain ⟨top,prime,_⟩ := mem_filter.mp site
      have bound := mem_range.mp top
      have cop := (prime.coprime_iff_not_dvd.mpr div).symm
      refine mem_product.mpr ⟨mem_range.mpr (by omega),
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩⟩
      show Nat.gcd 210 (p%210)=1
      rw [Nat.gcd_comm,←Nat.gcd_rec]
      exact cop
    · intro x _ y _ eq
      have a := congrArg Prod.fst eq
      have b := congrArg Prod.snd eq
      dsimp at a b
      omega
  have us : units.card=48 := by decide +kernel
  have ps : (210:ℕ).primeFactors.card=4 := by
    rw [show (210:ℕ)=2*3*5*7 by decide,Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),Nat.primeFactors_mul (by decide) (by decide),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors,
      (by decide : Nat.Prime 5).primeFactors, (by decide : Nat.Prime 7).primeFactors]
    decide
  rw [card_product,card_range,us] at size
  have ub := (card_le_card cover).trans (card_union_le ..)
  omega

/-- Concrete uniform precision. Each family has over 2^1030 products, including
families with opposite supplementary-square answers. The stated radius is
an absolute error for each complete complex L-value. -/
theorem precision_example (bm : PrimeResidueRealization.BMOR) {a B : ℕ}
    (ha : a=1 ∨ a=3 ∨ a=5 ∨ a=7) (cutoff : 4096≤B) (cap : (sites B).card≤964) :
    2^1030<(matchingProducts (sites B) a).card ∧
      ∀ N∈matchingProducts (sites B) a, ∀ eight : Bool, ∀ s : ℂ,
        8≤s.re → ‖LSeries (coeff N eight) s-LSeries (coeff 1 eight) s‖ < 1/(2:ℝ)^85 := by
  have h := same_functions bm ha (by omega : 0<B) (cap.trans (by decide))
  refine ⟨lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : 1030≤1994-(sites B).card)) h.1,?_⟩
  intro N mem eight s re
  have hr : (7:ℝ)+1≤s.re := by norm_num; exact re
  have bound := tail (f:=coeff N eight) (g:=coeff 1 eight) (B:=B) (k:=7) (s:=s)
    (by omega) (by decide) hr (bounded _ _) (bounded _ _)
    (fun _ small => coefficient_prefix ha mem eight small)
  refine lt_of_le_of_lt bound (lt_of_le_of_lt ?_ (show 2/((7:ℝ)*4096^7)<1/2^85 by norm_num))
  gcongr
  exact_mod_cast cutoff

end
end PrimeFactors.QuadraticLSeriesPrecision
