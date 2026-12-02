import PrimeFactors.SquareScaleHarmonicBound
import PrimeFactors.SmoothSignedPairs
import PrimeFactors.WeakPhase

/-! # Elementary divisor-weighted reciprocal-square tails -/

namespace PrimeFactors.DivisorWeightedTail
open Finset
open private PrimeFactors.SquareScaleHarmonicBound.power_harmonic from PrimeFactors.SquareScaleHarmonicBound

/-- Summing the divisor counts up to 2^b costs at most (b+1)2^b. -/
theorem head (b : ℕ) : (∑d∈Icc 1 (2^b),d.divisors.card)≤(b+1)*2^b := by
  have bound:=SmoothSignedPairs.divisor_sum (2^b)
  have cap := PrimeFactors.SquareScaleHarmonicBound.power_harmonic b
  have rational : harmonic (2^b)≤(b:ℚ)+1 := by exact_mod_cast cap.trans_eq (add_comm ..)
  have upper:=bound.trans (mul_le_mul_of_nonneg_left rational (by positivity))
  rw [mul_comm] at upper
  exact_mod_cast upper

private theorem inv_tail {a : ℕ} (ap : 0<a) (X : ℕ) :
    (∑b∈Ioc a X,(1:ℝ)/(b:ℝ)^2)≤1/a := by
  have eq : Ioc a X=Ico (a+1) (X+1) := by ext b; simp; omega
  rw [eq,sum_Ico_eq_sum_range]
  have bound:=weakPhase_square_tail ap ((X+1)-(a+1))
  have rest : 0≤1/((a:ℝ)+((X+1)-(a+1):ℕ)) := by positivity
  apply le_trans _ (bound.trans (sub_le_self _ rest))
  apply le_of_eq; apply sum_congr rfl; intro i _; push_cast; ring

private theorem inv_all {X : ℕ} (xp : 0<X) : (∑b∈Ioc 0 X,(1:ℝ)/(b:ℝ)^2) ≤ 2 := by
  rw [←sum_Ioc_consecutive _ (by decide : 0≤1) xp]
  have h:=inv_tail (a:=1) (by decide) X
  norm_num at h ⊢
  linarith

/-- The first coordinate of each ordered factorization indexes a row of the
bounding square. Dropping only the upper bound on the product grows the sum. -/
private theorem rectangle (T X : ℕ) :
    (∑d∈Ioc T X,(d.divisors.card:ℝ)/(d:ℝ)^2)≤
    ∑ a∈Ioc 0 X, (1/(a:ℝ)^2)*(∑ b∈Ioc (T/a) X,(1:ℝ)/(b:ℝ)^2) := by
  let I:=Ioc 0 X
  let A:=Ioc T X
  let f (z : ℕ×ℕ) : ℝ := if T<z.1*z.2 then 1/(z.1:ℝ)^2*(1/(z.2:ℝ)^2) else 0
  have dis : Set.PairwiseDisjoint (A : Set ℕ) Nat.divisorsAntidiagonal := by
    intro x _ y _ ne; apply disjoint_left.mpr
    intro z hx hy
    exact ne ((Nat.mem_divisorsAntidiagonal.mp hx).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hy).1)
  have sub : A.biUnion Nat.divisorsAntidiagonal ⊆ I ×ˢ I := by
    intro z hz
    obtain ⟨d,hd,hz⟩:=mem_biUnion.mp hz
    have left:=Nat.fst_mem_divisors_of_mem_antidiagonal hz
    have right:=Nat.snd_mem_divisors_of_mem_antidiagonal hz
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors left,(Nat.divisor_le left).trans (mem_Ioc.mp hd).2⟩,
      mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors right,(Nat.divisor_le right).trans (mem_Ioc.mp hd).2⟩⟩
  have localW (d : ℕ) (hd : d∈A) :
      (d.divisors.card:ℝ)/(d:ℝ)^2=∑ z∈d.divisorsAntidiagonal,f z := by
    have card : d.divisorsAntidiagonal.card=d.divisors.card := by rw [←Nat.map_div_right_divisors,card_map]
    rw [←card,div_eq_mul_inv,←nsmul_eq_mul,←sum_const]
    apply sum_congr rfl; intro z hz
    have product:=(Nat.mem_divisorsAntidiagonal.mp hz).1
    dsimp [f]; rw [product,if_pos (mem_Ioc.mp hd).1,←product,Nat.cast_mul,mul_pow,mul_inv]
    ring
  calc _ = ∑ z∈A.biUnion Nat.divisorsAntidiagonal,f z := by rw [sum_biUnion dis]; exact sum_congr rfl localW
       _ ≤ ∑ z∈I×ˢ I,f z := sum_le_sum_of_subset_of_nonneg sub (fun z _ _=>by dsimp [f]; split <;> positivity)
       _ = _ := by
         rw [sum_product]; apply sum_congr rfl; intro a ha
         have ap:=(mem_Ioc.mp ha).1
         have filt : I.filter (fun b=>T<a*b)=Ioc (T/a) X := by
           ext b; simp only [I,mem_filter,mem_Ioc]
           rw [Nat.div_lt_iff_lt_mul ap,Nat.mul_comm b a]; by_cases zero : b=0; · simp [zero]
           · omega
         rw [←filt,sum_filter,mul_sum]
         apply sum_congr rfl; intro b _
         by_cases test : T<a*b <;> simp [f,test]

private theorem low_row {a T X : ℕ} (ap : 0<a) (le : a≤T) :
    (1/(a:ℝ)^2)*(∑b∈Ioc (T/a) X,(1:ℝ)/(b:ℝ)^2)≤(1/a+2/T)/T := by
  let q:=T/a
  have qp : 0<q := Nat.div_pos le ap
  have tp := ap.trans_le le
  have lin : T<(q+1)*a := by simpa [q,Nat.mul_comm] using Nat.lt_mul_div_succ T ap
  have half : T≤2*q*a := by
    have h:=Nat.mul_le_mul_right a (show q+1≤2*q by omega); omega
  have first := mul_le_mul_of_nonneg_left (inv_tail qp X) (by positivity : 0≤(1:ℝ)/a^2)
  apply first.trans
  have ar : 0<(a:ℝ) := by exact_mod_cast ap
  have tr : 0<(T:ℝ) := by exact_mod_cast tp
  have qr : 0<(q:ℝ) := by exact_mod_cast qp
  have lin' : (T:ℝ)<(q+1)*a := by exact_mod_cast lin
  have half' : (T:ℝ)≤2*q*a := by exact_mod_cast half
  calc _ = 1/((a:ℝ)*a*q) := by ring
       _ ≤ ((q:ℝ)+1)/(a*q*T) := by
             apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
             have h:=mul_le_mul_of_nonneg_left lin'.le (mul_pos ar qr).le
             nlinarith only [h]
       _ = (1/a + 1/((a:ℝ)*q))/T := by field_simp
       _ ≤ _ := by
             apply div_le_div_of_nonneg_right _ tr.le
             apply add_le_add_left
             apply (div_le_div_iff₀ (mul_pos ar qr) tr).mpr
             linarith only [half']

/-- For every positive integer T, any finite tail is at most (H_T+4)/T.
The upper endpoint can grow independently of T. -/
theorem reciprocal {T X : ℕ} (tp : 0<T) (le : T≤X) :
    (∑d∈Ioc T X,(d.divisors.card:ℝ)/(d:ℝ)^2)≤((harmonic T:ℝ)+4)/T := by
  apply (rectangle T X).trans
  rw [←sum_Ioc_consecutive _ (Nat.zero_le T) le]
  have tr : 0<(T:ℝ) := by exact_mod_cast tp
  have head' : (∑a∈Ioc 0 T, (1/(a:ℝ)+2/T)/T)=((harmonic T:ℝ)+2)/T := by
    rw [←sum_div,sum_add_distrib,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
    have hi : ∑a∈Ioc 0 T,1/(a:ℝ)=(harmonic T:ℝ) := by
      have eq : Ioc 0 T=Icc 1 T := by ext a; simp; omega
      rw [eq,harmonic_eq_sum_Icc]; push_cast; simp
    rw [hi]; field_simp
  have left := sum_le_sum (s:=Ioc 0 T) (fun a ha=>low_row (X:=X) (mem_Ioc.mp ha).1 (mem_Ioc.mp ha).2)
  rw [head'] at left
  have right : (∑a∈Ioc T X, ((1:ℝ)/(a:ℝ)^2)*(∑b∈Ioc (T/a) X,(1:ℝ)/(b:ℝ)^2))≤(2:ℝ)/T := by
    calc _ ≤ ∑a∈Ioc T X, 2*((1:ℝ)/a^2) := by
                apply sum_le_sum; intro a ha
                rw [Nat.div_eq_of_lt (mem_Ioc.mp ha).1,mul_comm (2:ℝ)]
                exact mul_le_mul_of_nonneg_left (inv_all (tp.trans_le le)) (by positivity)
         _ = 2*(∑a∈Ioc T X,(1:ℝ)/a^2) := by rw [←mul_sum]
         _ ≤ _ := by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (inv_tail tp X) (by norm_num : (0:ℝ)≤2)
  exact (add_le_add left right).trans_eq (by ring)

/-- Dyadic head and weighted floor-square tail combine with only logarithmic
loss. The coefficient b+5 also works at b=0. -/
theorem floor_square_sharp (b U : ℕ) :
    2^b*(∑i∈range U,(2^b+i+1).divisors.card*(U/(2^b+i+1))^2)≤(b+5)*U^2 := by
  let T:=2^b
  have tp : 0<T := by positivity
  have h:=reciprocal (X:=T+U) tp (by omega)
  have reindex : Ioc T (T+U)=Ico (T+1) ((T+1)+U) := by ext i; simp; omega
  rw [reindex,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left] at h
  have cap : ((harmonic T:ℚ):ℝ)≤1+b:=PrimeFactors.SquareScaleHarmonicBound.power_harmonic b
  have cost : ((∑i∈range U,(T+i+1).divisors.card*(U/(T+i+1))^2:ℕ):ℝ)≤
      (U:ℝ)^2*((harmonic T:ℝ)+4)/T := by
    push_cast
    calc _ ≤ (U:ℝ)^2*(∑i∈range U, ((T+1+i).divisors.card:ℝ)/(T+1+i:ℕ)^2) := by
               rw [mul_sum]; apply sum_le_sum; intro i _
               have e : T+i+1=T+1+i := by omega
               rw [e]
               have round := Nat.cast_div_le (α:=ℝ) (m:=U) (n:=T+1+i)
               have sq:=pow_le_pow_left₀ (by positivity) round 2
               have mul:=mul_le_mul_of_nonneg_left sq (by positivity : 0≤((T+1+i).divisors.card:ℝ))
               push_cast at mul ⊢
               exact mul.trans_eq (by rw [div_pow]; ring)
         _ ≤ _ := by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left h (sq_nonneg (U:ℝ))
  have out := (le_div_iff₀ (by exact_mod_cast tp : 0<(T:ℝ))).mp cost
  have scaled := mul_le_mul_of_nonneg_left (add_le_add_right cap 4) (sq_nonneg (U:ℝ))
  have both := out.trans scaled
  have final : (T:ℝ)*(∑i∈range U,(T+i+1).divisors.card*(U/(T+i+1))^2:ℕ)≤(b+5:ℕ)*(U:ℝ)^2 := by
    push_cast at both ⊢; linarith only [both]
  exact_mod_cast final

theorem floor_square (b U : ℕ) :
    2^b*(∑i∈range U,(2^b+i+1).divisors.card*(U/(2^b+i+1))^2)≤(4*b+12)*U^2 :=
  (floor_square_sharp b U).trans (Nat.mul_le_mul_right _ (by omega))

end PrimeFactors.DivisorWeightedTail
