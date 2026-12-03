import PrimeFactors.CubicHasseGeneralPeak

/-! A finite window of product-index translated coefficients for two odd
primes congruent to one modulo a supplied m ≥ 2. A zero local polynomial
has degree bottom, distinguished from the degree of a nonzero constant. -/
noncomputable section
namespace PrimeFactors.ResidueAlignedDegreeMeasurement
open Polynomial Finset Function
open CubicHasseSeparation (reduction)
open scoped Polynomial Classical
open private extract from PrimeFactors.TranslatedHasse
open private orders polynomial_peak from PrimeFactors.CubicHasseGeneralPeak

/-- Literal coefficient of the translated power, defined from m and N alone. -/
noncomputable def reading (m : ℕ) (F : ℤ[X]) (N : ℕ) (t : ℤ) : ℤ :=
  ((F.comp (X+C t))^((N-1)/m)).coeff (N-1)

def cutoff (m N : ℕ) := (2*N).sqrt/m

/-- All orders through the public cutoff use its consecutive translates. -/
noncomputable def measured (m : ℕ) (F : ℤ[X]) (N : ℕ) (s : ℤ) : WithBot ℕ :=
  (orders (l:=N) (reading m F N) s (cutoff m N)).sup (fun r=>(r:WithBot ℕ))

/-- The factor indexed by p is a scalar. The remaining polynomial has the
partner's index and lives in characteristic p. -/
noncomputable def localPoly (m : ℕ) (F : ℤ[X]) (p q : ℕ) : (ZMod p)[X] :=
  C (((reduction F p)^((p-1)/m)).coeff (p-1)) *
    hasseDeriv (q-1) ((reduction F p)^((q-1)/m))

theorem local_degree (m : ℕ) (F : ℤ[X]) (p q : ℕ) [Fact p.Prime] :
    (localPoly m F p q).degree = if ((reduction F p)^((p-1)/m)).coeff (p-1)=0
      then ⊥ else (hasseDeriv (q-1) ((reduction F p)^((q-1)/m))).degree := by
  unfold localPoly
  split_ifs with h
  · simp [h]
  · rw [degree_mul,degree_C h,zero_add]

private theorem index {p q h k m : ℕ} (hm : 0<m) (pa : p=m*h+1) (qa : q=m*k+1) :
    p*q-1=m*(h+p*k) ∧ (p*q-1)/m=h+p*k := by
  have pq : p*q=m*(h+p*k)+1 := calc
    p*q = m*(p*k)+p := by rw [qa];ring
    _ = m*(p*k)+(m*h+1) := congrArg (m*(p*k)+·) pa
    _ = _ := by ring
  have prod : p*q-1=m*(h+p*k) := by omega
  exact ⟨prod,by rw [prod,Nat.mul_div_cancel_left _ hm]⟩

private theorem power_bound {R : Type*} [CommRing R] {F : R[X]} {m : ℕ}
    (deg : F.natDegree≤m+1) (k : ℕ) : (F^k).natDegree≤(m+1)*k :=
  natDegree_pow_le.trans (by simpa only [Nat.mul_comm k] using Nat.mul_le_mul_right k deg)

private theorem evaluated {R : Type*} [CommRing R] (F : R[X]) (i h : ℕ) (c : R) :
    (hasseDeriv i (F^h)).eval c=((F.comp (X+C c))^h).coeff i := by
  rw [←taylor_coeff,taylor_apply,pow_comp]

/-- At the prime's own index, translation leaves the p−1 coefficient fixed. -/
theorem own_constant {p m h : ℕ} [pr : Fact p.Prime] (hm : 0<m) (pa : p=m*h+1)
    {F : (ZMod p)[X]} (deg : F.natDegree≤m+1) :
    hasseDeriv (m*h) (F^h)=C ((F^h).coeff (m*h)) := by
  ext j
  by_cases zero : j=0
  · subst j;simp [hasseDeriv_coeff]
  rw [coeff_C,if_neg zero,hasseDeriv_coeff]
  have bound:=power_bound deg h
  rw [Nat.add_mul,one_mul] at bound
  by_cases out : h<j
  · rw [coeff_eq_zero_of_natDegree_lt (show (F^h).natDegree<j+m*h by omega),mul_zero]
  have hp : h≤m*h := Nat.le_mul_of_pos_left h hm
  have div := pr.out.dvd_choose (a:=m*h) (b:=j+m*h) (by omega) (by omega) (by omega)
  rw [(ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr div,zero_mul]

private theorem field_product {p m h : ℕ} [Fact p.Prime] (hm : 2≤m) (po : Odd p)
    (pa : p=m*h+1) {F : (ZMod p)[X]} (deg : F.natDegree≤m+1) (k : ℕ) (c : ZMod p) :
    ((F.comp (X+C c))^(h+p*k)).coeff (m*(h+p*k)) =
      (F^h).coeff (m*h)*(hasseDeriv (m*k) (F^k)).eval c := by
  let G := F.comp (X+C c)
  have dn : G.natDegree≤m+1 := by
    have d : ((X+C c : (ZMod p)[X])).natDegree≤1 := by compute_degree
    exact natDegree_comp_le.trans (by simpa using Nat.mul_le_mul deg d)
  obtain ⟨u,hu⟩:=po
  have half : p=2*u+1 := by omega
  have product_eq : m*h=2*u := by omega
  have hsmall : h≤u := by have := Nat.mul_le_mul_right h hm;omega
  have low : (G^h).natDegree≤3*u := by
    have b:=power_bound dn h
    rw [Nat.add_mul,one_mul,product_eq] at b
    omega
  have atOwn : (G^h).coeff (2*u)=(F^h).coeff (m*h) := by
    rw [←product_eq]
    change ((F.comp (X+C c))^h).coeff (m*h)=_
    rw [←evaluated,own_constant (by omega) pa deg,eval_C]
  change (G^(h+p*k)).coeff (m*(h+p*k))=_
  rw [show m*(h+p*k)=2*u+p*(m*k) by rw [Nat.mul_add,product_eq];ring,
    pow_add,mul_comm p k,pow_mul,←ZMod.expand_card,extract half _ _ low,atOwn,evaluated]

/-- Actual reading after reduction at p. The degree bound is needed only for
the reduction, so an input with disappearing higher coefficients is allowed. -/
theorem local_read {m p q h k : ℕ} [Fact p.Prime] (hm : 2≤m) (po : Odd p)
    (pa : p=m*h+1) (qa : q=m*k+1) (F : ℤ[X]) (deg : (reduction F p).natDegree≤m+1)
    (t : ℤ) : (reading m F (p*q) t : ZMod p)=(localPoly m F p q).eval (t:ZMod p) := by
  have mpos : 0<m := by omega
  obtain ⟨prod,quot⟩:=index mpos pa qa
  have pidx : p-1=m*h := by omega
  have qidx : q-1=m*k := by omega
  unfold localPoly reading
  change Int.castRingHom (ZMod p) (((F.comp (X+C t))^((p*q-1)/m)).coeff (p*q-1)) = _
  rw [←coeff_map,Polynomial.map_pow,map_comp,Polynomial.map_add,map_X,map_C,quot,prod,
    eval_mul,eval_C,pidx,qidx,Nat.mul_div_cancel_left _ mpos,Nat.mul_div_cancel_left _ mpos]
  exact field_product hm po pa deg k _

private theorem bounds {m p q k : ℕ} [Fact p.Prime] (hm : 2≤m) (qa : q=m*k+1)
    (band : q<2*p) (F : ℤ[X]) (deg : (reduction F p).natDegree≤m+1) :
    (localPoly m F p q).natDegree<p ∧ (localPoly m F p q).natDegree≤cutoff m (p*q) := by
  have mpos : 0<m := by omega
  have qidx : q-1=m*k := by omega
  have degree : (localPoly m F p q).natDegree≤k := by
    unfold localPoly
    rw [qidx,Nat.mul_div_cancel_left _ mpos]
    apply (natDegree_C_mul_le _ _).trans
    have power:=power_bound deg k
    rw [Nat.add_mul,one_mul] at power
    exact (natDegree_hasseDeriv_le _ _).trans (by omega)
  have small : k<p := by have := Nat.mul_le_mul_right k hm;omega
  refine ⟨degree.trans_lt small,degree.trans ?_⟩
  apply (Nat.le_div_iff_mul_le mpos).mpr
  apply Nat.le_sqrt'.mpr
  have mk : k*m≤q := by rw [Nat.mul_comm];omega
  calc (k*m)^2 ≤ q^2 := Nat.pow_le_pow_left mk _
       _ ≤ 2*(p*q) := by nlinarith only [Nat.mul_le_mul_right q band.le]

/-- J+1 consecutive product-only readings determine exactly the larger
local degree, including bottom when both local words vanish identically. -/
theorem exact_peak {m p q h k : ℕ} [pr : Fact p.Prime] [qr : Fact q.Prime] (hm : 2≤m)
    (po : Odd p) (qo : Odd q) (pa : p=m*h+1) (qa : q=m*k+1) (ne : p≠q)
    (pq : p<2*q) (qp : q<2*p) (F : ℤ[X]) (dp : (reduction F p).natDegree≤m+1)
    (dq : (reduction F q).natDegree≤m+1) (s : ℤ) :
    measured m F (p*q) s=max (localPoly m F p q).degree (localPoly m F q p).degree := by
  let f:=reading m F (p*q)
  let J:=cutoff m (p*q)
  let crt:=ZMod.chineseRemainder ((Nat.coprime_primes pr.out qr.out).mpr ne)
  have atPrime (z : ℤ) : (z:ZMod (p*q))=0 ↔ (z:ZMod p)=0 ∧ (z:ZMod q)=0 := by
    rw [←crt.injective.eq_iff,map_intCast,map_zero,Prod.ext_iff];rfl
  have sets : orders (l:=p*q) f s J=orders (l:=p) f s J ∪ orders (l:=q) f s J := by
    ext r
    simp only [orders,mem_filter,mem_range,mem_union]
    have eq:=atPrime (((fwdDiff (1:ℤ))^[r] f s):ℤ)
    tauto
  have left:=bounds hm qa qp F dp
  have right:=bounds hm pa pq F dq
  rw [Nat.mul_comm q p] at right
  change (orders (l:=p*q) f s J).sup _=_
  rw [sets,sup_union]
  apply congrArg₂ max
  · exact polynomial_peak _ f (local_read hm po pa qa F dp) s J left.1 left.2
  · apply polynomial_peak _ f _ s J right.1 right.2
    simpa only [f,Nat.mul_comm q p] using local_read hm qo qa pa F dq

end PrimeFactors.ResidueAlignedDegreeMeasurement
