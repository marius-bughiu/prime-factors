import PrimeFactors.TranslatedHasse

/-! A central coefficient at odd squarefree index, for every translated
cubic. The prime's own contribution is its Hasse invariant; the partner
coefficient is evaluated modulo the other prime. -/
noncomputable section
namespace PrimeFactors.CubicHasseCoefficient

open Polynomial
open scoped Polynomial
open private extract product_half from PrimeFactors.TranslatedHasse
variable {R : Type*} [CommRing R]

def shift (F : R[X]) (h : ℕ) : R[X] := hasseDeriv (2*h) (F^h)

def value (F : R[X]) (h : ℕ) (c : R) := ((F.comp (X+C c))^h).coeff (2*h)

theorem shift_eval (F : R[X]) (h : ℕ) (c : R) : (shift F h).eval c=value F h c := by
  rw [shift,←taylor_coeff,taylor_apply,pow_comp,value]

private theorem power_degree {F : R[X]} (deg : F.natDegree≤3) (h : ℕ) : (F^h).natDegree≤3*h :=
  natDegree_pow_le.trans (by simpa only [Nat.mul_comm h] using Nat.mul_le_mul_left h deg)

theorem degree {F : R[X]} (deg : F.natDegree≤3) (h : ℕ) : (shift F h).natDegree≤h := by
  have b:=power_degree deg h
  exact (natDegree_hasseDeriv_le _ _).trans (by omega)

theorem own_constant {p h : ℕ} [Fact p.Prime] (half : p=2*h+1) {F : (ZMod p)[X]}
    (deg : F.natDegree≤3) : shift F h=C ((F^h).coeff (2*h)) := by
  ext j
  by_cases zero : j=0
  · subst j;simp [shift,hasseDeriv_coeff]
  rw [coeff_C,if_neg zero]
  by_cases high : h<j
  · exact coeff_eq_zero_of_natDegree_lt ((degree deg h).trans_lt high)
  rw [shift,hasseDeriv_coeff]
  have dvd:=(Fact.out : p.Prime).dvd_choose (a:=2*h) (b:=j+2*h) (by omega) (by omega) (by omega)
  rw [(ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr dvd,zero_mul]

theorem local_product {p h : ℕ} [Fact p.Prime] (half : p=2*h+1) {F : (ZMod p)[X]}
    (deg : F.natDegree≤3) (k : ℕ) (c : ZMod p) :
    value F (h+p*k) c=(F^h).coeff (2*h)*value F k c := by
  let G:=F.comp (X+C c)
  have dn : G.natDegree≤3:=by
    have d:=(natDegree_comp_le (p:=F) (q:=X+C c))
    have l : (X+C c).natDegree≤1:=by compute_degree
    exact d.trans ((Nat.mul_le_mul deg l).trans (by decide))
  have own : value F h c=(F^h).coeff (2*h):=by rw [←shift_eval,own_constant half deg,eval_C]
  rw [←own]
  change (G^(h+p*k)).coeff (2*(h+p*k))=(G^h).coeff (2*h)*(G^k).coeff (2*k)
  rw [show 2*(h+p*k)=2*h+p*(2*k) by ring,pow_add,mul_comm p k,pow_mul,←ZMod.expand_card]
  exact extract half _ _ (power_degree dn h)

theorem map_value {S : Type*} [CommRing S] (f : R→+*S) (F : R[X]) (h : ℕ) (c : R) :
    f (value F h c)=value (F.map f) h (f c) := by
  simp only [value,←coeff_map,Polynomial.map_pow,map_comp,Polynomial.map_add,map_X,map_C]

/-- The displayed estimator uses a coefficient of a polynomial in the
public input size. The congruence specifies what that coefficient measures. -/
def reading (F : ℤ[X]) (n : ℕ) (c : ℤ) := value F ((n-1)/2) c

theorem product_congruence {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (po : Odd p) (qo : Odd q)
    (ne : p≠q) {F : ℤ[X]} (deg : F.natDegree≤3) (c : ℤ) :
    reading F (p*q) c ≡ reading F p c*reading F q c [ZMOD (p:ℤ)*q] := by
  obtain ⟨h,hp⟩:=po
  obtain ⟨k,hq⟩:=qo
  have leg {a b s t : ℕ} [Fact a.Prime] (ha : a=2*s+1) (hb : b=2*t+1) :
      reading F (a*b) c ≡ reading F a c*reading F b c [ZMOD (a:ℤ)] := by
    let f:=Int.castRingHom (ZMod a)
    let G:=F.map f
    have gd : G.natDegree≤3:=natDegree_map_le.trans deg
    apply (ZMod.intCast_eq_intCast_iff ..).mp
    change f (reading F (a*b) c)=f (reading F a c*reading F b c)
    rw [map_mul];simp only [reading,map_value,product_half ha hb,
      show (a-1)/2=s by omega,show (b-1)/2=t by omega]
    rw [local_product ha gd,←shift_eval G s,own_constant ha gd,eval_C]
  apply (Int.modEq_and_modEq_iff_modEq_mul (m:=(p:ℤ)) (n:=(q:ℤ)) ?_).mp
  · exact ⟨leg hp hq,by simpa only [Nat.mul_comm q p,mul_comm (reading F q c)] using leg hq hp⟩
  · simpa using ((Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr ne)

end PrimeFactors.CubicHasseCoefficient
