import PrimeFactors.CubicHasseWindowProduct
import Mathlib.Data.Nat.Choose.Lucas

/-! The coefficient one place to the right of the Hasse index at a prime
above three. Differentiation changes the question to two binomial coefficients
whose upper entries differ by three. Precisely one degree survives. -/
namespace PrimeFactors.CubicHasseWindowNeighbor
open CubicHasseTrinomial CubicHasseSextic CubicHasseCoefficient Polynomial Finset
open scoped Polynomial
open private choose_unit product_half from PrimeFactors.TranslatedHasse
variable {p : ℕ} [Fact p.Prime]

private theorem cut (m : ℕ) (bound : m<2*p) :
    (((X+1 : (ZMod p)[X])^m).coeff p) = if p≤m then 1 else 0 := by
  rw [coeff_X_add_one_pow]
  by_cases large : p≤m
  · have eq := (ZMod.intCast_eq_intCast_iff ..).mpr
      (Choose.choose_modEq_choose_mod_mul_choose_div (n:=m) (k:=p) (p:=p))
    have quot : m/p=1 := Nat.div_eq_of_lt_le (by simpa using large) (by omega)
    simp [large,quot,Nat.div_self (Fact.out : p.Prime).pos] at eq ⊢
    exact eq
  · simp [large, Nat.choose_eq_zero_of_lt (by omega : m<p)]

private theorem crossing {s : ℕ} (size : 3*s+5<2*p) (room : 5≤p) :
    let A := (model (-1:ZMod p))^s
    let Y := (X+1 : (ZMod p)[X])
    ((Y^5-Y^2)*A.comp Y).coeff p = A.coeff (3*((p-3)/3)) := by
  dsimp only
  let A := (model (-1:ZMod p))^s
  let Y := (X+1 : (ZMod p)[X])
  let l := 3*((p-3)/3)
  have low : p≤l+5 ∧ l+2<p := by dsimp [l]; omega
  have deg : A.natDegree≤3*s := by
    have deg3 : (model (-1:ZMod p)).natDegree≤3 := by unfold model; compute_degree
    exact natDegree_pow_le.trans (by simpa only [Nat.mul_comm s] using Nat.mul_le_mul_right s deg3)
  have eq : ((Y^5-Y^2)*A.comp Y).coeff p =
      ∑ i ∈ range (A.natDegree+1), A.coeff i * ((Y^(i+5)).coeff p - (Y^(i+2)).coeff p) := by
    conv_lhs => rw [A.as_sum_range_C_mul_X_pow]
    rw [Polynomial.sum_comp, Finset.mul_sum, finset_sum_coeff]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comp,C_comp,pow_comp,X_comp]
    have pol : (Y^5-Y^2)*(C (A.coeff i)*Y^i) = C (A.coeff i)*(Y^(i+5)-Y^(i+2)) := by
      rw [pow_add,pow_add]; ring
    rw [pol,coeff_C_mul,coeff_sub]
  change ((Y^5-Y^2)*A.comp Y).coeff p = A.coeff l
  rw [eq, Finset.sum_eq_single l]
  · by_cases present : l<A.natDegree+1
    · have small : l+5<2*p := by omega
      simp [Y,cut _ small,cut (p:=p) (l+2) (by omega),low.1,Nat.not_le_of_lt low.2]
    · simp [coeff_eq_zero_of_natDegree_lt (p:=A) (show A.natDegree<l by omega)]
  · intro i member ne
    have small : i+5<2*p := by have hi := mem_range.mp member; omega
    dsimp only [Y]
    rw [cut _ small,cut _ (by omega)]
    split_ifs with top bottom bottom
    · ring
    · have missing : ¬3∣i := by dsimp [l] at ne; omega
      simp [A,coefficient,missing]
    · omega
    · ring
  · intro absent
    simp [coeff_eq_zero_of_natDegree_lt (p:=A) (by simpa using absent)]

/-- With `p=2*h+1`, this gives one nonzero binomial coefficient for the entire reading. -/
theorem neighbor {h : ℕ} (hp : p=2*h+1) (room : 5≤p) :
    T (ZMod p) (h+1) = 3*((h:ZMod p)+1) *
      ((model (-1:ZMod p))^(h-1)).coeff (3*((p-3)/3)) := by
  let Y := (X+1 : (ZMod p)[X])
  let F := (Y^3-1)
  have form : F=(model (-1:ZMod p)).comp (X+C 1) := by simp [F,Y,model,sub_eq_add_neg]
  have own : T (ZMod p) (h+1) = (F^(h+1)).coeff (p+1) := by
    rw [←root_specialization, value, ←form, show 2*(h+1)=p+1 by omega]
  have deriv : derivative F=C (3:ZMod p)*Y^2 := by
    simp [F,Y,derivative_pow,C_eq_natCast 3]
  have a : (model (-1:ZMod p)).comp Y=F := by simpa [C_1,Y] using form.symm
  have shape : derivative (F^(h+1)) = C (3*((h:ZMod p)+1))*
      ((Y^5-Y^2)*((model (-1:ZMod p))^(h-1)).comp Y) := by
    rw [derivative_pow_succ,deriv,pow_comp,a, show F^h=F^(h-1)*F from by
      rw [←pow_succ, Nat.sub_add_cancel (by omega)]]
    simp only [map_mul,F]
    ring
  have e := congrArg (fun G : (ZMod p)[X] => G.coeff p) shape
  simp only [coeff_derivative,Nat.cast_succ,ZMod.natCast_self,zero_add,mul_one,one_mul,
    coeff_C_mul] at e
  rw [own,e]
  rw [crossing (p:=p) (s:=h-1) (by omega) room]

theorem neighbor_ne_zero {h : ℕ} (hp : p=2*h+1) (room : 5≤p) : T (ZMod p) (h+1)≠0 := by
  rw [neighbor hp room, coefficient, if_pos (dvd_mul_right ..), Nat.mul_div_cancel_left _ (by decide : 0<3)]
  have three : (3:ZMod p)≠0 := by
    change ((3:ℕ):ZMod p)≠0
    rw [ne_eq,ZMod.natCast_zmod_eq_zero_iff_dvd]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have non : (h:ZMod p)+1≠0 := by
    rw [←Nat.cast_one (R:=ZMod p),←Nat.cast_add,ne_eq,ZMod.natCast_zmod_eq_zero_iff_dvd]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  exact mul_ne_zero (mul_ne_zero three non) (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (choose_unit (by omega) (by omega)))

private theorem center {h : ℕ} (hp : p=2*h+1) :
    T (ZMod p) h = ((model (-1:ZMod p))^h).coeff (2*h) := by
  have deg : (model (-1:ZMod p)).natDegree≤3 := by unfold model; compute_degree
  rw [←root_specialization, ←shift_eval, own_constant hp deg, eval_C]

/-- At split primes the two genuine local anchors agree. -/
theorem split_neighbor {h : ℕ} (hp : p=2*h+1) (room : 5≤p) (split : p%3=1) :
    T (ZMod p) (h+1) = T (ZMod p) h := by
  let k := (p-3)/3
  have index : 2*h=3*(k+1) := by dsimp [k]; omega
  have numerator := Nat.succ_mul_choose_eq (h-1) k
  rw [show (h-1).succ=h by omega] at numerator
  have eq : 3*(h-1).choose k = 2*h.choose (k+1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<h by omega)
    calc h*(3*(h-1).choose k) = 3*(h*(h-1).choose k) := by ring
         _ = (3*(k+1))*h.choose (k+1) := by rw [numerator]; simp only [Nat.succ_eq_add_one]; ring
         _ = _ := by rw [←index]; ring
  have castEq : 3*(((h-1).choose k):ZMod p)=2*(h.choose (k+1):ZMod p) := by
    exact_mod_cast congrArg (fun n : ℕ => (n:ZMod p)) eq
  have half : 2*(h:ZMod p)+1=0 := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using
      (show ((2*h+1 : ℕ):ZMod p)=0 by rw [←hp,ZMod.natCast_self])
  rw [neighbor hp room, center hp, index, coefficient, coefficient,
    if_pos (dvd_mul_right ..), if_pos (dvd_mul_right ..),
    Nat.mul_div_cancel_left _ (by decide : 0<3), Nat.mul_div_cancel_left _ (by decide : 0<3)]
  change 3*((h:ZMod p)+1)*((-1:ZMod p)^(h-1-k)*_)=(-1:ZMod p)^(h-(k+1))*_
  rw [show h-1-k=h-(k+1) by omega]
  linear_combination ((h:ZMod p)+1)*(-1:ZMod p)^(h-(k+1))*castEq +
    (-1:ZMod p)^(h-(k+1))*(h.choose (k+1):ZMod p)*half

/-- The companion branch at primes congruent to two modulo three. -/
theorem inert_center {h : ℕ} (hp : p=2*h+1) (inert : p%3=2) : T (ZMod p) h=0 := by
  rw [center hp, coefficient, if_neg (by omega)]

private theorem local_anchors {q h k : ℕ} (hp : p=2*h+1) (hq : q=2*k+1) (room : 5≤p) :
    let h₀ := (p*q-1)/2
    (p%3=1 → T (ZMod p) h₀=T (ZMod p) (h₀+1)) ∧ (p%3=2 → T (ZMod p) h₀=0) := by
  dsimp only
  rw [product_half hp hq, show h+p*k+1=h+1+p*k by omega,
    CubicHasseWindowReflection.lucas k h (by omega), CubicHasseWindowReflection.lucas k (h+1) (by omega)]
  exact ⟨fun split => by rw [split_neighbor hp room split],fun inert => by rw [inert_center hp inert,mul_zero]⟩

/-- One congruence links the two supplied central readings in every prime class. -/
theorem product_constraint {q : ℕ} [Fact q.Prime] (po : Odd p) (qo : Odd q) (ne : p≠q)
    (rp : 5≤p) (rq : 5≤q) :
    let h := (p*q-1)/2
    T ℤ h*(T ℤ h-T ℤ (h+1)) ≡ 0 [ZMOD (p:ℤ)*q] := by
  obtain ⟨h,hp⟩ := po
  obtain ⟨k,hq⟩ := qo
  have leg {u v i j : ℕ} [Fact u.Prime] (hu : u=2*i+1) (hv : v=2*j+1) (room : 5≤u) :
      let H := (u*v-1)/2
      T ℤ H*(T ℤ H-T ℤ (H+1)) ≡ 0 [ZMOD (u:ℤ)] := by
    dsimp only
    apply (ZMod.intCast_eq_intCast_iff ..).mp
    simp only [Int.cast_mul,Int.cast_sub,Int.cast_zero,
      show ∀n,((T ℤ n:ℤ):ZMod u)=T (ZMod u) n from fun n => map_T (Int.castRingHom (ZMod u)) n]
    have facts := local_anchors hu hv room
    have div : ¬3∣u := by
      intro d
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (Fact.out : u.Prime)).mp d
      omega
    by_cases split : u%3=1
    · rw [facts.1 split, sub_self,mul_zero]
    · rw [facts.2 (by omega), zero_mul]
  apply (Int.modEq_and_modEq_iff_modEq_mul (m:=(p:ℤ)) (n:=(q:ℤ)) ?_).mp
  · exact ⟨leg hp hq rp, by simpa only [Nat.mul_comm q p] using leg hq hp rq⟩
  · simpa using ((Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr ne)

end PrimeFactors.CubicHasseWindowNeighbor
