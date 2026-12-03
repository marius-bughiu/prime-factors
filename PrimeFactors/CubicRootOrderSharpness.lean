import PrimeFactors.CubicRootPermutation
import Mathlib.NumberTheory.PrimesCongruentOne

/-! The two cycle exponents are individually attainable on separable norm-one
cubics, in the same prime field at arbitrarily large prime characteristics. -/
namespace PrimeFactors.CubicRootOrderSharpness

open CubicRootPermutation

/-- Two observed coefficients plus the common norm-one condition. -/
def Pass {K : Type*} [CommMonoid K] [Add K] [Inv K] (q : ℕ) (a b c : K) : Prop :=
  a*b*c=1 ∧ a^q+b^q+c^q=a+b+c ∧ (a^q)⁻¹+(b^q)⁻¹+(c^q)⁻¹=a⁻¹+b⁻¹+c⁻¹

/-- An actual root of the prescribed order, in a passing triple of distinct roots. -/
def Realized (K : Type*) [CommMonoid K] [Add K] [Inv K] (q d : ℕ) : Prop :=
  ∃a b c : K, Pass q a b c ∧ orderOf a=d ∧ a≠b ∧ b≠c ∧ c≠a

def envelope (q : ℕ) := (q^2-1).lcm (q^2+q+1)

/-- The single fourth-degree envelope follows from the quadratic alternatives. -/
theorem order_dvd {K : Type*} [Field K] {a b c : K} {q : ℕ} (qp : 0<q)
    (test : Pass q a b c) {w : K} (mem : w∈roots a b c) : orderOf w∣envelope q := by
  rcases order_alternative qp test.1 test.2.1 test.2.2 with ⟨_,two⟩|three
  · exact (two w mem).trans (Nat.dvd_lcm_left ..)
  · exact (three w mem).trans (Nat.dvd_lcm_right ..)

/-- The two branch exponents overlap only in a factor of three. -/
theorem branch_gcd {q : ℕ} (qL : 2≤q) :
    (q^2-1).gcd (q^2+q+1)=(if q%3=1 then 3 else 1) := by
  let g:=(q^2-1).gcd (q^2+q+1)
  have f : g∣q^2-1:=Nat.gcd_dvd_left ..;have h : g∣q^2+q+1:=Nat.gcd_dvd_right ..
  have square := Nat.one_le_pow 2 q (show 0<q by omega)
  have sep : g∣q+2:=by
    have d:=Nat.dvd_sub h f
    rwa [show (q^2+q+1)-(q^2-1)=q+2 by omega] at d
  have three : g∣3:=by
    have a : (g:ℤ)∣(q:ℤ)^2-1:=by exact_mod_cast (show g∣q^2-1 from f)
    have b : (g:ℤ)∣(q:ℤ)+2:=by exact_mod_cast sep
    have d:=Int.dvd_sub a (dvd_mul_of_dvd_right b ((q:ℤ)-2))
    rw [show (q:ℤ)^2-1-(q-2)*(q+2)=3 by ring] at d
    exact_mod_cast d
  change g=_
  by_cases r : q%3=1
  · rw [if_pos r]
    have mod3 : q ≡ 1 [MOD 3]:=r
    have sq3 : 1 ≡ q^2 [MOD 3]:=by simpa only [one_pow] using (mod3.pow 2).symm
    have sum3 : 0 ≡ q^2+q+1 [MOD 3]:=by
      have u:=(mod3.pow 2).add mod3
      exact (by simpa only [one_pow] using (u.add_right 1).symm : 3 ≡ q^2+q+1 [MOD 3])
    exact Nat.dvd_antisymm three (Nat.dvd_gcd ((Nat.modEq_iff_dvd' square).mp sq3) (by
      simpa only [Nat.sub_zero] using (Nat.modEq_iff_dvd' (Nat.zero_le _)).mp sum3))
  · rw [if_neg r]
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp three with u|v
    · exact u
    · rw [v] at sep;omega

private theorem next {K : Type*} [Field K] {a : K} {n : ℕ} (pos : 0<n)
    (h : a^(n-1)=1) : a^n=a := by
  calc a^n=a^(n-1+1):=by rw [Nat.sub_add_cancel pos]
       _=a:=by rw [pow_succ,h,one_mul]

private theorem distinct {K : Type*} [Field K] {a : K} {q d : ℕ} (qL : 2≤q)
    (ord : orderOf a=d) (large : q-1<d) (an : a≠0) : a^q≠a := by
  intro fix
  have one : a^(q-1)=1:=by
    apply mul_right_cancel₀ an
    rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤q),fix,one_mul]
  have dvd : d∣q-1:=ord ▸ orderOf_dvd_of_pow_eq_one one
  exact (not_le_of_gt large) (Nat.le_of_dvd (by omega) dvd)

private theorem two_witness {K : Type*} [Field K] {q : ℕ} (qL : 2≤q) {a : K}
    (an : a≠0) (ord : orderOf a=q^2-1) : Realized K q (q^2-1) := by
  let b:=a^q
  let c:=(a*b)⁻¹
  have swap : b^q=a:=by
    change (a^q)^q=a
    rw [←pow_mul,←sq]
    exact next (pow_pos (by omega) _) (orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ord))
  have stay : c^q=c:=by simp only [c,inv_pow,mul_pow,swap];rw [show a^q=b from rfl,mul_comm]
  have larger : q<q^2:=by nlinarith [Nat.mul_le_mul_right q qL]
  have ab : b≠a:=distinct qL ord (by omega) an
  have bc : b≠c:=by intro eq;exact ab (eq.trans (stay.symm.trans ((congrArg (fun t : K=>t^q) eq.symm).trans swap)))
  have ca : c≠a:=by
    intro eq
    exact ab (((congrArg (fun t : K=>t^q) eq.symm).trans stay).trans eq)
  refine ⟨a,b,c,⟨mul_inv_cancel₀ (mul_ne_zero an (pow_ne_zero _ an)),?_,?_⟩,ord,ab.symm,bc,ca⟩
  · rw [show a^q=b from rfl,swap,stay];ring
  · rw [show a^q=b from rfl,swap,stay];ring

private theorem three_witness {K : Type*} [Field K] {q : ℕ} (qL : 2≤q) {a : K}
    (an : a≠0) (ord : orderOf a=q^2+q+1) : Realized K q (q^2+q+1) := by
  let b:=a^q
  let c:=b^q
  have norm : a*b*c=1:=by
    have h : a^(q^2+q+1)=1:=orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ord)
    rw [pow_succ,pow_add,sq,pow_mul] at h
    change a*a^q*(a^q)^q=1
    linear_combination h
  have turn : c^q=a:=by
    have fac : q^2+q+1∣q^3-1:=by
      refine ⟨q-1,?_⟩;obtain ⟨u,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show q≠0 by omega)
      simp only [Nat.succ_eq_add_one,Nat.add_one_sub_one]
      rw [Nat.sub_eq_iff_eq_add (Nat.one_le_pow _ _ (by omega))];ring
    change ((a^q)^q)^q=a
    rw [←pow_mul,←pow_mul,show q*(q*q)=q^3 by ring]
    exact next (pow_pos (by omega) _) (orderOf_dvd_iff_pow_eq_one.mp (ord ▸ fac))
  have ab : b≠a:=distinct qL ord (by omega) an
  have bc : b≠c:=by
    intro e
    have ca : c=a:=(congrArg (fun t : K=>t^q) e).trans turn
    exact ab (e.trans ca)
  have ca : c≠a:=by intro e;exact ab (((congrArg (fun t : K=>t^q) e.symm).trans turn))
  refine ⟨a,b,c,⟨norm,?_,?_⟩,ord,ab.symm,bc,ca⟩
  · change b+c+c^q=a+b+c;rw [turn];ring
  · change b⁻¹+c⁻¹+(c^q)⁻¹=a⁻¹+b⁻¹+c⁻¹;rw [turn];ring

private theorem element {p d : ℕ} [Fact p.Prime] (div : d∣p-1) :
    ∃a : ZMod p, a≠0 ∧ orderOf a=d := by
  obtain ⟨u,gen⟩:=isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at gen
  have pos : 0<orderOf u:=orderOf_pos u
  let v:=u^(orderOf u/d)
  exact ⟨v.val,v.ne_zero,orderOf_units.trans (orderOf_pow_orderOf_div pos.ne' (gen ▸ div))⟩

/-- At one arbitrarily large prime there are *two* passing triples of
distinct roots. One contains a root of each indicated full order. -/
theorem sharp_prime (q T : ℕ) (qL : 2≤q) : ∃p : ℕ, p.Prime ∧ T<p ∧
    Realized (ZMod p) q (q^2-1) ∧ Realized (ZMod p) q (q^2+q+1) := by
  have dp : 0<q^2-1:=by nlinarith [Nat.sub_add_cancel (Nat.one_le_pow 2 q (by omega))]
  have pos : 0<envelope q:=Nat.lcm_pos dp (by positivity)
  obtain ⟨p,pp,lt,cong⟩:=Nat.exists_prime_gt_modEq_one T pos.ne'
  letI : Fact p.Prime:=⟨pp⟩
  have div : envelope q∣p-1:=(Nat.modEq_iff_dvd' pp.pos).mp cong.symm
  obtain ⟨a,an,A⟩:=element ((Nat.dvd_lcm_left ..).trans div)
  obtain ⟨b,bn,B⟩:=element ((Nat.dvd_lcm_right ..).trans div)
  exact ⟨p,pp,lt,two_witness qL an A,three_witness qL bn B⟩

/-- Minimality in the uniform model, even when restricted to separable
triples lying in prime fields of arbitrarily large characteristic. -/
theorem least {q H : ℕ} (qL : 2≤q) (T : ℕ)
    (universal : ∀p : ℕ, p.Prime → T<p → ∀d, Realized (ZMod p) q d → d∣H) :
    envelope q∣H := by
  obtain ⟨p,pp,lt,two,three⟩:=sharp_prime q T qL
  exact Nat.lcm_dvd (universal p pp lt _ two) (universal p pp lt _ three)

/-- Two distinct cycle types at the same prime. Cubing interchanges
the first two entries of the first triple and rotates the second triple. -/
theorem controls :
    Pass 3 (5:ZMod 313) 125 312 ∧ (5:ZMod 313)^3=125 ∧ (125:ZMod 313)^3=5 ∧
    Pass 3 (27:ZMod 313) 277 294 ∧ (27:ZMod 313)^3=277 ∧ (277:ZMod 313)^3=294 ∧
    (294:ZMod 313)^3=27 := by
  have x : (5:ZMod 313)^3=125 ∧ (125:ZMod 313)^3=5 ∧ (312:ZMod 313)^3=312 ∧
      (27:ZMod 313)^3=277 ∧ (277:ZMod 313)^3=294 ∧ (294:ZMod 313)^3=27 := by decide +kernel
  obtain ⟨a,b,c,u,v,w⟩:=x
  refine ⟨⟨by decide +kernel,?_,?_⟩,a,b,⟨by decide +kernel,?_,?_⟩,u,v,w⟩ <;>
    simp only [a,b,c,u,v,w] <;> ring

/-- Distinct norm-one roots can retain their forward trace while the
inverse trace changes from 3 to 16. -/
theorem forward_only :
    (5:ZMod 17)*9*14=1 ∧ (5:ZMod 17)^3+9^3+14^3=5+9+14 ∧
    (5:ZMod 17)⁻¹+9⁻¹+14⁻¹=3 ∧ ((5:ZMod 17)^3)⁻¹+(9^3)⁻¹+(14^3)⁻¹=16 := by
  letI : Fact (Nat.Prime 17):=⟨by decide⟩
  have get {x y : ZMod 17} (h : x*y=1) : x⁻¹=y:=inv_eq_of_mul_eq_one_right h
  have x : (5:ZMod 17)^3=6 ∧ (9:ZMod 17)^3=15 ∧ (14:ZMod 17)^3=7:=by decide +kernel
  rw [x.1,x.2.1,x.2.2]
  rw [get (x:=5) (y:=7) (by decide),get (x:=9) (y:=2) (by decide),get (x:=14) (y:=11) (by decide),
    get (x:=6) (y:=3) (by decide),get (x:=15) (y:=8) (by decide),get (x:=7) (y:=5) (by decide)]
  decide +kernel

end PrimeFactors.CubicRootOrderSharpness
