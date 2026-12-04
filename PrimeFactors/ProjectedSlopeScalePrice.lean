import PrimeFactors.ProjectedSlopeNonresidues
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Squarefree

/-! The exact scale required for a primitive direction to have a stationary
unit lane at a squarefree product of supplied primes. A unit lane is a
candidate congruence class and need not contain a factor. -/

namespace PrimeFactors.ProjectedSlopeScalePrice

open Finset

/-- Bad components include those dividing just one primitive coefficient.
Their character value can be zero, so a nonsquare test alone misses them. -/
def bad (p : ℕ) (N d e : ℤ) := (p:ℤ) ∣ d*e ∨ jacobiSym (N*d*e) p= -1

/-- A natural representative of the lane in the complete public modulus. -/
def admits (r T : ℕ) (N d e u : ℤ) :=
  ∃ j : ℕ, j<r*T ∧ (r*T).Coprime j ∧ ((r*T:ℕ):ℤ) ∣ ((r:ℤ)*u*d)*j^2-((r:ℤ)*u*e)*N

noncomputable def price (P : Finset ℕ) (N d e : ℤ) : ℕ := by
  classical
  exact ∏ p ∈ P.filter (fun p => bad p N d e), p

private theorem field_criterion {F : Type*} [Field F] {N d e u : F}
    (unit : N≠0) (primitive : d≠0 ∨ e≠0) :
    (∃ x : F, x≠0 ∧ u*(d*x^2-e*N)=0) ↔ u=0 ∨ (d≠0 ∧ e≠0 ∧ IsSquare (N*d*e)) := by
  constructor
  · rintro ⟨x,nz,h⟩
    rcases mul_eq_zero.mp h with off|eq
    · exact Or.inl off
    · have eq' := sub_eq_zero.mp eq
      have zero : d=0 ↔ e=0 := by
        calc
          d=0 ↔ d*x^2=0 := by simp [nz]
          _ ↔ e*N=0 := by rw [eq']
          _ ↔ e=0 := by simp [unit]
      have dn : d≠0 := primitive.elim id fun en dz => en (zero.mp dz)
      exact Or.inr ⟨dn,fun ez => dn (zero.mpr ez),d*x,by linear_combination -d*eq'⟩
  · rintro (rfl|⟨dn,en,v,hv⟩)
    · exact ⟨1,one_ne_zero,zero_mul _⟩
    · have vn : v≠0 := by
        rintro rfl
        exact (mul_ne_zero (mul_ne_zero unit dn) en) (by simpa using hv)
      refine ⟨v/d,div_ne_zero vn dn,?_⟩
      have root : d*(v/d)^2=e*N := by
        field_simp [dn]
        linear_combination -d*hv
      rw [root,sub_self,mul_zero]

theorem local_iff {p : ℕ} (prime : p.Prime) {N d e u : ℤ} (unit : ¬(p:ℤ) ∣ N)
    (primitive : IsCoprime d e) :
    (∃ x : ZMod p, x≠0 ∧ (u:ZMod p)*((d:ZMod p)*x^2-e*N)=0) ↔
      (bad p N d e → (p:ℤ) ∣ u) := by
  letI : Fact p.Prime := ⟨prime⟩
  have prim : (d:ZMod p)≠0 ∨ (e:ZMod p)≠0 :=
    (primitive.map (Int.castRingHom (ZMod p))).ne_zero_or_ne_zero
  rw [field_criterion (u:=(u:ZMod p)) (fun z => unit ((ZMod.intCast_zmod_eq_zero_iff_dvd N p).mp z)) prim]
  have good : ¬bad p N d e ↔ (d:ZMod p)≠0 ∧ (e:ZMod p)≠0 ∧
      IsSquare ((N:ZMod p)*d*e) := by
    simp only [bad,not_or,←jacobiSym.legendreSym.to_jacobiSym p,legendreSym.eq_neg_one_iff,
      not_not,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_mul,mul_eq_zero,not_or]
    tauto
  rw [←good,ZMod.intCast_zmod_eq_zero_iff_dvd]
  tauto

private theorem product_dvd {P : Finset ℕ} (primes : ∀ p∈P, p.Prime) (x : ℤ) :
    ((∏ p ∈ P, p : ℕ):ℤ) ∣ x ↔ ∀ p∈P, (p:ℤ) ∣ x := by
  push_cast
  constructor
  · intro h p hp
    exact (dvd_prod_of_mem (fun p : ℕ => (p:ℤ)) hp).trans h
  · exact Finset.prod_dvd_of_coprime (fun i hi j hj ne =>
      ((Nat.coprime_primes (primes i hi) (primes j hj)).mpr ne).isCoprime)

private theorem cancel_shared {r T j : ℕ} {N d e u : ℤ} (pos : 0<r) :
    ((r*T:ℕ):ℤ) ∣ ((r:ℤ)*u*d)*j^2-((r:ℤ)*u*e)*N ↔
    (T:ℤ) ∣ u*(d*j^2-e*N) := by
  rw [Nat.cast_mul,show ((r:ℤ)*u*d)*j^2-((r:ℤ)*u*e)*N=(r:ℤ)*(u*(d*j^2-e*N)) by ring]
  exact mul_dvd_mul_iff_left (by exact_mod_cast pos.ne')

/-- Chinese remaindering all local witnesses gives a canonical-range unit
lane, including the condition j≡1 modulo the canceled shared factor r. -/
theorem admits_iff {P : Finset ℕ} {r : ℕ} {N d e u : ℤ}
    (primes : ∀ p∈P, p.Prime) (rp : 0<r) (independent : r.Coprime (∏ p ∈ P, p))
    (unit : ∀ p∈P, ¬(p:ℤ) ∣ N) (primitive : IsCoprime d e) :
    admits r (∏ p ∈ P, p) N d e u ↔ ∀ p∈P, bad p N d e → (p:ℤ) ∣ u := by
  classical
  let T := ∏ p ∈ P, p
  have divT (p : ℕ) (hp : p∈P) : p ∣ T := dvd_prod_of_mem id hp
  constructor
  · rintro ⟨j,_,cop,row⟩ p hp
    apply (local_iff (primes p hp) (unit p hp) primitive).mp
    have low : p.Coprime j := cop.of_dvd_left ((divT p hp).trans (dvd_mul_left ..))
    have nz : (j:ZMod p)≠0 := fun h =>
      (primes p hp).coprime_iff_not_dvd.mp low ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h)
    have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
      ((product_dvd primes _).mp ((cancel_shared rp).mp row) p hp)
    push_cast at eq
    exact ⟨j,nz,eq⟩
  · intro accepts
    have localW (p : ℕ) (hp : p∈P) := (local_iff (primes p hp) (unit p hp) primitive).mpr (accepts p hp)
    choose witness nonzero solves using localW
    let residue (p : ℕ) := if hp : p∈P then (witness p hp).val else 0
    have disjoint : (P:Set ℕ).Pairwise (fun i j => i.Coprime j) :=
      fun i hi j hj ne => (Nat.coprime_primes (primes i hi) (primes j hj)).mpr ne
    let inner := Nat.chineseRemainderOfFinset residue id P (fun p hp => (primes p hp).ne_zero) disjoint
    let J := Nat.chineseRemainder independent 1 inner.val
    have onComponent (p : ℕ) (hp : p∈P) : (J.val:ZMod p)=witness p hp := by
      letI : NeZero p := ⟨(primes p hp).ne_zero⟩
      have congr := (J.property.2.of_dvd (divT p hp)).trans (inner.property p hp)
      have found : (J.val:ZMod p)=(residue p:ZMod p) := (ZMod.natCast_eq_natCast_iff ..).mpr congr
      simpa only [residue,dif_pos hp,ZMod.natCast_zmod_val] using found
    have copR : r.Coprime J.val := by
      rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,J.property.1.gcd_eq,Nat.gcd_one_left]
    have copT : T.Coprime J.val := Nat.coprime_prod_left_iff.mpr fun p hp =>
      (primes p hp).coprime_iff_not_dvd.mpr fun h => nonzero p hp ((onComponent p hp).symm.trans
        ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr h))
    have tpos : 0<T := Finset.prod_pos fun p hp => (primes p hp).pos
    refine ⟨J.val,Nat.chineseRemainder_lt_mul _ _ _ rp.ne' tpos.ne',Nat.coprime_mul_iff_left.mpr ⟨copR,copT⟩,?_⟩
    apply (cancel_shared rp).mpr
    apply (product_dvd primes _).mpr
    intro p hp
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [onComponent p hp]
    exact solves p hp

/-- The product of the bad prime components is the exact divisibility price. -/
theorem price_iff {P : Finset ℕ} {r : ℕ} {N d e u : ℤ}
    (primes : ∀ p∈P, p.Prime) (rp : 0<r) (independent : r.Coprime (∏ p ∈ P, p))
    (unit : ∀ p∈P, ¬(p:ℤ) ∣ N) (primitive : IsCoprime d e) :
    admits r (∏ p ∈ P, p) N d e u ↔ (price P N d e:ℤ) ∣ u := by
  classical
  rw [admits_iff primes rp independent unit primitive,price,product_dvd (fun p hp => primes p (mem_filter.mp hp).1)]
  simp

/-- A squarefree modulus needs no supplied ordering or factor list in the
statement. The tested character at each prime is exactly the Legendre symbol. -/
theorem squarefree_iff {r T : ℕ} {N d e u : ℤ} (rp : 0<r) (sf : Squarefree T)
    (independent : r.Coprime T) (unit : T.Coprime N.natAbs) (primitive : IsCoprime d e) :
    admits r T N d e u ↔ (price T.primeFactors N d e:ℤ) ∣ u := by
  have prod := Nat.prod_primeFactors_of_squarefree sf
  have localUnit (p : ℕ) (hp : p∈T.primeFactors) : ¬(p:ℤ) ∣ N :=
    fun h => (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
      (unit.of_dvd_left (Nat.dvd_of_mem_primeFactors hp)) (Int.natCast_dvd.mp h)
  simpa only [prod] using (price_iff (P:=T.primeFactors) (N:=N) (d:=d) (e:=e) (u:=u)
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) rp (by simpa only [prod] using independent) localUnit primitive)

/-- For positive scales this is the least possible one, and its own multiple
is realized by a unit lane. -/
theorem least_positive {r T : ℕ} {N d e : ℤ} (rp : 0<r) (sf : Squarefree T)
    (independent : r.Coprime T) (unit : T.Coprime N.natAbs) (primitive : IsCoprime d e) :
    0<price T.primeFactors N d e ∧ admits r T N d e (price T.primeFactors N d e) ∧
      ∀ u : ℤ, 0<u → admits r T N d e u → (price T.primeFactors N d e:ℤ)≤u := by
  classical
  refine ⟨?_,(squarefree_iff rp sf independent unit primitive).mpr dvd_rfl,?_⟩
  · unfold price
    exact Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos
  · intro u pos found
    exact Int.le_of_dvd pos ((squarefree_iff rp sf independent unit primitive).mp found)

/-- In this signed-scale control one component divides a primitive weight,
one sees a nonsquare, and the third requires no scale factor. -/
theorem control : price ({3,5,11}:Finset ℕ) 221 3 1=15 ∧
    ∀ u : ℤ, admits 7 165 221 3 1 u ↔ (15:ℤ) ∣ u := by
  classical
  have three : bad 3 221 3 1 := Or.inl (by decide)
  have five : bad 5 221 3 1 := Or.inr (by norm_num)
  have eleven : ¬bad 11 221 3 1 := by norm_num [bad]
  have cost : price ({3,5,11}:Finset ℕ) 221 3 1=15 := by norm_num [price,filter_insert,filter_singleton,three,five,eleven]
  refine ⟨cost,?_⟩
  intro u
  have primes : ∀ p∈({3,5,11}:Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> decide
  have units : ∀ p∈({3,5,11}:Finset ℕ), ¬(p:ℤ) ∣ 221 := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> decide
  have prod : (∏ p ∈ ({3,5,11}:Finset ℕ), p)=165 := by decide
  simpa only [cost,prod] using (price_iff (d:=3) (e:=1) (u:=u) primes
    (by decide : 0<7) (by rw [prod]; decide) units isCoprime_one_right)

end PrimeFactors.ProjectedSlopeScalePrice
