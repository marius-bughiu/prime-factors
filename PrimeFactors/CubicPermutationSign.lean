import PrimeFactors.CubicPowerPermutationProduct
import PrimeFactors.CubicIrreducibleFamilyCount
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Signs of actual cubic coefficient permutations, determinant descent and
the square class of the five fixed-point Jacobian contributions. The note
supplies the divided-difference argument connecting the two calculations. -/
namespace PrimeFactors.CubicPermutationSign

open Equiv CubicIrreducibleFamily CubicPowerPermutation
open private pairs from PrimeFactors.CubicRootPermutation

noncomputable def localPerm {p : ℕ} [Fact p.Prime] {j : ℕ}
    (bij : Function.Bijective (powerRow (p:=p) j)) : Perm (Row p) :=
  Equiv.ofBijective _ bij

theorem multiplicative {p a b : ℕ} [Fact p.Prime]
    (ha : Function.Bijective (powerRow (p:=p) a))
    (hb : Function.Bijective (powerRow (p:=p) b))
    (hab : Function.Bijective (powerRow (p:=p) (a*b))) :
    Perm.sign (localPerm hab)=Perm.sign (localPerm ha)*Perm.sign (localPerm hb) := by
  have eq : localPerm hab=localPerm hb*localPerm ha := by
    apply Equiv.ext; intro x; exact (power_comp x a b).symm
  rw [eq,Perm.sign_mul,mul_comm]


/-- Odd cycles have positive sign, so a square exponent has positive sign
on every plane where the base exponent permutes. -/
theorem square {p a : ℕ} [Fact p.Prime] (ha : Function.Bijective (powerRow (p:=p) a))
    (h : Function.Bijective (powerRow (p:=p) (a*a))) :
    Perm.sign (localPerm h)=1 := by rw [multiplicative ha ha,Int.units_mul_self]

/-- Root inversion exchanges the ordinary and reciprocal coefficients. -/
theorem inversion {p j : ℕ} [Fact p.Prime] (neg : CubicRootOrderSharpness.envelope p ∣ j+1)
    (r : Row p) : powerRow j r=r.swap := by
  have lane (s : Row p) : CubicSingleTwinTrace.read s j=s.2 := by
    obtain ⟨a,b,c,h,A,B,one⟩:=CubicFixedSpectra.triple s
    let f:=algebraMap (ZMod p) (Ext p)
    have atBase (x : ZMod p) : ((x.val:ℤ):Ext p)=f x := by
      rw [Int.cast_natCast,←map_natCast f x.val,ZMod.natCast_zmod_val]
    have aa:=(atBase _).trans A
    have bb:=(atBase _).trans (B.trans (pairs one))
    have inv (x : Ext p) (mem : x∈CubicFixedSpectra.spectrum s) : x^j=x⁻¹ := by
      have pow : x^(j+1)=1:=orderOf_dvd_iff_pow_eq_one.mp ((support_order s mem).trans neg)
      have nz : x≠0:=by rintro rfl;simp at pow
      exact (mul_eq_one_iff_eq_inv₀ nz).mp (by rwa [←pow_succ])
    have mems : a∈CubicFixedSpectra.spectrum s ∧ b∈CubicFixedSpectra.spectrum s ∧
        c∈CubicFixedSpectra.spectrum s:=by rw [h];simp [CubicRootPermutation.roots]
    apply f.injective
    rw [CubicSingleTwinTrace.read,map_intCast,CubicPartnerReadings.from_roots a b c _ _ aa bb one,
      inv _ mems.1,inv _ mems.2.1,inv _ mems.2.2,B]
  exact Prod.ext (lane r) (lane r.swap)

private theorem involution_sign {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α)
    (inv : σ^2=1) : Perm.sign σ=(-1:ℤˣ)^(σ.support.card/2) := by
  let k := Multiset.card σ.cycleType
  have all : ∀ i∈σ.cycleType, i=2 := by
    intro i mem
    exact le_antisymm (Nat.le_of_dvd (by decide)
      ((Perm.dvd_of_mem_cycleType mem).trans (orderOf_dvd_of_pow_eq_one inv)))
      (Perm.two_le_of_mem_cycleType mem)
  have type : σ.cycleType=Multiset.replicate k 2:=Multiset.eq_replicate.mpr ⟨rfl,all⟩
  have card : σ.support.card=k*2 := by
    rw [←Perm.sum_cycleType,type,Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id]
  rw [Perm.sign_of_cycleType,Perm.sum_cycleType,card,show Multiset.card σ.cycleType=k from rfl,
    pow_add,show k*2=2*k by omega,pow_mul,neg_one_sq,one_pow,one_mul]
  congr 1;omega

/-- On an entire coefficient plane over any finite set the publicly
specified swap has one transposition per unordered pair of distinct entries. -/
theorem swap_sign (α : Type*) [Fintype α] [DecidableEq α] :
    Perm.sign (Equiv.prodComm α α)=(-1:ℤˣ)^((Fintype.card α).choose 2) := by
  let σ : Perm (α×α):=Equiv.prodComm α α
  have inv : σ^2=1:=by apply Equiv.ext;intro x;rfl
  have support : σ.support=(Finset.univ : Finset α).offDiag := by
    ext x;rcases x with ⟨a,b⟩
    simp only [Perm.mem_support,Finset.mem_offDiag,Finset.mem_univ,true_and]
    change ((b,a)≠(a,b)) ↔ a≠b
    simp [Prod.ext_iff,eq_comm]
  change Perm.sign σ=_
  rw [involution_sign σ inv,support,Finset.offDiag_card,Finset.card_univ,Nat.choose_two_right,
    Nat.mul_sub_left_distrib,mul_one]

/-- The factor on either side is replicated once per row of the other plane. -/
theorem sign_product {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (L : Perm α) (R : Perm β) :
    Perm.sign (L.prodCongr R)=Perm.sign L^Fintype.card β * Perm.sign R^Fintype.card α := by
  have pair : L.prodCongr R = Equiv.prodCongrLeft (fun _ : β => L) *
      Equiv.prodCongrRight (fun _ : α => R) := by ext x <;> rfl
  rw [pair,Perm.sign_mul,Perm.sign_prodCongrLeft,Perm.sign_prodCongrRight]
  simp

private theorem odd_power (s : ℤˣ) {n : ℕ} (h : Odd n) : s^n=s := by
  rcases h with ⟨k,rfl⟩
  rw [pow_add,pow_mul,pow_two,Int.units_mul_self,one_pow,pow_one,one_mul]


/-- On an odd modulus the sign of the specified inversion map is public
from the low two bits. This applies to composite moduli as well. -/
theorem public_swap {n : ℕ} [NeZero n] (odd : Odd n) :
    Perm.sign (Equiv.prodComm (ZMod n) (ZMod n))=(-1:ℤˣ)^(n/2) := by
  rw [swap_sign,ZMod.card,Nat.choose_two_right]
  obtain ⟨k,eq⟩:=odd
  have two : n-1=2*k:=by omega
  have half : n/2=k:=by omega
  rw [two,show n*(2*k)=2*(n*k) by ring,Nat.mul_div_cancel_left _ (by decide : 0<2),
    pow_mul,odd_power _ ⟨k,eq⟩,half]

theorem inversion_sign {p j : ℕ} [Fact p.Prime] (po : Odd p)
    (neg : CubicRootOrderSharpness.envelope p ∣ j+1)
    (bij : Function.Bijective (powerRow (p:=p) j)) :
    Perm.sign (localPerm bij)=(-1:ℤˣ)^(p/2) := by
  have eq : localPerm bij=Equiv.prodComm (ZMod p) (ZMod p) :=
    Equiv.ext (fun x=>inversion neg x)
  rw [eq,public_swap po]

/-- Sign on all (pq)² input rows for the literal product-index recurrence. -/
theorem crt_sign {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (ne : p≠q)
    (po : Odd p) (qo : Odd q) (L : Function.Bijective (powerRow (p:=p) q))
    (R : Function.Bijective (powerRow (p:=q) p)) :
    Perm.sign (Equiv.ofBijective _ ((product_bijective ne).mpr ⟨L,R⟩)) =
      Perm.sign (localPerm L)*Perm.sign (localPerm R) := by
  let co := (Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr ne
  let e := CubicCoefficientSampling.rowCRT co
  have signs := Perm.sign_eq_sign_of_equiv (Equiv.ofBijective _ ((product_bijective ne).mpr ⟨L,R⟩))
    ((localPerm L).prodCongr (localPerm R)) e (fun x => crt co x)
  rw [signs,sign_product]
  simp only [Row,Fintype.card_prod,ZMod.card]
  rw [odd_power _ (qo.mul qo),odd_power _ (po.mul po)]

/-- Acting on a row-indexed evaluation matrix acts on its determinant by
the permutation sign. This works over any commutative ring. -/
theorem determinant_character {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (E : Matrix ι ι R) (f : R →+* R) (π : Perm ι)
    (act : ∀ i j, f (E i j)=E (π i) j) :
    f E.det=(Perm.sign π:ℤ)*E.det := by
  rw [f.map_det]
  have eq : f.mapMatrix E=E.submatrix π id := by ext i j;exact act i j
  rw [eq,Matrix.det_permute]


/-- Reversing both polynomial exponents in a square monomial box has sign
one. This is the permutation on the leading coefficients of the Bezoutian. -/
theorem simultaneous (α : Type*) [Fintype α] [DecidableEq α] (σ : Perm α) :
    Perm.sign (σ.prodCongr σ)=1 := by rw [sign_product,Int.units_mul_self]

/-- At distinct common zeros the two divided-difference rows annihilate
their nonzero coordinate difference. Their 2-by-2 determinant vanishes. -/
theorem bezoutian_off_diagonal {K : Type*} [Field K] (a b c d x y : K)
    (diff : x≠0 ∨ y≠0) (first : a*x+b*y=0) (second : c*x+d*y=0) :
    a*d-b*c=0 := by
  rcases diff with hx|hy
  · have eq : (a*d-b*c)*x=0 := by linear_combination d*first-b*second
    exact (mul_eq_zero.mp eq).resolve_right hx
  · have eq : (a*d-b*c)*y=0 := by linear_combination a*second-c*first
    exact (mul_eq_zero.mp eq).resolve_right hy

/-- A divided-difference coefficient matrix of determinant one identifies
the square of the evaluation determinant with the product of local Jacobians. -/
theorem determinant_square {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (E C : Matrix ι ι R) (J : ι→R) (unit : C.det=1)
    (diagonal : E*C*E.transpose=Matrix.diagonal J) :
    E.det^2=∏ i,J i := by
  have h:=congrArg Matrix.det diagonal
  simpa only [Matrix.det_mul,unit,mul_one,Matrix.det_transpose,Matrix.det_diagonal,pow_two] using h

/-- Frobenius acting on the supplied evaluation matrix gives the ordinary
Euler-criterion reading of its nonzero discriminant. -/
theorem frobenius_sign {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (q : ℕ) [Fact q.Prime] [CharP K q] (odd : Odd q)
    (E : Matrix ι ι K) (π : Perm ι) (nz : E.det≠0)
    (act : ∀ i j, (E i j)^q=E (π i) j) :
    (E.det^2)^(q/2)=(Perm.sign π:ℤ) := by
  have h:=determinant_character E (frobenius K q) π act
  change E.det^q=_ at h
  have idx : 2*(q/2)+1=q := by obtain ⟨_,_⟩:=odd;omega
  apply mul_right_cancel₀ nz
  rw [←pow_mul,←pow_succ,idx,h]


/-- A square-class certificate over the prime field turns the sign into one
Legendre symbol. All assumptions on the evaluation matrix are explicit. -/
theorem legendre_certificate {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (q : ℕ) [Fact q.Prime] [CharP K q] [Algebra (ZMod q) K] (odd : Odd q)
    (E : Matrix ι ι K) (π : Perm ι) (nz : E.det≠0)
    (act : ∀ i j, (E i j)^q=E (π i) j)
    (D : ℤ) (z : ZMod q) (unit : z≠0)
    (disc : E.det^2=(D:K)*(algebraMap (ZMod q) K z)^2) :
    (legendreSym q D : K)=(Perm.sign π : ℤ) := by
  let f := algebraMap (ZMod q) K
  have ep:=congrArg f (legendreSym.eq_pow q D)
  simp only [map_intCast,map_pow] at ep
  have fl:=congrArg f (ZMod.pow_card_sub_one_eq_one unit)
  simp only [map_one,map_pow] at fl
  have power : 2*(q/2)=q-1:=by obtain ⟨_,_⟩:=odd;omega
  have sg:=frobenius_sign q odd E π nz act
  rw [disc,mul_pow,←pow_mul,power,fl,mul_one] at sg
  exact ep.trans sg

/-- The square class from the five types of fixed norm-one triples. -/
def discriminant (p : ℕ) : ℤ :=
  ((p:ℤ)^2+p+1)*(1-(p:ℤ)^2)^(p/2)

/-- The product of split, mixed, irreducible, double and triple Jacobians
has the asserted square class. The irreducible count is the actual count of
coefficient rows in the repository's prime-field model. -/
theorem jacobian_square_class {p : ℕ} [Fact p.Prime] (odd : Odd p) (split : ℕ) :
    let a : ℤ := 1-(p:ℤ)
    let b : ℤ := 1-(p:ℤ)^2
    let c : ℤ := (p:ℤ)^2+p+1
    let g := CubicIrreducibleFamilyCount.baseSize p
    ∃ z : ℤ, (a^2)^split*b^(p*(p-1)/2)*c^(family p).card*
      (a*b)^(p-1-g)*(b*(1-(p:ℤ)^3))^g = discriminant p*z^2 := by
  dsimp only
  let g:=CubicIrreducibleFamilyCount.baseSize p
  let t:=(family p).card
  let a:ℤ:=1-(p:ℤ);let b:ℤ:=1-(p:ℤ)^2;let c:ℤ:=(p:ℤ)^2+p+1
  have hd:=CubicIrreducibleFamilyCount.denominator (p:=p)
  change 3*t=M p-g at hd
  have gp : g∣p-1:=Nat.gcd_dvd_right ..;have g3 : g∣3:=Nat.gcd_dvd_left ..;
  have pp:=(Fact.out : p.Prime).one_lt
  have gl:=Nat.le_of_dvd (show 0<p-1 by omega) gp
  have ml : g≤M p:=by dsimp [M];omega
  have go : Odd g:=(by decide : Odd 3).of_dvd_nat g3
  obtain ⟨k,hk⟩:=odd
  have oh: Odd (M p):=by unfold M;rw [hk];exact ⟨2*k^2+3*k+1,by ring⟩
  obtain ⟨m,hm⟩:=oh
  obtain ⟨l,hl⟩:=go
  have te : t+g=2*((t+g)/2)+1:=by omega
  have mix : p*(p-1)/2=k+2*(k*k):=by
    rw [hk,show 2*k+1-1=2*k by omega,show (2*k+1)*(2*k)=2*(k+2*(k*k)) by ring];omega
  have tot : p-1-g+g=2*k:=by omega
  have half : p/2=k:=by omega
  have cube : 1-(p:ℤ)^3=a*c:=by dsimp [a,c];ring
  refine ⟨a^(split+k)*b^(k*k+k)*c^((t+g)/2),?_⟩
  change (a^2)^split*b^(p*(p-1)/2)*c^t*(a*b)^(p-1-g)*(b*(1-(p:ℤ)^3))^g =
    (c*b^(p/2))*(a^(split+k)*b^(k*k+k)*c^((t+g)/2))^2
  rw [cube,mix,half]
  have ex (X Y Z : ℤ) (i j l r s : ℕ) :
      (X^2)^i*Y^j*Z^s*(X*Y)^l*(Y*(X*Z))^r =
      X^(2*i+(l+r))*Y^(j+(l+r))*Z^(s+r) := by
    simp only [pow_add,pow_mul,mul_pow]; ring
  rw [ex,tot]
  conv_lhs => rw [te]
  simp only [pow_add,pow_mul,pow_one,pow_two,mul_pow];ring

end PrimeFactors.CubicPermutationSign
