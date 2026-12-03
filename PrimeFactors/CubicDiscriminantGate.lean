import PrimeFactors.CubicPermutationTypeCoverage
import PrimeFactors.CubicRegularCoefficientCount

/-! The discriminant of a monic cubic of constant term -1 detects the
linear-times-irreducible-quadratic splitting type in odd characteristic. -/
namespace PrimeFactors.CubicDiscriminantGate

open Finset CubicIrreducibleFamily CubicRegularCoefficientCount
open scoped Classical
open private PrimeFactors.CubicRegularCoefficientCount.bag PrimeFactors.CubicRegularCoefficientCount.triple
  PrimeFactors.CubicRegularCoefficientCount.coefficients from PrimeFactors.CubicRegularCoefficientCount
open private data base_root from PrimeFactors.CubicPermutationTypeCoverage
open private eval_mem frob_mem from PrimeFactors.CubicIrreducibleFamily
open private descent frobBase from PrimeFactors.LucasNormExactCount

variable {p : ℕ} [Fact p.Prime]

def disc {R : Type*} [CommRing R] (r s : R) : R :=
  r^2*s^2-4*s^3-4*r^3-27+18*r*s

def BaseRoot (r : Row p) (x : ZMod p) : Prop := x^3-r.1*x^2+r.2*x-1=0

private theorem vandermonde {r : Row p} {x y z : Ext p}
    (A : algebraMap _ _ r.1=x+y+z) (B : algebraMap _ _ r.2=x*y+x*z+y*z) (C : x*y*z=1) :
    algebraMap _ (Ext p) (disc r.1 r.2)=((x-y)*(x-z)*(y-z))^2 := by
  let S:=x+y+z
  let T:=x*y+x*z+y*z
  let W:=x*y*z
  have h : S^2*T^2-4*T^3-4*S^3*W-27*W^2+18*S*T*W=((x-y)*(x-z)*(y-z))^2 := by
    dsimp [S,T,W];ring
  change W=1 at C
  rw [C] at h
  simpa only [disc,map_add,map_sub,map_mul,map_pow,map_ofNat,A,B,S,T,mul_one,one_pow] using h

/-- Zero discriminant is exactly a repeated-root row, including in characteristic three. -/
theorem regular_iff (r : Row p) : r∈regular p ↔ disc r.1 r.2≠0 := by
  obtain ⟨x,y,z,eq⟩:=PrimeFactors.CubicRegularCoefficientCount.triple r
  obtain ⟨A,B,C⟩:=PrimeFactors.CubicRegularCoefficientCount.coefficients eq
  have h:=vandermonde A B C
  rw [←map_ne_zero (algebraMap (ZMod p) (Ext p)),h]
  simp only [regular,mem_filter,mem_univ,true_and]
  change (PrimeFactors.CubicRegularCoefficientCount.bag r).toFinset.card=3 ↔ _
  rw [eq]
  by_cases xy:x=y <;> by_cases xz:x=z <;> by_cases yz:y=z <;>
    simp_all [CubicRootPermutation.roots,sub_eq_zero]

theorem irreducible_square {r : Row p} (hr : r∈family p) : IsSquare (disc r.1 r.2) := by
  have nonempty : (roots r).Nonempty:=card_pos.mp (by rw [three hr];decide)
  obtain ⟨x,hx⟩:=nonempty
  obtain ⟨_,back,xy,xz,yz⟩:=orbit hr hx
  obtain ⟨A,B,C⟩:=data xy xz yz hx (frob_mem hx) (frob_mem (frob_mem hx))
  let v:Ext p:=(x-x^p)*(x-(x^p)^p)*(x^p-(x^p)^p)
  have fixed : v^p=v:=by
    change frobenius (Ext p) p v=v
    simp only [v,map_mul,map_sub,frobenius_def,back]
    ring
  obtain ⟨s,hs⟩:=descent v fixed
  refine ⟨s,(algebraMap (ZMod p) (Ext p)).injective ?_⟩
  rw [vandermonde A B C,map_mul,hs,pow_two]

/-- Coefficients of (X−c⁻¹)(X²−bX+c). -/
noncomputable def make (b c : ZMod p) : Row p := (b+c⁻¹,c+b*c⁻¹)

theorem root_make {b c x : ZMod p} (hc : c≠0) :
    BaseRoot (make b c) x ↔ x=c⁻¹ ∨ x^2-b*x+c=0 := by
  have eq : x^3-(make b c).1*x^2+(make b c).2*x-1=(x-c⁻¹)*(x^2-b*x+c):=by
    dsimp [make];field_simp;ring
  rw [BaseRoot,eq,mul_eq_zero,sub_eq_zero]

theorem disc_make {b c : ZMod p} (hc : c≠0) :
    disc (make b c).1 (make b c).2=(b^2-4*c)*((c⁻¹)^2-b*c⁻¹+c)^2 := by
  let a:=c⁻¹
  have eq : (b+a)^2*(c+b*a)^2-4*(c+b*a)^3-4*(b+a)^3*(a*c)-27*(a*c)^2+
      18*(b+a)*(c+b*a)*(a*c)=(b^2-4*c)*(a^2-b*a+c)^2:=by ring
  have prod : a*c=1:=inv_mul_cancel₀ hc
  simpa only [disc,make,a,prod,mul_one,one_pow] using (show _ from eq)

private theorem normalize {r : Row p} {a : ZMod p} (h : BaseRoot r a) :
    a≠0 ∧ make (r.1-a) a⁻¹=r := by
  change a^3-r.1*a^2+r.2*a-1=0 at h
  have ha : a≠0:=by rintro rfl;simp at h
  refine ⟨ha,Prod.ext (by simp [make]) ?_⟩
  simp only [make,inv_inv]
  field_simp
  linear_combination -h

private theorem base_of_reducible {r : Row p} (hr : r∉family p) : ∃a, BaseRoot r a := by
  obtain ⟨x,rx,hx⟩:=base_root hr
  obtain ⟨a,ha⟩:=descent x hx
  refine ⟨a,(algebraMap (ZMod p) (Ext p)).injective ?_⟩
  simpa only [map_sub,map_add,map_mul,map_pow,map_one,map_zero,ha] using (eval_mem r x).mp rx

theorem two_ne (odd : p≠2) : (2:ZMod p)≠0 := by
  intro h;apply odd
  exact (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp
    ((ZMod.natCast_zmod_eq_zero_iff_dvd 2 p).mp h)

theorem quadratic_iff (odd : p≠2) (b c : ZMod p) :
    (∃x, x^2-b*x+c=0) ↔ IsSquare (b^2-4*c) := by
  constructor
  · rintro ⟨x,h⟩;exact ⟨2*x-b,by linear_combination -4*h⟩
  · rintro ⟨s,hs⟩;refine ⟨(b+s)/2,?_⟩
    field_simp [two_ne odd];linear_combination -2*hs

theorem square_make_iff (odd : p≠2) {b c : ZMod p} (hc : c≠0) :
    IsSquare (disc (make b c).1 (make b c).2) ↔ IsSquare (b^2-4*c) := by
  rw [disc_make hc]
  let z:=(c⁻¹)^2-b*c⁻¹+c
  change IsSquare ((b^2-4*c)*z^2) ↔ _
  constructor
  · rintro ⟨s,h⟩
    by_cases hz:z=0
    · exact (quadratic_iff odd b c).mp ⟨_,hz⟩
    · refine ⟨s/z,?_⟩;field_simp;linear_combination h
  · intro hs;exact hs.mul (by exact ⟨z,pow_two z⟩)

/-- A mixed cubic has a linear factor and a quadratic factor with no base-field root. -/
def Mixed (r : Row p) : Prop := ∃b c : ZMod p, c≠0 ∧ make b c=r ∧ ¬∃x, x^2-b*x+c=0

/-- The factor-type test works at every odd prime, with no exception at three. -/
theorem mixed_iff (odd : p≠2) (r : Row p) : Mixed r ↔ ¬IsSquare (disc r.1 r.2) := by
  constructor
  · rintro ⟨b,c,hc,rfl,hn⟩
    simpa only [square_make_iff odd hc,←quadratic_iff odd b c] using hn
  · intro hn
    obtain ⟨a,ha⟩:=base_of_reducible (fun hr=>hn (irreducible_square hr))
    obtain ⟨nz,eq⟩:=normalize ha
    refine ⟨_,_,inv_ne_zero nz,eq,?_⟩
    rwa [quadratic_iff odd,←square_make_iff odd (inv_ne_zero nz),eq]

/-- The factorization into three base-field linear factors, allowing multiplicity. -/
def FullySplit (r : Row p) : Prop :=
  ∃a b c : ZMod p, r.1=a+b+c ∧ r.2=a*b+a*c+b*c ∧ a*b*c=1

theorem square_iff (odd : p≠2) (r : Row p) :
    IsSquare (disc r.1 r.2) ↔ r∈family p ∨ FullySplit r := by
  constructor
  · intro sq;by_cases irr : r∈family p
    · exact Or.inl irr
    right
    obtain ⟨a,ha⟩:=base_of_reducible irr
    obtain ⟨an,eq⟩:=normalize ha
    let b:=r.1-a
    have sc:= (square_make_iff odd (inv_ne_zero an) (b:=b)).mp (eq ▸ sq)
    obtain ⟨x,hx⟩:= (quadratic_iff odd ..).mpr sc
    have split : x*(b-x)=a⁻¹:=by linear_combination -hx
    refine ⟨a,x,b-x,by dsimp [b];ring,?_,?_⟩
    · rw [split];have s:=congrArg Prod.snd eq
      change a⁻¹+(r.1-a)*(a⁻¹)⁻¹=r.2 at s
      rw [inv_inv] at s
      dsimp [b];linear_combination -s
    · rw [mul_assoc,split,mul_inv_cancel₀ an]
  · rintro (irr|⟨a,b,c,A,B,C⟩)
    · exact irreducible_square irr
    · have h : (a+b+c)^2*(a*b+a*c+b*c)^2-4*(a*b+a*c+b*c)^3-
          4*(a+b+c)^3*(a*b*c)-27*(a*b*c)^2+18*(a+b+c)*(a*b+a*c+b*c)*(a*b*c)=
          ((a-b)*(a-c)*(b-c))^2:=by ring
      rw [C] at h
      exact ⟨(a-b)*(a-c)*(b-c),by simpa only [disc,A,B,mul_one,one_pow,pow_two] using h⟩

end PrimeFactors.CubicDiscriminantGate
