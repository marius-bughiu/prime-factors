import PrimeFactors.CubicCoefficientSampling

/-! Local two-moment fixed points as unordered norm-one multisets,
including repeated roots in every characteristic. -/
namespace PrimeFactors.CubicFixedSpectra

open CubicIrreducibleFamily CubicRootPermutation CubicPartnerReadings
open private PrimeFactors.CubicRegularCoefficientCount.bag PrimeFactors.CubicRegularCoefficientCount.triple
  PrimeFactors.CubicRegularCoefficientCount.coefficients from PrimeFactors.CubicRegularCoefficientCount
open private PrimeFactors.CubicRootPermutation.pairs from PrimeFactors.CubicRootPermutation
open private PrimeFactors.LucasNormExactCount.descent PrimeFactors.LucasNormExactCount.frobBase
  from PrimeFactors.LucasNormExactCount
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

noncomputable abbrev spectrum (r : Row p) := PrimeFactors.CubicRegularCoefficientCount.bag r

def Fixed {K : Type*} [Pow K ℕ] (k : ℕ) (s : Multiset K) : Prop := s.map (·^k)=s

noncomputable def localRows (p q : ℕ) [Fact p.Prime] (sqfree : Bool) :=
  Finset.univ.filter fun r : Row p => Fixed q (spectrum r) ∧ (sqfree=true → (spectrum r).Nodup)

theorem triple (r : Row p) : ∃a b c : Ext p,
    spectrum r=CubicRootPermutation.roots a b c ∧
    algebraMap _ _ r.1=a+b+c ∧ algebraMap _ _ r.2=a⁻¹+b⁻¹+c⁻¹ ∧ a*b*c=1 := by
  obtain ⟨a,b,c,h⟩:=PrimeFactors.CubicRegularCoefficientCount.triple r
  obtain ⟨A,B,C⟩:=PrimeFactors.CubicRegularCoefficientCount.coefficients h
  exact ⟨a,b,c,h,A,B.trans (PrimeFactors.CubicRootPermutation.pairs C).symm,C⟩

theorem spectrum_injective : Function.Injective (spectrum (p:=p)) := by
  intro r t e
  obtain ⟨a,b,c,h,_⟩:=triple r
  have x:=PrimeFactors.CubicRegularCoefficientCount.coefficients h
  have y:=PrimeFactors.CubicRegularCoefficientCount.coefficients (e.symm.trans h)
  exact Prod.ext ((algebraMap _ (Ext p)).injective (x.1.trans y.1.symm))
    ((algebraMap _ (Ext p)).injective (x.2.1.trans y.2.1.symm))

theorem fixed_iff {K : Type*} [Field K] {a b c : K} (one : a*b*c=1) (k : ℕ) :
    Fixed k (CubicRootPermutation.roots a b c) ↔
      a^k+b^k+c^k=a+b+c ∧ (a^k)⁻¹+(b^k)⁻¹+(c^k)⁻¹=a⁻¹+b⁻¹+c⁻¹ := by
  have norm : a^k*b^k*c^k=1:=by rw [←mul_pow,←mul_pow,one,one_pow]
  simpa only [Fixed,CubicRootPermutation.roots,Multiset.map_add,Multiset.map_singleton] using
    (coefficients_iff one norm).symm

theorem own_fixed (r : Row p) : Fixed p (spectrum r) := by
  obtain ⟨a,b,c,h,A,B,C⟩:=triple r
  rw [h,fixed_iff C]
  constructor
  · rw [←add_pow_char,←add_pow_char,←A,PrimeFactors.LucasNormExactCount.frobBase]
  · simp only [←inv_pow,←add_pow_char,←B,PrimeFactors.LucasNormExactCount.frobBase]

theorem realize {a b c : Ext p} (norm : a*b*c=1)
    (fix : Fixed p (CubicRootPermutation.roots a b c)) :
    ∃r : Row p, spectrum r=CubicRootPermutation.roots a b c := by
  obtain ⟨A,B⟩:=(fixed_iff norm p).mp fix
  obtain ⟨r,R⟩:=PrimeFactors.LucasNormExactCount.descent (a+b+c) (by simpa only [add_pow_char] using A)
  obtain ⟨s,S⟩:=PrimeFactors.LucasNormExactCount.descent (a⁻¹+b⁻¹+c⁻¹) (by simpa only [add_pow_char,inv_pow] using B)
  obtain ⟨x,y,z,h,X,Y,Z⟩:=triple (r,s)
  exact ⟨(r,s),h.trans ((coefficients_iff norm Z).mp ⟨X.symm.trans R,Y.symm.trans S⟩)⟩

theorem order_dvd {r : Row p} {k : ℕ} (kp : 0<k) (fix : Fixed k (spectrum r)) :
    ∀x∈spectrum r, orderOf x∣k^6-1 := by
  obtain ⟨a,b,c,h,_,_,one⟩:=triple r
  rw [h] at fix ⊢
  have data:=(fixed_iff one k).mp fix
  exact order_six kp one data.1 data.2

/-- Two local literal readings are equivalent to returning the multiset
with all multiplicities. This includes characteristics two and three. -/
theorem readings (r s : ℤ) (k : ℕ) :
    Fixed k (spectrum ((r:ZMod p),(s:ZMod p))) ↔
    moment r s k ≡ r [ZMOD p] ∧ moment s r k ≡ s [ZMOD p] := by
  obtain ⟨a,b,c,h,A,B,C⟩:=triple ((r:ZMod p),(s:ZMod p))
  simp only [map_intCast] at A B
  have r1:=from_roots a b c r s A (B.trans (PrimeFactors.CubicRootPermutation.pairs C)) C k
  have norm : a⁻¹*b⁻¹*c⁻¹=1:=by rw [←mul_inv,←mul_inv,C,inv_one]
  have divsum : (r:Ext p)=a⁻¹*b⁻¹+a⁻¹*c⁻¹+b⁻¹*c⁻¹:=by
    simpa only [inv_inv] using A.trans (by simpa only [inv_inv] using PrimeFactors.CubicRootPermutation.pairs norm)
  have r2:=from_roots a⁻¹ b⁻¹ c⁻¹ s r B divsum norm k
  have lift (u v : ℤ) : (u:Ext p)=(v:Ext p) ↔ u ≡ v [ZMOD p] := by
    rw [←ZMod.intCast_eq_intCast_iff]
    simpa only [map_intCast] using ((algebraMap (ZMod p) (Ext p)).injective.eq_iff
      (a:=(u:ZMod p)) (b:=(v:ZMod p)))
  rw [h,fixed_iff C,←lift,←lift,r1,r2,A,B]
  simp only [inv_pow]

end PrimeFactors.CubicFixedSpectra
