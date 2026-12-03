import PrimeFactors.CubicRegularCoefficientCount
import PrimeFactors.CubicPartnerReadings

/-! Product-only central measurements, their reduction to a local root
permutation, and CRT sampling of both cubic coefficients. -/
namespace PrimeFactors.CubicCoefficientSampling

open Finset CubicIrreducibleFamily CubicRegularCoefficientCount CubicPartnerReadings
open scoped Classical
open private PrimeFactors.CubicRegularCoefficientCount.bag PrimeFactors.CubicRegularCoefficientCount.triple
  PrimeFactors.CubicRegularCoefficientCount.coefficients from PrimeFactors.CubicRegularCoefficientCount
open private PrimeFactors.CubicRootPermutation.pairs from PrimeFactors.CubicRootPermutation

/-- Two congruences at the public product, for integer lifts of both coefficients. -/
def Observed (r s : ℤ) (n : ℕ) : Prop :=
  moment r s n ≡ r [ZMOD n] ∧ moment s r n ≡ s [ZMOD n]

/-- Every passing row induces an actual permutation of its local roots. -/
theorem permutation {p q : ℕ} [Fact p.Prime] {r s : ℤ} (test : Observed r s (p*q)) :
    let row : Row p:=((r:ZMod p),(s:ZMod p))
    (roots row).image (·^q)=roots row := by
  let row : Row p:=((r:ZMod p),(s:ZMod p))
  let f:=algebraMap (ZMod p) (Ext p)
  have reduce {u v : ℤ} (hit : moment u v (p*q) ≡ u [ZMOD (p*q)]) : (moment u v q:Ext p)=(u:Ext p):=by
    have step : moment u v (p*q) ≡ moment u v q [ZMOD p]:=by
      simpa only [mul_one] using local_index u v (Fact.out : p.Prime) q 1
    have hp : moment u v q ≡ u [ZMOD p]:=step.symm.trans (hit.of_dvd (by exact_mod_cast (dvd_mul_right p q)))
    simpa only [map_intCast] using congrArg f ((ZMod.intCast_eq_intCast_iff ..).mpr hp)
  obtain ⟨x,y,z,bagH⟩:=PrimeFactors.CubicRegularCoefficientCount.triple row
  obtain ⟨A,B,C⟩:=PrimeFactors.CubicRegularCoefficientCount.coefficients bagH
  change f (r:ZMod p)=_ at A;change f (s:ZMod p)=_ at B
  rw [map_intCast] at A B
  have invnorm : x⁻¹*y⁻¹*z⁻¹=1:=by rw [←mul_inv,←mul_inv,C,inv_one]
  have IA : (s:Ext p)=x⁻¹+y⁻¹+z⁻¹:=B.trans (PrimeFactors.CubicRootPermutation.pairs C).symm
  have IB : (r:Ext p)=x⁻¹*y⁻¹+x⁻¹*z⁻¹+y⁻¹*z⁻¹:=by
    simpa only [inv_inv] using A.trans (by simpa only [inv_inv] using
      PrimeFactors.CubicRootPermutation.pairs invnorm)
  have F:=(from_roots x y z r s A B C q).symm.trans ((reduce test.1).trans A)
  have I:=(from_roots x⁻¹ y⁻¹ z⁻¹ s r IA IB invnorm q).symm.trans ((reduce test.2).trans IA)
  have pn : x^q*y^q*z^q=1:=by rw [←mul_pow,←mul_pow,C,one_pow]
  have same:=(CubicRootPermutation.coefficients_iff C pn).mp ⟨F,by simpa only [inv_pow] using I⟩
  change ((PrimeFactors.CubicRegularCoefficientCount.bag row).toFinset.image (·^q))=
    (PrimeFactors.CubicRegularCoefficientCount.bag row).toFinset
  rw [bagH]
  calc _ = (CubicRootPermutation.roots (x^q) (y^q) (z^q)).toFinset:=by
          simp [CubicRootPermutation.roots,Finset.image_union]
       _ = _ := congrArg Multiset.toFinset same

noncomputable def tested (n : ℕ) [NeZero n] : Finset (Row n) :=
  univ.filter fun r => Observed r.1.val r.2.val n

/-- CRT applied independently to trace and inverse trace. -/
noncomputable def rowCRT {p q : ℕ} (co : p.Coprime q) : Row (p*q) ≃ Row p × Row q :=
  let e:=(ZMod.chineseRemainder co).toEquiv
  (e.prodCongr e).trans (Equiv.prodProdProdComm ..)

/-- Uniform coefficient pairs conditioned on given local populations. -/
noncomputable def sample {p q : ℕ} (co : p.Coprime q) (L : Finset (Row p)) (R : Finset (Row q)) :=
  (L×ˢR).map (rowCRT co).symm.toEmbedding

theorem sample_card {p q : ℕ} (co : p.Coprime q) (L : Finset (Row p)) (R : Finset (Row q)) :
    (sample co L R).card=L.card*R.card:=by rw [sample,card_map,card_product]

private theorem left_cast {p q : ℕ} [NeZero (p*q)] (co : p.Coprime q) (u : Row (p*q)) :
    (rowCRT co u).1=((u.1.val:ZMod p),(u.2.val:ZMod p)) := by
  let e:=ZMod.chineseRemainder co
  have red (z : ZMod (p*q)) : (e z).1=(z.val:ZMod p):=by
    have h:=congrArg Prod.fst (map_natCast e z.val)
    rwa [ZMod.natCast_zmod_val] at h
  exact Prod.ext (red _) (red _)

theorem sample_bound {p q : ℕ} [Fact p.Prime] [NeZero (p*q)] (co : p.Coprime q)
    (L R : Finset _) (U : Finset (Row p))
    (encloses : ∀r∈L, (roots r).image (·^q)=roots r → r∈U) :
    ((sample co L R) ∩ tested (p*q)).card≤U.card*R.card := by
  rw [←card_product]
  apply card_le_card_of_injOn (rowCRT co)
  · intro r hr
    obtain ⟨u,mem,hu⟩:=mem_map.mp (mem_inter.mp hr).1
    have proj : rowCRT co r=u:=by rw [←hu];exact Equiv.apply_symm_apply ..
    have joined:=mem_product.mp mem
    have hit:=(mem_filter.mp (mem_inter.mp hr).2).2
    have image:=permutation (p:=p) (q:=q) hit
    simp only [Int.cast_natCast] at image
    rw [←left_cast co r,proj] at image
    rw [proj];exact mem_product.mpr ⟨encloses _ joined.1 image,joined.2⟩
  · exact (rowCRT co).injective.injOn

end PrimeFactors.CubicCoefficientSampling
