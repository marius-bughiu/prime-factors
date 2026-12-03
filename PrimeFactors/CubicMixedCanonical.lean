import PrimeFactors.CubicDiscriminantPopulation

/-! The mixed quadratic-field spectra are exactly the matching canonical
coefficient rows, with two conjugate non-base seeds for each row. -/
namespace PrimeFactors.CubicMixedCanonical

open Finset CubicIrreducibleFamily CubicDiscriminantGate CubicDiscriminantPopulation
open CubicMixedPermutationCount CubicPermutationTypeCoverage
open scoped Classical
open private mem_seed twice_field base PrimeFactors.CubicMixedPermutationCount.norm from PrimeFactors.CubicMixedPermutationCount
open private PrimeFactors.CubicRegularCoefficientCount.bag PrimeFactors.CubicRegularCoefficientCount.triple
  PrimeFactors.CubicRegularCoefficientCount.coefficients from PrimeFactors.CubicRegularCoefficientCount
open private pairs from PrimeFactors.CubicRootPermutation
open private descent frobBase from PrimeFactors.LucasNormExactCount

variable {p q : ℕ} [Fact p.Prime]

noncomputable def mixedRows (p q : ℕ) [Fact p.Prime] : Finset (Row p) :=
  (regularRows p q).filter Mixed

abbrev Quad (p : ℕ) [Fact p.Prime] := GaloisField p 2

noncomputable instance quadraticFintype (p : ℕ) [Fact p.Prime] : Fintype (Quad p) :=
  Fintype.ofFinite _

private theorem size : Fintype.card (Quad p)=p^2:=by
  rw [←Nat.card_eq_fintype_card];exact GaloisField.card p 2 (by decide)

noncomputable def liftRow (r : Row p) : Quad p × Quad p :=
  (algebraMap (ZMod p) (Quad p) r.1,algebraMap (ZMod p) (Quad p) r.2)

private theorem injective : Function.Injective (liftRow (p:=p)) := fun _ _ h=>
  Prod.ext ((algebraMap _ (Quad p)).injective (congrArg Prod.fst h))
    ((algebraMap _ (Quad p)).injective (congrArg Prod.snd h))

private noncomputable def embed : Quad p →ₐ[ZMod p] Ext p := IsAlgClosed.lift

private theorem descend {x : Quad p} (fix : x^p=x) : ∃a : ZMod p,algebraMap _ (Quad p) a=x := by
  let e:=embed (p:=p)
  obtain ⟨a,ha⟩:=descent (e x) (by rw [←map_pow,fix])
  exact ⟨a,e.injective ((e.commutes a).trans ha)⟩

private theorem realized {u : (Quad p)ˣ} (nb : u^p≠u) :
    ∃r : Row p, Mixed r ∧ liftRow r=coefficient p u := by
  let f:=algebraMap (ZMod p) (Quad p)
  let y:Quad p:=u
  let z:=y^p
  have yp : 1<p:=(Fact.out : p.Prime).one_lt
  have inv : z^p=y:=twice_field yp size u
  have yz : y≠z:=fun eq=>nb (Units.ext eq.symm)
  obtain ⟨b,hb⟩:=descend (x:=y+z) (by rw [add_pow_char,inv,add_comm])
  obtain ⟨c,hc⟩:=descend (x:=y*z) (by rw [mul_pow,inv,mul_comm])
  have yn : y≠0:=u.ne_zero
  have zn : z≠0:=pow_ne_zero _ yn
  have cn : c≠0:=by intro zero;rw [zero,map_zero] at hc;exact (mul_ne_zero yn zn) hc.symm
  have non : ¬∃w : ZMod p,w^2-b*w+c=0:=by
    rintro ⟨w,hw⟩
    have eq:=congrArg f hw
    simp only [map_add,map_sub,map_mul,map_pow,map_zero] at eq
    change f b=y+z at hb
    change f c=y*z at hc
    rw [hb,hc] at eq
    have div : (f w-y)*(f w-z)=0:=by linear_combination eq
    have bw : (f w)^p=f w:=by rw [←map_pow,ZMod.pow_card]
    rcases mul_eq_zero.mp div with l|r
    · have h:=sub_eq_zero.mp l;rw [h] at bw;exact yz bw.symm
    · have h:=sub_eq_zero.mp r;rw [h,inv] at bw;exact yz bw
  refine ⟨make b c,⟨b,c,cn,rfl,non⟩,Prod.ext ?_ ?_⟩
  · change f (b+c⁻¹)=(y*z)⁻¹+y+z
    rw [map_add,map_inv₀,hb,hc];abel
  · change f (c+b*c⁻¹)=((y*z)⁻¹)⁻¹+y⁻¹+z⁻¹
    rw [map_add,map_mul,map_inv₀,hb,hc,inv_inv]
    field_simp [yn,zn];ring

/-- This equality of multiroot sets holds independently of the partner exponent. -/
private theorem bag_eq {r : Row p} {u : (Quad p)ˣ} (coef : liftRow r=coefficient p u) :
    PrimeFactors.CubicRegularCoefficientCount.bag r=
      CubicRootPermutation.roots (embed (linear p u)) (embed (u:Quad p)) (embed ((u:Quad p)^p)) := by
  let e:=embed (p:=p)
  let f:=algebraMap (ZMod p) (Quad p)
  obtain ⟨a,b,c,bagH⟩:=PrimeFactors.CubicRegularCoefficientCount.triple r
  obtain ⟨A,B,C⟩:=PrimeFactors.CubicRegularCoefficientCount.coefficients bagH
  obtain ⟨S,T⟩:=Prod.ext_iff.mp coef
  change f r.1=linear p u+(u:Quad p)+(u:Quad p)^p at S
  change f r.2=(linear p u)⁻¹+(u:Quad p)⁻¹+((u:Quad p)^p)⁻¹ at T
  have eqS:=congrArg e S
  have eqT:=congrArg e T
  simp only [f,e.commutes,map_add,map_inv₀,A,B] at eqS eqT
  have prod : e (linear p u)*e (u:Quad p)*e ((u:Quad p)^p)=1:=by rw [←map_mul,←map_mul,PrimeFactors.CubicMixedPermutationCount.norm,map_one]
  rw [bagH]
  exact (CubicRootPermutation.coefficients_iff prod C).mp ⟨eqS,(pairs C).trans eqT⟩

private theorem match_seed {r : Row p} {q : ℕ} (lt : p<q) {u : (Quad p)ˣ} (nb : u^p≠u)
    (coef : liftRow r=coefficient p u) :
    r∈regularRows p q ↔ u∈seeds (Quad p)ˣ p q := by
  let e:=embed (p:=p)
  let x:=linear p u
  let y:Quad p:=u
  let z:=y^p
  have po:=(Fact.out : p.Prime).one_lt
  have yz : y≠z:=fun h=>nb (Units.ext h.symm)
  have back : z^p=y:=twice_field po size u
  have fix : x^p=x:=base po size u
  have xy : x≠y:=by intro h;rw [h] at fix;exact yz fix.symm
  have xz : x≠z:=by intro h;rw [h,back] at fix;exact yz fix
  have setEq : roots r={e x,e y,e z}:=by
    change (PrimeFactors.CubicRegularCoefficientCount.bag r).toFinset=_
    rw [bag_eq coef];simp [CubicRootPermutation.roots,x,y,z,e]
  have three : (roots r).card=3:=card_eq_three.mpr ⟨e x,e y,e z,
    fun eq=>xy (e.injective eq),fun eq=>xz (e.injective eq),fun eq=>yz (e.injective eq),setEq⟩
  simp only [regularRows,mem_filter,mem_univ,true_and,three,true_and]
  constructor
  · intro per
    have maps : (e y)^q∈roots r:=per ▸ mem_image_of_mem (·^q) (by rw [setEq];simp)
    rw [setEq,←map_pow] at maps
    simp only [mem_insert,mem_singleton] at maps
    apply (mem_seed po lt u).mpr
    refine ⟨?_,nb⟩
    rcases maps with bad|self|swap
    · have badF:=e.injective bad
      have other : z^q=x:=by
        change (y^p)^q=x
        rw [←pow_mul,Nat.mul_comm,pow_mul,badF,fix]
      have inj:=injOn_of_card_image_eq (congrArg Finset.card per)
      have same : (e y)^q=(e z)^q:=by rw [←map_pow,←map_pow,badF,other]
      exact False.elim (yz (e.injective (inj (by rw [setEq];simp) (by rw [setEq];simp) same)))
    · exact Or.inl (Units.ext (e.injective self))
    · exact Or.inr (Units.ext (e.injective swap))
  · intro hit
    have multi:=(permutes_iff po lt size u nb).mpr hit
    rw [setEq]
    have same := congrArg (fun m : Multiset (Quad p) => (m.map e).toFinset) multi
    simpa [CubicRootPermutation.roots,Finset.image_insert,Finset.image_singleton,map_pow,x,y,z,e] using same

/-- The identity exponent p² on the quadratic field exhausts all mixed
rows. Equality of the two independently counted populations gives
surjectivity without choosing an embedding inverse on each root. -/
private theorem full (odd : p≠2) :
    (negative p).image liftRow=spectra (Quad p) p (p^2) := by
  let pp : p.Prime:=Fact.out
  have grow : p<p^2:=by nlinarith only [pp.one_lt,Nat.mul_le_mul_right p pp.two_le]
  have sub : spectra (Quad p) p (p^2)⊆(negative p).image liftRow:=by
    intro w hw
    obtain ⟨u,hu,rfl⟩:=mem_image.mp hw
    obtain ⟨r,hr,lift⟩:=realized ((mem_seed pp.one_lt grow u).mp hu).2
    exact mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,(mixed_iff odd r).mp hr⟩,lift⟩
  apply (eq_of_subset_of_card_le sub ?_).symm
  rw [card_image_of_injective _ injective,negative_count odd]
  have exactC:=CubicMixedPermutationCount.exact_count pp.one_lt grow (size (p:=p))
  have A : p^2-p=(p-1)*p:=by
    obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero pp.ne_zero
    simp only [Nat.succ_sub_one];apply Nat.sub_eq_of_eq_add;simp only [Nat.succ_eq_add_one];ring
  have B : p^2-1=(p-1)*(p+1):=by
    obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero pp.ne_zero
    simp only [Nat.succ_sub_one];apply Nat.sub_eq_of_eq_add;simp only [Nat.succ_eq_add_one];ring
  have fixed : (p-1).gcd (p^2-1)=p-1:=Nat.gcd_eq_left (B ▸ dvd_mul_right ..)
  have both : (p^2-p).gcd (p^2-1)=p-1:=by
    rw [A,B,Nat.gcd_mul_left,show p.gcd (p+1)=1 from Nat.coprime_self_add_right.mpr (by simp),mul_one]
  rw [fixed,both,Nat.gcd_self] at exactC
  obtain ⟨k,hk⟩:=pp.odd_of_ne_two odd
  have half : (p-1)/2=k:=by omega
  have scale : 2*(p*k)+(p-1)=p^2-1:=by rw [hk];simp only [Nat.add_sub_cancel];apply Nat.eq_sub_of_add_eq;ring
  rw [half]
  omega

/-- Each matching mixed base-field row becomes exactly one of the
quadratic-field spectra upon inclusion of its two coefficients. -/
theorem canonical_spectra (odd : p≠2) (lt : p<q) :
    (mixedRows p q).image liftRow=spectra (Quad p) p q := by
  let pp : p.Prime:=Fact.out
  have grow : p<p^2:=by nlinarith only [pp.one_lt,Nat.mul_le_mul_right p pp.two_le]
  ext w
  constructor
  · intro h
    obtain ⟨r,mem,rfl⟩:=mem_image.mp h
    obtain ⟨reg,mix⟩:=mem_filter.mp mem
    have rneg : r∈negative p:=mem_filter.mpr ⟨mem_univ _,(mixed_iff odd _).mp mix⟩
    have complete := full odd ▸ mem_image_of_mem liftRow rneg
    change liftRow r∈spectra (Quad p) p (p^2) at complete
    obtain ⟨u,hu,coef⟩:=mem_image.mp complete
    have nb:=((mem_seed pp.one_lt grow u).mp hu).2
    exact mem_image.mpr ⟨u,(match_seed lt nb coef.symm).mp reg,coef⟩
  · intro h
    obtain ⟨u,hu,rfl⟩:=mem_image.mp h
    have nb:=((mem_seed pp.one_lt lt u).mp hu).2
    obtain ⟨r,mix,coef⟩:=realized nb
    exact mem_image.mpr ⟨r,mem_filter.mpr ⟨(match_seed lt nb coef).mpr hu,mix⟩,coef⟩

theorem exact_count (odd : p≠2) (lt : p<q) :
    2*(mixedRows p q).card+2*((p-1).gcd (q-1))=
      (q-1).gcd (p^2-1)+(q-p).gcd (p^2-1) := by
  rw [←card_image_of_injective _ injective,canonical_spectra odd lt]
  exact CubicMixedPermutationCount.exact_count (Fact.out : p.Prime).one_lt lt size

/-- The counted objects are actual coefficient pairs. Each has two
quadratic conjugate witnesses in the original finite-field seed set. -/
theorem twice_rows (odd : p≠2) (lt : p<q) :
    2*(mixedRows p q).card=(seeds (Quad p)ˣ p q).card := by
  have sc:=seed_count (G:=(Quad p)ˣ) (Fact.out : p.Prime).one_lt lt (by rw [Fintype.card_units,size])
  have rc:=exact_count odd lt
  omega

open private partner swap_code from PrimeFactors.CubicMixedPermutationCount

/-- For an individual canonical row the complete set of seeds is the
two-element Frobenius orbit, not just a population identity. -/
theorem row_fiber (odd : p≠2) (lt : p<q) {r : Row p} (member : r∈mixedRows p q) :
    ∃u∈seeds (Quad p)ˣ p q, u^p≠u ∧
        ((seeds (Quad p)ˣ p q).filter fun v=>coefficient p v=liftRow r)={u,u^p} := by
  have po:=(Fact.out : p.Prime).one_lt
  have w:=mem_image_of_mem liftRow member
  rw [canonical_spectra odd lt] at w
  obtain ⟨u,hu,coef⟩:=mem_image.mp w
  refine ⟨u,hu,((mem_seed po lt u).mp hu).2,?_⟩
  ext v
  simp only [mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hv,cv⟩
    have same := (CubicRootPermutation.coefficients_iff (PrimeFactors.CubicMixedPermutationCount.norm p u)
      (PrimeFactors.CubicMixedPermutationCount.norm p v)).mp (Prod.ext_iff.mp (cv.trans coef.symm))
    have mem : (v:Quad p)∈CubicRootPermutation.roots (linear p u) (u:Quad p) ((u:Quad p)^p):=by
      rw [←same];simp [CubicRootPermutation.roots]
    simp only [CubicRootPermutation.roots,Multiset.mem_add,Multiset.mem_singleton] at mem
    rcases mem with (lin|self)|other
    · have h:=base po size u;rw [←lin] at h
      exact False.elim (((mem_seed po lt v).mp hv).2 (Units.ext h))
    · exact Or.inl (Units.ext self)
    · exact Or.inr (Units.ext other)
  · rintro (rfl|rfl)
    · exact ⟨hu,coef⟩
    · exact ⟨partner po lt size hu,(swap_code po size u).trans coef⟩

end PrimeFactors.CubicMixedCanonical
