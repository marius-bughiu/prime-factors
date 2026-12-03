import PrimeFactors.CubicHasseCMCoverage
import PrimeFactors.PrimeResidueExceptionalSet

/-! Exact count of unit residues on which every CM field agrees. -/
noncomputable section
namespace PrimeFactors.CubicHasseCMCoverageCount

open Finset CubicHasseCMCoverage
open scoped Classical

instance : NeZero modulus := ⟨by decide +kernel⟩

private abbrev S (m : ℕ) [NeZero m] := PrimeResidueExceptionalSet.squares (univ : Finset (ZMod m)ˣ)

private lemma mem_squares {m : ℕ} [NeZero m] (u : (ZMod m)ˣ) :
    u∈S m ↔ IsSquare (u:ZMod m) := by
  constructor
  · intro mem
    obtain ⟨v,_,eq⟩:=mem_image.mp mem
    exact ⟨(v:ZMod m),by rw [←eq];simp [pow_two]⟩
  · rintro ⟨x,eq⟩
    have unit : IsUnit x := (IsUnit.mul_iff.mp (eq ▸ u.isUnit)).1
    obtain ⟨v,vx⟩:=unit
    exact mem_image.mpr ⟨v,mem_univ _,Units.ext (by simp [pow_two,vx,eq])⟩

private lemma product {a b : ℕ} [NeZero a] [NeZero b] (co : a.Coprime b) :
    (S (a*b)).card=(S a).card*(S b).card := by
  let e := (Units.mapEquiv (ZMod.chineseRemainder co).toMulEquiv).trans MulEquiv.prodUnits
  have eq : (S (a*b)).map e.toEquiv.toEmbedding=S a ×ˢ S b := by
    ext z
    constructor
    · intro mem
      obtain ⟨u,um,rfl⟩:=mem_map.mp mem
      obtain ⟨v,_,rfl⟩:=mem_image.mp um
      change e (v^2)∈S a ×ˢ S b
      rw [map_pow,mem_product]
      exact ⟨mem_image.mpr ⟨(e v).1,mem_univ _,rfl⟩,mem_image.mpr ⟨(e v).2,mem_univ _,rfl⟩⟩
    · intro mem
      obtain ⟨l,r⟩:=mem_product.mp mem
      obtain ⟨u,_,ue⟩:=mem_image.mp l
      obtain ⟨v,_,ve⟩:=mem_image.mp r
      let x:=e.symm (u,v)
      refine mem_map.mpr ⟨x^2,mem_image.mpr ⟨_,mem_univ _,rfl⟩,?_⟩
      change e (x^2)=z
      rw [map_pow,show e x=(u,v) from e.apply_symm_apply _]
      exact Prod.ext ue ve
  simpa only [card_map,card_product] using congrArg card eq

private lemma prime_count (l : ℕ) [Fact l.Prime] (odd : l≠2) :
    (S l).card=(l-1)/2 := by
  have nz : (2:ZMod l)≠0 := by
    intro eq
    have d := (ZMod.natCast_zmod_eq_zero_iff_dvd 2 l).mp eq
    exact odd ((Nat.prime_dvd_prime_iff_eq (Fact.out : l.Prime) Nat.prime_two).mp d)
  have := PrimeResidueExceptionalSet.square_classes (m:=l) nz
  change 2*(S l).card=l.totient at this
  rw [Nat.totient_prime (Fact.out : l.Prime)] at this
  omega

private lemma at_eight : (S 8).card=1 := by
  have squares : ∀u : (ZMod 8)ˣ, u^2=1 := by decide +kernel
  have eq : S 8={1} := by
    ext u
    constructor
    · rintro mem
      obtain ⟨v,_,rfl⟩:=mem_image.mp mem
      simp [squares]
    · intro m
      obtain rfl:=mem_singleton.mp m
      exact mem_image.mpr ⟨1,mem_univ _,one_pow _⟩
  rw [eq,card_singleton]

/-- Every admissible residue v for which u*v is a square. -/
noncomputable def failures (u : (ZMod modulus)ˣ) : Finset (ZMod modulus)ˣ :=
  univ.filter fun v=>IsSquare ((u*v : (ZMod modulus)ˣ):ZMod modulus)

private lemma count_same (u : (ZMod modulus)ˣ) : (failures u).card=(S modulus).card := by
  let e:=Equiv.mulLeft u
  have eq : (failures u).map e.toEmbedding=S modulus := by
    ext y
    obtain ⟨x,rfl⟩:=e.surjective y
    rw [mem_map_equiv,e.symm_apply_apply,mem_squares]
    simp [failures,e]
  simpa only [card_map] using congrArg card eq

private lemma square_count : (S modulus).card=7577955 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 43) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 67) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 163) := ⟨by norm_num⟩
  unfold modulus
  rw [product (a:=8*3*7*11*19*43*67) (b:=163) (by decide +kernel),
    product (a:=8*3*7*11*19*43) (b:=67) (by decide +kernel),
    product (a:=8*3*7*11*19) (b:=43) (by decide +kernel),
    product (a:=8*3*7*11) (b:=19) (by decide +kernel),
    product (a:=8*3*7) (b:=11) (by decide +kernel),
    product (a:=8*3) (b:=7) (by decide +kernel),product (a:=8) (b:=3) (by decide +kernel),at_eight]
  rw [prime_count 3 (by decide),prime_count 7 (by decide),prime_count 11 (by decide),
    prime_count 19 (by decide),prime_count 43 (by decide),prime_count 67 (by decide),prime_count 163 (by decide)]

theorem phi : modulus.totient=3879912960 := by
  unfold modulus
  rw [Nat.totient_mul (m:=8*3*7*11*19*43*67) (n:=163) (by decide +kernel),
    Nat.totient_mul (m:=8*3*7*11*19*43) (n:=67) (by decide +kernel),
    Nat.totient_mul (m:=8*3*7*11*19) (n:=43) (by decide +kernel),
    Nat.totient_mul (m:=8*3*7*11) (n:=19) (by decide +kernel),
    Nat.totient_mul (m:=8*3*7) (n:=11) (by decide +kernel),
    Nat.totient_mul (m:=8*3) (n:=7) (by decide +kernel),Nat.totient_mul (m:=8) (n:=3) (by decide +kernel)]
  norm_num [Nat.totient_prime (by norm_num : Nat.Prime 163),Nat.totient_prime (by norm_num : Nat.Prime 67),
    Nat.totient_prime (by norm_num : Nat.Prime 43),Nat.totient_prime (by norm_num : Nat.Prime 19),
    Nat.totient_prime (by norm_num : Nat.Prime 11),Nat.totient_prime (by norm_num : Nat.Prime 7),
    Nat.totient_prime (by norm_num : Nat.Prime 3),show Nat.totient 8=4 by decide]

/-- Exactly one unit residue out of every 512, in aggregate, gives no
mixed field, independently of the fixed first unit. -/
theorem counts (u : (ZMod modulus)ˣ) :
    (failures u).card=7577955 ∧ 512*(failures u).card=Fintype.card (ZMod modulus)ˣ := by
  rw [count_same,square_count,ZMod.card_units_eq_totient,phi]
  decide +kernel

end PrimeFactors.CubicHasseCMCoverageCount
