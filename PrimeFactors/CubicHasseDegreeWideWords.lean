import PrimeFactors.CubicHasseDegreeWheel
import PrimeFactors.WideResiduePrimeSupply

/-! Independent realization of 483 order bits at one fixed 484-bit
product residue. The bounds on prime counts are explicit analytic inputs. -/
noncomputable section
namespace PrimeFactors.CubicHasseDegreeWideWords
open Finset CubicHasseDegreeDecoder WideResiduePrimeSupply
open private upper_order from PrimeFactors.CubicHasseDegreeWheel
set_option exponentiation.threshold 4096
set_option maxRecDepth 4096
abbrev width := 2^1021
abbrev binary := 2^484
abbrev modulus := 3*binary

/-- The two endpoint inequalities for every reduced class on each of
the two specified bands. -/
def Estimates := ∀a<modulus,a.Coprime modulus → ∀i∈({6,7}:Finset ℕ),
  ∃c : ℝ,BandEndpoints modulus a (i*width) width c

attribute [local irreducible] inBand through

private theorem phi_binary (k : ℕ) : (3*2^(k+1)).totient=2^(k+1) := by
  rw [Nat.totient_mul (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 3 2)),
    Nat.totient_prime_pow_succ Nat.prime_two,Nat.totient_prime (by decide : Nat.Prime 3),pow_succ]
  omega

private theorem from_mass {m a A W d K : ℕ} (phi : m.totient=d)
    (room : (K:ℝ)<(W:ℝ)/(710*(d:ℝ))-26400*2^512)
    (mass : (W:ℝ)/(710*(m.totient:ℝ))-26400*2^512≤((inBand m a A W).card:ℝ)) :
    K<(inBand m a A W).card := by
  rw [phi] at mass
  exact Nat.cast_lt.mp (room.trans_le mass)

private theorem size (input : Estimates) {a i : ℕ} (a_lt : a<modulus) (unit : a.Coprime modulus)
    (side : i=6 ∨ i=7) : 2^526<(inBand modulus a (i*width) width).card := by
  obtain ⟨c,bounds⟩:=input a a_lt unit i (by rcases side with rfl|rfl <;> simp)
  have domain : modulus ≤ i*width := by rcases side with rfl|rfl <;> norm_num [modulus,binary,width]
  have left : 2^1023 ≤ i*width := by rcases side with rfl|rfl <;> norm_num [width]
  have right : i*width+width≤B := by rcases side with rfl|rfl <;> norm_num [width,B]
  have room : ((2^526:ℕ):ℝ)<(width:ℝ)/(710*(binary:ℝ))-26400*2^512 := by
    norm_num [width,binary]
  exact from_mass (phi_binary 483) room (band_lower (by norm_num [modulus,binary]) domain left right bounds)

private theorem cop : Nat.Coprime 3 binary := (by decide : Nat.Coprime 3 2).pow_right _

private theorem lift_class {y : ℕ} (uy : y.Coprime binary) {v : ℕ} (vpos : v=1 ∨ v=2) :
    ∃a<modulus,a.Coprime modulus ∧ a%3=v ∧ a≡y [MOD binary] := by
  let z:=Nat.chineseRemainder cop v y
  have first : z.val%3=v:=Eq.trans (show z.val%3=v%3 from z.property.1) (Nat.mod_eq_of_lt (by omega))
  have unit3 : z.val.Coprime 3:=by
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
    exact fun d=>by have zero:=Nat.mod_eq_zero_of_dvd d;omega
  have unit2 : z.val.Coprime binary:=by
    apply (ZMod.isUnit_iff_coprime ..).mp
    rw [(ZMod.natCast_eq_natCast_iff ..).mpr z.property.2]
    exact (ZMod.isUnit_iff_coprime ..).mpr uy
  exact ⟨z.val,Nat.chineseRemainder_lt_mul cop _ _ (by decide) (by decide),Nat.coprime_mul_iff_right.mpr ⟨unit3,unit2⟩,first,z.property.2⟩

private theorem labels {r d : ℕ} (odd : Odd r) :
    ∃ a b : ℕ,a<modulus ∧ b<modulus ∧ a.Coprime modulus ∧ b.Coprime modulus ∧
      a%3=1 ∧ b%3=2 ∧ b≡2*d+1 [MOD binary] ∧ a*b≡r [MOD binary] := by
  have ur : r.Coprime binary:=Nat.Coprime.pow_right _ odd.coprime_two_right
  have ud : (2*d+1).Coprime binary:=Nat.Coprime.pow_right _ (show Odd (2*d+1) from ⟨d,rfl⟩).coprime_two_right
  let Y:=ZMod.unitOfCoprime r ur*(ZMod.unitOfCoprime (2*d+1) ud)⁻¹
  let y:=(Y:ZMod binary).val
  have val : (y:ZMod binary)=(Y:ZMod binary):=ZMod.natCast_zmod_val _
  have uy : y.Coprime binary:=(ZMod.isUnit_iff_coprime ..).mp (val ▸ Y.isUnit)
  obtain ⟨a,la,ua,ac,ay⟩:=lift_class uy (Or.inl rfl : 1=1 ∨ 1=2)
  obtain ⟨b,lb,ub,bc,bd⟩:=lift_class ud (Or.inr rfl : 2=1 ∨ 2=2)
  refine ⟨a,b,la,lb,ua,ub,ac,bc,bd,(ay.mul bd).trans ?_⟩
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [Nat.cast_mul,val,←ZMod.coe_unitOfCoprime (2*d+1) ud,←Units.val_mul]
  simp [Y,ZMod.coe_unitOfCoprime]

/-- More than 2^526 primes in each band realize the prescribed labels.
Every cross pair has 2,048 bits and exactly the requested order word.
The two prime intervals do not overlap. -/
theorem realization (input : Estimates) {r d : ℕ} (odd : Odd r) (short : d<2^483) :
    ∃ P Q : Finset ℕ,2^526<P.card ∧ 2^526<Q.card ∧ ∀p∈P,∀q∈Q,
      p.Prime ∧ q.Prime ∧ q<p ∧ p%6=5 ∧ q%6=1 ∧ 2^2047≤p*q ∧ p*q<2^2048 ∧
      p*q≡r [MOD binary] ∧ order p q%2^483=d := by
  obtain ⟨a,b,la,lb,ua,ub,ac,bc,bd,prod⟩:=labels (d:=d) odd
  refine ⟨inBand modulus b (7*width) width,inBand modulus a (6*width) width,
    size input lb ub (Or.inr rfl),size input la ua (Or.inl rfl),?_⟩
  intro p hp q hq
  obtain ⟨P,pb,pl,ph⟩:=(mem_band (p:=p) (m:=modulus) (a:=b) (A:=7*width) (W:=width)).mp hp
  obtain ⟨Q,qa,ql,qh⟩:=(mem_band (p:=q) (m:=modulus) (a:=a) (A:=6*width) (W:=width)).mp hq
  have pc : p≡b [MOD modulus]:=Eq.trans pb (Nat.mod_eq_of_lt lb).symm
  have qc : q≡a [MOD modulus]:=Eq.trans qa (Nat.mod_eq_of_lt la).symm
  have oddp:=P.odd_of_ne_two (by dsimp only [width] at pl;omega)
  have oddq:=Q.odd_of_ne_two (by dsimp only [width] at ql;omega)
  have p3 : p%3=2:=Eq.trans (pc.of_dvd (dvd_mul_right ..)) bc
  have q3 : q%3=1:=Eq.trans (qc.of_dvd (dvd_mul_right ..)) ac
  obtain ⟨u,uh⟩:=oddp;obtain ⟨v,vh⟩:=oddq
  have p6 : p%6=5:=by omega
  have q6 : q%6=1:=by omega
  have lower:=Nat.mul_le_mul pl.le ql.le
  have upper:=Nat.mul_le_mul ph qh
  have obs:=upper_order p6 q6 ql (by omega) pl (by omega)
  have ceiling : (7*width+width)*(6*width+width)<2^2048 := by norm_num [width]
  have floor : 2^2047≤(7*width)*(6*width) := by norm_num [width]
  refine ⟨P,Q,by omega,p6,q6,floor.trans lower,upper.trans_lt ceiling,?_,?_⟩
  · rw [Nat.mul_comm p q];exact ((qc.mul pc).of_dvd (dvd_mul_left ..)).trans prod
  · have bits := (pc.of_dvd (dvd_mul_left ..)).trans bd
    change p%2^484=(2*d+1)%2^484 at bits
    rw [Nat.mod_eq_of_lt (by omega : 2*d+1<2^484)] at bits
    rw [obs];omega

/-- The different prime pairs realizing a word give different products. -/
theorem product_count (input : Estimates) {r d : ℕ} (odd : Odd r) (short : d<2^483) :
    ∃ S : Finset ℕ,2^1052<S.card ∧ ∀n∈S,2^2047≤n ∧ n<2^2048 ∧ n≡r [MOD binary] ∧
      ∃p q:ℕ,p.Prime ∧ q.Prime ∧ q<p ∧ p*q=n ∧ p%6=5 ∧ q%6=1 ∧ order p q%2^483=d := by
  obtain ⟨P,Q,pc,qc,data⟩:=realization input odd short
  let mulPair := fun z : ℕ × ℕ => z.1*z.2
  have inj : Set.InjOn mulPair (↑(P ×ˢ Q) : Set (ℕ×ℕ)) := by
    rintro ⟨p,q⟩ a ⟨u,v⟩ b eq
    obtain ⟨pm,qm⟩:=mem_product.mp a
    obtain ⟨um,vm⟩:=mem_product.mp b
    change p*q=u*v at eq
    have pq:=data p pm q qm
    have uv:=data u um v vm
    have suit:=data p pm v vm
    have dvd : p∣u*v := eq ▸ dvd_mul_right p q
    rcases pq.1.dvd_mul.mp dvd with atU|atV
    · have h: p=u := (Nat.prime_dvd_prime_iff_eq pq.1 uv.1).mp atU
      subst u;exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left pq.1.pos eq)
    · exact (suit.2.2.1.ne' ((Nat.prime_dvd_prime_iff_eq pq.1 uv.2.1).mp atV)).elim
  refine ⟨(P ×ˢ Q).image mulPair,?_,?_⟩
  · rw [card_image_of_injOn inj,card_product,show 1052=526+526 by decide,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt pc qc
  · intro n hn
    obtain ⟨⟨p,q⟩,mem,eq⟩:=mem_image.mp hn
    obtain ⟨pm,qm⟩:=mem_product.mp mem
    obtain ⟨pprime,qprime,lt,p6,q6,lo,hi,rem,obs⟩:=data p pm q qm
    change p*q=n at eq
    subst n
    exact ⟨lo,hi,rem,p,q,pprime,qprime,lt,rfl,p6,q6,obs⟩

end PrimeFactors.CubicHasseDegreeWideWords
