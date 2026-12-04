import PrimeFactors.PascalResidueSuffix
import PrimeFactors.WideResiduePrimeSupply

/-! # Simultaneous high-bit and low-bit ambiguity at full factor width

A finite transfer from explicit progression estimates. Product and
observation prefixes stay fixed in two separated prime intervals while
the complete 256-bit observation suffix remains free at each specified
odd 257-bit product ending. -/
namespace PrimeFactors.PascalPrefixPopulation
open Finset WideResiduePrimeSupply FactorSumPascalCoefficient PascalResidueSuffix
open scoped Classical
set_option exponentiation.threshold 16384

abbrev M : ℕ := 2^257
abbrev P : ℕ := 6*2^1021
abbrev Q : ℕ := 7*2^1021
abbrev W : ℕ := 2^800
abbrev K : ℕ := 2^1826

/-- Only the two endpoint pairs in the displayed boxes are needed. -/
def Estimates := ∀ a<M, a.Coprime M → ∀ A∈({P,Q+8}:Finset ℕ), ∃ c : ℝ,BandEndpoints M a A W c

attribute [local irreducible] inBand through

private theorem mass (hyp : Estimates) {a A : ℕ} (a_lt : a<M) (unit : a.Coprime M)
    (side : A=P ∨ A=Q+8) : 2^534<(inBand M a A W).card := by
  obtain ⟨c,bounds⟩ := hyp a a_lt unit A (by rcases side with rfl|rfl <;> simp)
  have size := band_lower (by decide : 3≤M)
    (show M≤A by rcases side with rfl|rfl <;> decide +kernel)
    (show 2^1023≤A by rcases side with rfl|rfl <;> decide +kernel)
    (show A+W≤B by rcases side with rfl|rfl <;> decide +kernel) bounds
  have phi : M.totient=2^256 := by
    change (2^(256+1)).totient=2^256
    rw [Nat.totient_prime_pow_succ Nat.prime_two]; simp
  rw [phi] at size
  exact Nat.cast_lt.mp ((by norm_num [W] : ((2^534:ℕ):ℝ)<(W:ℝ)/(710*((2^256:ℕ):ℝ))-26400*2^512).trans_le size)

/-- A compatible pair of reduced factor residue classes for the two prescribed endings. -/
theorem labels (r c : ℕ) (odd : Odd r) :
    ∃ a b u : ℕ,a<M ∧ b<M ∧ a.Coprime M ∧ b.Coprime M ∧
      a*b≡r [MOD M] ∧ b≡2*u+1 [MOD M] ∧ equation r c u≡0 [ZMOD (2:ℤ)^257] := by
  obtain ⟨t,ht⟩ := (permutation r c 257).surjective 0
  change 4*t^3-(2*((c:ℤ):ZMod M)+1)*t-((r:ℤ):ZMod M)-((c:ℤ):ZMod M)=0 at ht
  push_cast at ht
  let x : ZMod M := 2*t^2-t-c
  let y : ZMod M := 2*t+1
  have pair : x*y=r := by dsimp only [x,y]; linear_combination ht
  have ur : IsUnit (r:ZMod M) := (ZMod.isUnit_iff_coprime ..).mpr (odd.coprime_two_right.pow_right 257)
  have units := (Commute.all x y).isUnit_mul_iff.mp (pair ▸ ur)
  refine ⟨x.val,y.val,t.val,x.val_lt,y.val_lt,?_,?_,?_,?_,?_⟩
  · apply (ZMod.isUnit_iff_coprime ..).mp; simpa only [ZMod.natCast_zmod_val] using units.1
  · apply (ZMod.isUnit_iff_coprime ..).mp; simpa only [ZMod.natCast_zmod_val] using units.2
  · apply (ZMod.natCast_eq_natCast_iff ..).mp; simpa only [Nat.cast_mul,ZMod.natCast_zmod_val] using pair
  · apply (ZMod.natCast_eq_natCast_iff ..).mp; simp [y]
  · suffices h : equation r c t.val≡0 [ZMOD (M:ℤ)] by simpa only [M,Nat.cast_pow,Nat.cast_ofNat] using h
    apply (ZMod.intCast_eq_intCast_iff ..).mp
    simpa [equation,ZMod.natCast_zmod_val] using ht

/-- Every prime pair in the two selected residue classes gives the prescribed observation ending. -/
theorem suffix {p q r c u : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p)
    (product : p*q≡r [MOD M]) (ending : q≡2*u+1 [MOD M])
    (root : equation r c u≡0 [ZMOD (2:ℤ)^257]) :
    raw (p*q)≡c [MOD 2^256] := by
  have oddq : q=2*(q/2)+1 := by obtain ⟨j,hj⟩:=oq; omega
  have half : q/2≡u [MOD 2^256] := by
    have e : 2*(q/2)+1≡2*u+1 [MOD M] := oddq ▸ ending
    have twice := e.add_right_cancel' 1
    exact Nat.ModEq.mul_left_cancel' (by decide : 2≠0) (by change 2*(q/2)≡2*u [MOD M]; exact twice)
  have hn := product.of_dvd (by decide +kernel : 2^256∣M)
  have zn : (p:ℤ)*q≡r [ZMOD (2:ℤ)^256] := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using Int.natCast_modEq_iff.mpr hn
  have zu : ((q/2:ℕ):ℤ)≡u [ZMOD (2:ℤ)^256] := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using Int.natCast_modEq_iff.mpr half
  have vr := (difference (p*q) c (q/2:ℕ) u 256).mpr zu
  have nstep : equation (p*q) c u≡equation r c u [ZMOD (2:ℤ)^256] :=
    (((Int.ModEq.refl _).sub zn).sub (Int.ModEq.refl _))
  have small := root.of_dvd (pow_dvd_pow (2:ℤ) (by decide : 256≤257))
  have h := vr.trans (nstep.trans small)
  rw [←actual hp hq lt op oq bal] at h
  have eq := (observation_difference (p*q) (q/2:ℕ) c (raw (p*q)) 256).mp h
  apply Int.natCast_modEq_iff.mp
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using eq.symm

private theorem prefixes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pl : P<p) (pu : p≤P+W)
    (ql : Q+8<q) (qu : q≤Q+8+W) :
    2^2047≤p*q ∧ p*q<2^2048 ∧
    (p*q)/K=42*2^216 ∧ raw (p*q)/K=49*2^215 := by
  have floor := Nat.mul_le_mul pl.le ql.le
  have cap := Nat.mul_le_mul pu qu
  have lo : 2^2047≤p*q := (by decide +kernel : 2^2047≤P*(Q+8)).trans floor
  have hi : p*q<2^2048 := cap.trans_lt (by decide +kernel)
  have box : (p*q)/K=42*2^216 := Nat.div_eq_of_lt_le
    ((by decide +kernel : 42*2^216*K≤P*(Q+8)).trans floor)
    (cap.trans_lt (by decide +kernel))
  have dis : P+W≤Q+8 := by decide +kernel
  have sz : Q+8+W≤2*P := by decide +kernel
  have small : 2<P := by decide +kernel
  have LT : p<q := by omega
  have bal : q<2*p := by omega
  have idn := raw_identity hp hq LT (hp.odd_of_ne_two (by omega)) (hq.odd_of_ne_two (by omega)) bal
  have upper := Nat.pow_le_pow_left qu 2
  have lower := Nat.pow_le_pow_left ql.le 2
  have bot : 2*(49*2^215*K)+2*p+3*q≤q^2+2 := calc
    _ ≤ 2*(49*2^215*K)+2*(P+W)+3*(Q+8+W) := by omega
    _ ≤ (Q+8)^2+2 := by decide +kernel
    _ ≤ _ := by omega
  have top : (Q+8+W)^2+2<2*((49*2^215+1)*K) := by decide +kernel
  refine ⟨lo,hi,box,Nat.div_eq_of_lt_le ?_ ?_⟩ <;> omega

private theorem rectangle {X Y : Finset ℕ} {d v : ℕ} {property : ℕ → Prop}
    (left : ∀ p∈X, p.Prime ∧ p≤d) (right : ∀ q∈Y, q.Prime ∧ d<q)
    (wideX : v<X.card) (wideY : v<Y.card)
    (covers : ∀ p∈X, ∀ q∈Y, property (p*q)) :
    ∃ S : Finset ℕ, v*v<S.card ∧ ∀ n∈S, property n := by
  let f := fun z : ℕ×ℕ => z.1*z.2
  have inj : Set.InjOn f (↑(X ×ˢ Y) : Set (ℕ×ℕ)) := by
    rintro ⟨p,q⟩ h₁ ⟨x,y⟩ h₂ eq
    obtain ⟨pp,pl⟩ := left p (mem_product.mp h₁).1
    obtain ⟨xp,_⟩ := left x (mem_product.mp h₂).1
    obtain ⟨yp,yl⟩ := right y (mem_product.mp h₂).2
    change p*q=x*y at eq
    rcases pp.dvd_mul.mp (eq ▸ dvd_mul_right p q) with h|h
    · have he := (Nat.prime_dvd_prime_iff_eq pp xp).mp h
      subst x
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left pp.pos eq)
    · have he := (Nat.prime_dvd_prime_iff_eq pp yp).mp h
      omega
  refine ⟨(X ×ˢ Y).image f,?_,?_⟩
  · rw [card_image_of_injOn inj,card_product]
    exact Nat.mul_lt_mul_of_lt_of_lt wideX wideY
  · intro n hn
    obtain ⟨⟨p,q⟩,mem,rfl⟩ := mem_image.mp hn
    exact covers p (mem_product.mp mem).1 q (mem_product.mp mem).2

/-- Every combination of the two endings occurs on more than 2^1,068
distinct prime products with *the same* two leading 222-bit words. The
stated endpoint bounds are the sole analytic premise. -/
theorem population (hyp : Estimates) (r c : ℕ) (odd : Odd r) :
    ∃ S : Finset ℕ, 2^1068<S.card ∧ ∀n∈S,2^2047≤n ∧ n<2^2048 ∧
      n/K=42*2^216 ∧ raw n/K=49*2^215 ∧ n≡r [MOD M] ∧ raw n≡c [MOD 2^256] ∧
      ∃p q:ℕ,p.Prime ∧ q.Prime ∧ P<p ∧ p≤P+W ∧ Q+8<q ∧ q≤Q+8+W ∧ n=p*q := by
  obtain ⟨a,b,u,al,bl,au,bu,pair,bb,root⟩ := labels r c odd
  have dis : P+W≤Q+8 := by decide +kernel
  have sz : Q+8+W≤2*P := by decide +kernel
  have small : 2<P := by decide +kernel
  rw [show (2:ℕ)^1068=2^534*2^534 by decide +kernel]
  apply rectangle (d:=Q+8) (X:=inBand M a P W) (Y:=inBand M b (Q+8) W)
  · intro p h
    obtain ⟨hp,_,_,upper⟩ := mem_band.mp h
    exact ⟨hp,upper.trans dis⟩
  · intro q h
    obtain ⟨hq,_,lower,_⟩ := mem_band.mp h
    exact ⟨hq,lower⟩
  · exact mass hyp al au (Or.inl rfl)
  · exact mass hyp bl bu (Or.inr rfl)
  · intro p h₁ q h₂
    obtain ⟨pp,pa,pl,pu⟩ := mem_band.mp h₁
    obtain ⟨qp,qb,ql,qu⟩ := mem_band.mp h₂
    have pr := (show p≡a [MOD M] from pa.trans (Nat.mod_eq_of_lt al).symm)
    have qr := (show q≡b [MOD M] from qb.trans (Nat.mod_eq_of_lt bl).symm)
    have pc := (pr.mul qr).trans pair
    have limits := prefixes pp qp pl pu ql qu
    have lt : p<q := (pu.trans dis).trans_lt ql
    have bal : q<2*p := (qu.trans sz).trans_lt (Nat.mul_lt_mul_of_pos_left pl (by decide))
    have op := pp.odd_of_ne_two (small.trans pl).ne'
    have oq := qp.odd_of_ne_two ((small.trans pl).trans lt).ne'
    exact ⟨limits.1,limits.2.1,limits.2.2.1,limits.2.2.2,pc,
      suffix pp qp lt op oq bal pc (qr.trans bb) root, p,q,pp,qp,pl,pu,ql,qu,rfl⟩

end PrimeFactors.PascalPrefixPopulation
