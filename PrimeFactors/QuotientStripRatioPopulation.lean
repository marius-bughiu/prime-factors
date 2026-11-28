import PrimeFactors.QuotientStripRealFirst

/-!
# Uniform population of possible first multipliers in a ratio interval

Fix the positive product and allow the balanced factor coordinates to be real.
For any placement of an interval of width 2⁻ᵗ in [1,2] with t≤338, more than
2^(668-t) distinct multipliers have their center strictly inside the interval
at 2,048 bits. Each can be first for its own coordinates of the same product.
-/
namespace PrimeFactors.QuotientStripRatioPopulation
open Finset QuotientStripRealFirst QuotientStripSupportPopulation

set_option exponentiation.threshold 4096

/-- Possible first multipliers with a strictly interior factor ratio. -/
noncomputable def possibleIn (N L U : ℝ) (r : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 r).filter fun k => ∃ x y : ℝ, 0<x ∧ x≤y ∧ y≤2*x ∧ x*y=N ∧
    L<y/x ∧ y/x<U ∧ (∃ a b : ℕ, a*b=k ∧ a.Coprime b ∧ admitted N r x y a b) ∧
    ∀ u v : ℕ, 0<u → 0<v → u*v<k → ¬admitted N r x y u v

/-- The successive integer half-numerators strictly above the lower endpoint. -/
private noncomputable def half (L : ℝ) (b i : ℕ) : ℕ := ⌊L*b/2⌋₊+1+i

private theorem half_spec {L U : ℝ} {Q b M i : ℕ} (lower : 1≤L) (upper : U≤2)
    (width : (M:ℝ)≤(U-L)*Q) (pos : L<U) (big : 2*Q<b) (inside : i<M) :
    0<half L b i ∧ half L b i<b ∧ L*b<2*(half L b i:ℝ) ∧ 2*(half L b i:ℝ)<U*b := by
  have bpos : (0:ℝ)<b := by exact_mod_cast (by omega : 0<b)
  have Lpos : 0≤L := by linarith
  have f0 := Nat.floor_le (show 0≤L*(b:ℝ)/2 by positivity)
  have f1 := Nat.lt_floor_add_one (L*(b:ℝ)/2)
  have eqn : (half L b i : ℝ) = (⌊L*b/2⌋₊:ℕ)+1+(i:ℝ) := by
    dsimp only [half]; push_cast; rfl
  have im : (i:ℝ)+1≤M := by exact_mod_cast inside
  have qb : 2*(Q:ℝ)<b := by exact_mod_cast big
  have wide := mul_lt_mul_of_pos_left qb (sub_pos.mpr pos)
  have before : L*b < 2*(half L b i:ℝ) := by linarith only [eqn,f1,Nat.cast_nonneg (α:=ℝ) i]
  have after : 2*(half L b i:ℝ)<U*b := by
    nlinarith only [eqn,im,width,wide,f0]
  have sb : (half L b i:ℝ)<b := by
    linarith only [after,mul_le_mul_of_nonneg_right upper bpos.le]
  exact ⟨by unfold half; omega, by exact_mod_cast sb, before, after⟩

private theorem shell {b : ℕ} (hb : b∈primesIn (2^339) (2^340)) :
    b.Prime ∧ 2<b ∧ 2*2^338<b ∧ b≤2^340 := by
  obtain ⟨range,prime⟩ := mem_filter.mp hb
  obtain ⟨lo,hi⟩ := mem_Ioc.mp range
  exact ⟨prime,(by decide +kernel : 2≤2^339).trans_lt lo,
    (by decide +kernel : 2*2^338=2^339) ▸ lo, hi⟩

attribute [local irreducible] primesIn

/-- At each prime denominator, M evenly spaced numerators fit inside the
open interval. Their products identify both weights uniquely. -/
private theorem count_from {N L U : ℝ} {r M : ℕ} (P : Finset ℕ)
    (members : ∀ b∈P, b.Prime ∧ 2<b ∧ 2*2^338<b ∧ b≤2^340) (np : 0<N) (lower : 1≤L) (upper : U≤2)
    (cap : 2^681≤r) (mp : 0<M) (width : (M:ℝ)≤(U-L)*2^338) :
    P.card*M ≤ (possibleIn N L U r).card := by
  classical
  let f (z : ℕ×ℕ) := (2*half L z.1 z.2)*z.1
  let S := P ×ˢ range M
  have spread : L<U := by
    have positive : 0<(U-L)*(2:ℝ)^338 := (show (0:ℝ)<M by exact_mod_cast mp).trans_le width
    exact sub_pos.mp ((mul_pos_iff_of_pos_right (by positivity)).mp positive)
  have bounds (b i : ℕ) (hb : b∈P) (hi : i<M) := half_spec (Q:=2^338) lower upper
    (by exact_mod_cast width) spread (members b hb).2.2.1 hi
  have inj : Set.InjOn f (S : Set (ℕ×ℕ)) := by
    intro x hx y hy equal
    obtain ⟨xb,xi⟩ := mem_product.mp hx
    obtain ⟨yb,yi⟩ := mem_product.mp hy
    have xp := members x.1 xb
    have yp := members y.1 yb
    have xs := bounds x.1 x.2 xb (mem_range.mp xi)
    have ys := bounds y.1 y.2 yb (mem_range.mp yi)
    obtain ⟨xy,ss⟩ := unique_pair xp.1 yp.1 xp.2.1 yp.2.1 xs.1 xs.2.1 ys.1 ys.2.1 equal
    refine Prod.ext xy ?_
    dsimp only [half] at ss
    rw [xy] at ss
    omega
  have sub : S.image f ⊆ possibleIn N L U r := by
    intro k hk
    obtain ⟨⟨b,i⟩,h,eqn⟩ := mem_image.mp hk
    obtain ⟨hb,hi⟩ := mem_product.mp h
    obtain ⟨prime,bl,_,bu⟩ := members b hb
    let s := half L b i
    obtain ⟨sp,sb,left,right⟩ := bounds b i hb (mem_range.mp hi)
    change 0<s at sp
    change s<b at sb
    change L*b<2*(s:ℝ) at left
    change 2*(s:ℝ)<U*b at right
    have bp : 0<b := by omega
    have br : (0:ℝ)<b := by exact_mod_cast bp
    have ba : b≤2*s := by
      exact_mod_cast (le_mul_of_one_le_left br.le lower).trans left.le
    have ab : 2*s≤2*b := by omega
    have cop : (2*s).Coprime b := by
      apply Nat.Coprime.symm
      apply prime.coprime_iff_not_dvd.mpr
      intro dv
      rcases prime.dvd_mul.mp dv with two | small
      · exact (not_le.mpr bl) (Nat.le_of_dvd (by decide : 0<2) two)
      · exact (not_le.mpr sb) (Nat.le_of_dvd sp small)
    have pos : 0<(2*s)*b := by positivity
    have upperK : (2*s)*b≤r := calc
      _ ≤ (2*2^340)*2^340 := Nat.mul_le_mul (ab.trans (Nat.mul_le_mul_left 2 bu)) bu
      _ = 2^681 := by decide +kernel
      _ ≤ r := cap
    obtain ⟨xp,ord,bal,prod,_,_,rat,_,target,earlier⟩ := centered np pos upperK ba ab cop
    change (2*s)*b=k at eqn
    subst k
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨pos,upperK⟩,_,_,xp,ord,bal,prod,?_,?_,⟨_,_,rfl,cop,target⟩,?_⟩
    · rw [rat]; apply (lt_div_iff₀ br).mpr; exact_mod_cast left
    · rw [rat]; apply (div_lt_iff₀ br).mpr; exact_mod_cast right
    · exact fun u v up vp h => (earlier u v up vp h).2
  calc
    P.card*M = (S.image f).card := by rw [card_image_of_injOn inj,card_product,card_range]
    _ ≤ _ := card_le_card sub

/-- This finite lower bound applies to every placement of the ratio interval
inside [1,2]. The hypothesis allows any positive integer number of half-numerators. -/
theorem uniform {N L U : ℝ} {r M : ℕ} (np : 0<N) (lower : 1≤L) (upper : U≤2)
    (cap : 2^681≤r) (mp : 0<M) (width : (M:ℝ)≤(U-L)*2^338) :
    2^330*M < (possibleIn N L U r).card :=
  (Nat.mul_lt_mul_of_pos_right prime_count mp).trans_le
    (count_from _ (fun _ hb => shell hb) np lower upper cap mp width)

/-- For every 2,048-bit input with the ordinary cube-root cap, an interval of
width at least 2⁻ᵗ in [1,2] leaves >2^(668-t) distinct possible first weights.
The real coordinates realizing different weights may differ at the same N. -/
theorem uniform_dyadic {N r t : ℕ} {L U : ℝ} (lo : 2^2047≤N) (top : N<(r+1)^3)
    (lower : 1≤L) (upper : U≤2) (precision : t≤338) (width : 1/(2:ℝ)^t≤U-L) :
    2^(668-t) < (possibleIn (N:ℝ) L U r).card := by
  have np : 0<N := (pow_pos (by decide : 0<2) 2047).trans_le lo
  have cap : 2^681≤r := (by decide +kernel : 2^681≤2^682).trans (cube_cap lo top)
  have exponent : t+(338-t)=338 := by omega
  have prod : (2:ℝ)^t*2^(338-t)=2^338 := by rw [←pow_add,exponent]
  have amount : ((2^(338-t):ℕ):ℝ)≤(U-L)*2^338 := by
    push_cast
    have raw := mul_le_mul_of_nonneg_right width (show 0≤(2:ℝ)^338 by positivity)
    calc
      (2:ℝ)^(338-t) = (1/(2:ℝ)^t)*2^338 := by rw [←prod]; field_simp
      _ ≤ _ := raw
  have total := uniform (N:=(N:ℝ)) (r:=r) (by exact_mod_cast np) lower upper cap
    (pow_pos (by decide : 0<2) (338-t)) amount
  rwa [←pow_add,show 330+(338-t)=668-t by omega] at total

end PrimeFactors.QuotientStripRatioPopulation
