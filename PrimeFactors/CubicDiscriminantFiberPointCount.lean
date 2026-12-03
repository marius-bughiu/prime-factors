import PrimeFactors.CubicDiscriminantFiberDistribution
import PrimeFactors.CubicDiscriminantFiberCRT

/-! The complete elliptic point count and independence of both fiber
sizes under a uniform trace modulo the product. -/
namespace PrimeFactors.CubicDiscriminantFiberPointCount

open Finset CubicDiscriminantFiber CubicDiscriminantFiberCurve CubicDiscriminantFiberDistribution
open scoped Classical
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

/-- Affine equation x³+t²=1 together with the point at infinity. -/
noncomputable def points (p : ℕ) [Fact p.Prime] :=
  1+(univ.filter fun z : ZMod p×ZMod p=>z.1^3+z.2^2=1).card

private theorem axes (op : p≠2) : points p=(curve p).card+3+Nat.gcd 3 (p-1) := by
  let W:=(univ:Finset (ZMod p)).filter fun z=>z^3=1
  let U:=univ.filter fun u : (ZMod p)ˣ=>u^3=1
  have wu : W=U.image Units.val := by
    ext x
    simp only [W,U,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro h
      have nz : x≠0:=by rintro rfl;simp at h
      exact ⟨Units.mk0 x nz,Units.ext h,rfl⟩
    · rintro ⟨u,h,rfl⟩;exact congrArg Units.val h
  have wc : W.card=Nat.gcd 3 (p-1):=by
    rw [wu,card_image_of_injective _ (fun _ _ h=>Units.ext h)]
    simpa only [U,ZMod.card_units] using FrobeniusFixedCounts.cyclic_count (ZMod p)ˣ 3
  let V:=({0}:Finset (ZMod p))×ˢ({1,-1}:Finset (ZMod p))
  let H:=W×ˢ({0}:Finset (ZMod p))
  let C:=curve p
  have shape : (univ.filter fun z : ZMod p×ZMod p=>z.1^3+z.2^2=1)=(C∪H)∪V:=by
    ext z;rcases z with ⟨x,t⟩
    simp only [C,H,V,W,curve,mem_filter,mem_univ,true_and,mem_union,mem_product,
      mem_singleton,mem_insert]
    constructor
    · intro h
      by_cases nx:x=0
      · right;refine ⟨nx,?_⟩
        subst x
        have eq : (t-1)*(t+1)=0:=by change 0^3+t^2=1 at h;linear_combination h
        rcases mul_eq_zero.mp eq with a|b
        · exact Or.inl (sub_eq_zero.mp a)
        · exact Or.inr (by linear_combination b)
      by_cases nt:t=0
      · left;right;exact ⟨by simpa [nt] using h,nt⟩
      · exact Or.inl (Or.inl ⟨nx,nt,h⟩)
    · rintro ((⟨_,_,h⟩|⟨h,ht⟩)|⟨hx,ht⟩)
      · exact h
      · rw [ht,h];ring
      · rw [hx];rcases ht with ht|ht <;> rw [ht] <;> ring
  have ch : Disjoint C H:=by
    apply disjoint_left.mpr
    intro z hz h
    exact (mem_filter.mp hz).2.2.1 (mem_singleton.mp (mem_product.mp h).2)
  have last : Disjoint (C∪H) V:=by
    apply disjoint_left.mpr;intro z hz hv
    have zero:=mem_singleton.mp (mem_product.mp hv).1
    rcases mem_union.mp hz with h|h
    · exact (mem_filter.mp h).2.1 zero
    · have h:=(mem_filter.mp (mem_product.mp h).1).2
      rw [zero] at h;simp at h
  have ne : (1:ZMod p)≠ -1:=by intro eq;exact CubicDiscriminantGate.two_ne op (by linear_combination eq)
  unfold points
  rw [shape,card_union_of_disjoint last,card_union_of_disjoint ch]
  simp only [C,H,V,card_product,card_singleton,card_pair ne,wc,one_mul,mul_one]
  omega

/-- All four frequencies in terms of the Frobenius trace of y²=x³+1.
The variable on the elliptic equation here is minus its usual x-coordinate. -/
theorem frequencies (op : p≠2) (np : p≠3) :
    let n:=fun j=>(bin p j).card
    let e:=Nat.gcd 3 (p-1)
    let t:=(p:ℤ)+1-points p
    3*n 0=points p ∧ 2*(n 1:ℤ)=(p:ℤ)-e+t ∧ n 2=e ∧
    6*(n 3:ℤ)=(p:ℤ)-2-3*e-t := by
  obtain ⟨a,b,c,d⟩:=counts (p:=p) op np
  have point:=axes (p:=p) op
  have pos := (Fact.out : p.Prime).pos
  dsimp only at *;omega

/-- Hasse's theorem for this curve, when supplied, suffices to realize
all four fiber sizes at every prime at least 23. -/
theorem all_sizes (large : 23≤p) (hasse : ((p:ℤ)+1-points p)^2≤4*p) {i : ℕ} (bound : i<4) :
    0<(bin p i).card := by
  obtain ⟨a,b,c,d⟩:=frequencies (p:=p) (by omega) (by omega)
  let t:=(p:ℤ)+1-points p
  have low : 23≤(p:ℤ):=by exact_mod_cast large
  have small : -(p:ℤ)+11<t ∧ t<(p:ℤ)-11:=by
    have slack : 4*(p:ℤ)<((p:ℤ)-11)^2:=by
      nlinarith only [low,sq_nonneg ((p:ℤ)-23)]
    change t^2≤4*(p:ℤ) at hasse
    have range:=abs_lt_of_sq_lt_sq (hasse.trans_lt slack) (show (0:ℤ)≤p-11 by omega)
    obtain ⟨ll,uu⟩:=abs_lt.mp range
    exact ⟨by omega,uu⟩
  have cap:=Nat.gcd_le_left (p-1) (by decide : 0<3)
  have pos:=Nat.gcd_pos_of_pos_left (p-1) (by decide : 0<3)
  dsimp only [t] at *
  interval_cases i <;> omega

/-- Uniform trace modulo pq. Each pair of local fiber sizes is realized at
exactly the product of its two local counts. -/
theorem joint (op : p≠2) (oq : q≠2) (co : p.Coprime q) (i j : ℕ) :
    (univ.filter fun r : ZMod (p*q)=>(singular (r.val:ZMod p)).card=i ∧
        (singular (r.val:ZMod q)).card=j).card=(bin p i).card*(bin q j).card := by
  let e:=ZMod.chineseRemainder co
  let A:=univ.filter fun r : ZMod (p*q)=>(singular (r.val:ZMod p)).card=i ∧ (singular (r.val:ZMod q)).card=j
  have cast (s : ZMod (p*q)) : e s=((s.val:ZMod p),(s.val:ZMod q)):=by
    have h:=congrArg e (ZMod.natCast_zmod_val s);rw [map_natCast] at h;exact h.symm
  have proj : A.map e.toEquiv.toEmbedding=bin p i×ˢbin q j:=by
    ext z
    obtain ⟨s,rfl⟩:=e.surjective z
    rw [mem_map_equiv,show e.toEquiv.symm (e s)=s by exact e.symm_apply_apply s,cast]
    simp [A,bin,singular_card op,singular_card oq]
  have C:=congrArg card proj
  simpa only [card_map,card_product] using C

end PrimeFactors.CubicDiscriminantFiberPointCount
