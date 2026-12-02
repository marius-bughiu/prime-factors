import PrimeFactors.SquarefreePrefixSignSymmetry

/-! # Realization and exact size of the fixed-product sign family

Each of the final k unit residues can take either sign independently. The
first sign is uniquely determined by the product. -/

namespace PrimeFactors.SquarefreePrefixSignStates

open Finset SquarefreePrefixSignSymmetry
open scoped BigOperators

private noncomputable def sign (T : ℕ) (b : Bool) : (ZMod T)ˣ := if b then -1 else 1

private theorem sign_sq (T : ℕ) (b : Bool) : sign T b*sign T b=1 := by cases b <;> simp [sign]

private theorem sign_inj {T : ℕ} (width : 2<T) : Function.Injective (sign T) := by
  have different : (1:(ZMod T)ˣ) ≠ -1 := by
    intro eq
    have same := congrArg (Units.val : (ZMod T)ˣ → ZMod T) eq
    change (1:ZMod T) = -1 at same
    have zero : ((2:ℕ):ZMod T)=0 := by
      rw [Nat.cast_ofNat,show (2:ZMod T)=1+1 by ring]
      nth_rw 1 [same]
      exact neg_add_cancel _
    have div := (ZMod.natCast_zmod_eq_zero_iff_dvd 2 T).mp zero
    exact (not_le_of_gt width) (Nat.le_of_dvd (by decide) div)
  intro x y eq
  cases x <;> cases y <;> simp_all [sign]

/-- The first coordinate is the one determined by the exact public residue. -/
noncomputable def state {T k : ℕ} (a : (ZMod T)ˣ) (xs : Fin k→(ZMod T)ˣ) (bits : Fin k→Bool) :
    (ZMod T)ˣ × (Fin k→(ZMod T)ˣ) :=
  ((∏i,sign T (bits i))*a, fun i=>sign T (bits i)*xs i)

/-- The product is unchanged for every choice of k sign bits. -/
theorem product {T k : ℕ} (a : (ZMod T)ˣ) (xs : Fin k→(ZMod T)ˣ) (bits : Fin k→Bool) :
    (state a xs bits).1*(∏i,(state a xs bits).2 i)=a*∏i,xs i := by
  simp only [state,Finset.prod_mul_distrib]
  calc (∏ i, sign T (bits i))*a*((∏ i, sign T (bits i))*∏ i, xs i) =
      ((∏ i, sign T (bits i))*(∏ i, sign T (bits i)))*(a*∏ i, xs i) := by ac_rfl
    _ = _ := by rw [←Finset.prod_mul_distrib]; simp [sign_sq]

private theorem prod_sign {T : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι) (bits : ι→Bool) :
    (∏i∈s,sign T (bits i))=1 ∨ (∏i∈s,sign T (bits i)) = -1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s no ih =>
    rw [prod_insert no]
    rcases ih with h|h <;> rw [h] <;> cases b : bits i <;> simp [sign]

/-- Every coordinate, including the product-determined first one, belongs to
its original pair of signs. -/
theorem signed_coordinates {T k : ℕ} (a : (ZMod T)ˣ) (xs : Fin k→(ZMod T)ˣ) (bits : Fin k→Bool) :
    ((state a xs bits).1=a ∨ (state a xs bits).1 = -a) ∧
      ∀i, (state a xs bits).2 i=xs i ∨ (state a xs bits).2 i = -xs i := by
  constructor
  · rcases prod_sign (T:=T) univ bits with h|h <;> simp [state,h]
  · intro i
    cases b : bits i <;> simp [state,sign,b]

/-- When the unsigned coordinate classes are distinct, forgetting order
cannot identify two different signed vectors. Range containment suffices. -/
theorem unordered_injective {T : ℕ} {ι : Type*} (base x y : ι→(ZMod T)ˣ)
    (distinct : ∀ i j, base i=base j ∨ base i = -base j → i=j)
    (sx : ∀i,x i=base i ∨ x i = -base i) (sy : ∀i,y i=base i ∨ y i = -base i)
    (same : Set.range x ⊆ Set.range y) : x=y := by
  funext i
  obtain ⟨j,h⟩:=same (Set.mem_range_self i)
  have ij : i=j := by
    apply distinct
    rcases sx i with a|a <;> rcases sy j with b|b <;> rw [a,b] at h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
    · exact Or.inr (by rw [h,neg_neg])
    · exact Or.inl (neg_inj.mp h).symm
  subst j
  exact h.symm

/-- Every sign choice with the specified product appears. Its first sign is
forced even if that part of the description is omitted. -/
theorem exhaustive {T k : ℕ} (a : (ZMod T)ˣ) (xs ys : Fin k→(ZMod T)ˣ) (b : (ZMod T)ˣ)
    (ends : ∀ i,ys i=xs i ∨ ys i = -xs i) (prodEq : b*(∏i,ys i)=a*∏i,xs i) :
    ∃ bits : Fin k→Bool, state a xs bits=(b,ys) := by
  classical
  let bits (i : Fin k):=decide (ys i≠xs i)
  have tail : (state a xs bits).2=ys := by
    funext i
    by_cases e : ys i=xs i
    · simp [state,bits,sign,e]
    · have h:=(ends i).resolve_left e
      change sign T (decide (ys i≠xs i))*xs i=ys i
      rw [decide_eq_true e]
      simpa only [sign,ite_true,neg_one_mul] using h.symm
  have eq:=product a xs bits
  rw [tail,←prodEq] at eq
  exact ⟨bits,Prod.ext (mul_right_cancel eq) tail⟩

/-- At modulus T>2, the signs give exactly 2^k different ordered vectors of
k+1 residues with the fixed product. Additional profile collisions can occur. -/
theorem count {T k : ℕ} (width : 2<T) (a : (ZMod T)ˣ) (xs : Fin k→(ZMod T)ˣ) :
    (Finset.univ.image (state a xs)).card=2^k := by
  classical
  have inject : Function.Injective (state a xs) := by
    intro b c eq
    funext i
    have same:=congrArg (fun z : (ZMod T)ˣ × (Fin k→(ZMod T)ˣ)=>z.2 i) eq
    exact sign_inj width (mul_right_cancel same)
  rw [card_image_of_injective _ inject]
  simp

/-- Dirichlet's theorem realizes every requested finite vector of units by
distinct increasing primes beyond any prescribed bound. -/
theorem prime_lifts {T : ℕ} [NeZero T] (us : List (ZMod T)ˣ) (B : ℕ) :
    ∃ xs : List ℕ, xs.Pairwise (·<·) ∧ (∀p∈xs,B<p ∧ p.Prime) ∧
      List.Forall₂ (fun (u : (ZMod T)ˣ) (p : ℕ) => (p:ZMod T)=(u:ZMod T)) us xs := by
  induction us generalizing B with
  | nil => exact ⟨[],by simp,by simp,List.Forall₂.nil⟩
  | cons u us ih =>
    obtain ⟨p,large,pp,cl⟩:=Nat.forall_exists_prime_gt_and_eq_mod u.isUnit B
    obtain ⟨xs,sorted,spec,ends⟩:=ih p
    refine ⟨p::xs,List.pairwise_cons.mpr ⟨fun a ha=>(spec a ha).1,sorted⟩,?_,List.Forall₂.cons cl ends⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|inside
    · exact ⟨large,pp⟩
    · exact ⟨large.trans (spec a inside).1,(spec a inside).2⟩

private theorem prod_classes {T : ℕ} {us : List (ZMod T)ˣ} {xs : List ℕ}
    (h : List.Forall₂ (fun (u : (ZMod T)ˣ) (p : ℕ) => (p:ZMod T)=(u:ZMod T)) us xs) :
    (xs.prod : ZMod T)=(us.prod : (ZMod T)ˣ) := by
  induction h with
  | nil => simp
  | cons cl _ ih => simp only [List.prod_cons,Nat.cast_mul,Units.val_mul,cl,ih]

private theorem at_divisor {T d p q : ℕ} {u v : (ZMod T)ˣ} (div : d*2∣T)
    (pc : (p:ZMod T)=(u:ZMod T)) (qc : (q:ZMod T)=(v:ZMod T)) (rel : u=v ∨ u = -v) :
    Signed d p q := by
  have sub:=(dvd_mul_right d 2).trans div
  have pu : p.Coprime T := (ZMod.isUnit_iff_coprime p T).mp (pc ▸ u.isUnit)
  have qu : q.Coprime T := (ZMod.isUnit_iff_coprime q T).mp (qc ▸ v.isUnit)
  refine ⟨pu.symm.of_dvd_left sub,qu.symm.of_dvd_left sub,?_⟩
  rcases rel with same|mirror
  · exact Or.inl (((ZMod.natCast_eq_natCast_iff p q T).mp (pc.trans (same ▸ qc.symm))).of_dvd div)
  · apply Or.inr
    apply div.trans
    apply (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp
    rw [Nat.cast_add,pc,qc,mirror,Units.val_neg,neg_add_cancel]

private theorem paired {T d : ℕ} (div : d*2∣T) {us vs : List (ZMod T)ˣ} {xs ys : List ℕ}
    (h : List.Forall₂ (fun u v=>u=v ∨ u = -v) us vs)
    (lc : List.Forall₂ (fun (u : (ZMod T)ˣ) (p : ℕ) => (p:ZMod T)=(u:ZMod T)) us xs)
    (rc : List.Forall₂ (fun (u : (ZMod T)ˣ) (p : ℕ) => (p:ZMod T)=(u:ZMod T)) vs ys) :
    List.Forall₂ (Signed d) xs ys := by
  induction h generalizing xs ys with
  | nil => cases lc; cases rc; exact .nil
  | cons rel _ ih =>
    cases lc with
    | cons l lt =>
      cases rc with
      | cons r rt => exact .cons (at_divisor div l r rel) (ih lt rt)

/-- Equal-product sign assignments are realized by actual distinct primes
and agree simultaneously at every denominator whose double divides T.
No bound on the width of the prime lifts is assumed. -/
theorem realizations {T : ℕ} [NeZero T] {us vs : List (ZMod T)ˣ}
    (signed : List.Forall₂ (fun u v=>u=v ∨ u = -v) us vs) (long : 2≤us.length)
    (productEq : us.prod=vs.prod) (B : ℕ) :
    ∃ xs ys : List ℕ, xs.Pairwise (·<·) ∧ ys.Pairwise (·<·) ∧
      (∀p∈xs,B<p ∧ p.Prime) ∧ (∀p∈ys,B<p ∧ p.Prime) ∧
      List.Forall₂ (fun (u : (ZMod T)ˣ) (p : ℕ) => (p:ZMod T)=(u:ZMod T)) us xs ∧
      List.Forall₂ (fun (v : (ZMod T)ˣ) (p : ℕ) => (p:ZMod T)=(v:ZMod T)) vs ys ∧
      xs.prod≡ys.prod [MOD T] ∧ ∀d : ℕ, 0<d → d*2∣T → ∀ j : ℕ,
        (JacobiEighthParity.characterSum xs.prod (j*xs.prod/d):ZMod 2)=
          (JacobiEighthParity.characterSum ys.prod (j*ys.prod/d):ZMod 2) := by
  obtain ⟨xs,xo,prx,clx⟩:=prime_lifts us B
  obtain ⟨ys,yo,pry,cly⟩:=prime_lifts vs B
  have congr : xs.prod≡ys.prod [MOD T] := (ZMod.natCast_eq_natCast_iff ..).mp (by
    rw [prod_classes clx,prod_classes cly,productEq])
  refine ⟨xs,ys,xo,yo,prx,pry,clx,cly,congr,?_⟩
  intro d dp div j
  exact actual dp (paired div signed clx cly) (clx.length_eq ▸ long) xo.nodup yo.nodup
    (fun p hp=>(prx p hp).2) (fun p hp=>(pry p hp).2) j

end PrimeFactors.SquarefreePrefixSignStates
