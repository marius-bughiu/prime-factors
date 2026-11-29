import PrimeFactors.NinthPrefixResidueDecoder

/-! # Finite uniform mean for stopping on the observed five-bit sum

The sample is the set of eligible ordered residue pairs at one finite horizon.
A refinement is requested exactly while the current readings admit two answers. -/

namespace PrimeFactors.NinthUniformRefinements

open Finset NinthPrefixRefinement NinthPrefixExceptionalStates NinthPrefixResidueDecoder
open private PrimeFactors.NinthPrefixResidueDecoder.rival_member
  PrimeFactors.NinthPrefixResidueDecoder.oriented_reduce from PrimeFactors.NinthPrefixResidueDecoder
open private PrimeFactors.NinthPrefixExceptionalStates.exceptional_subset
  PrimeFactors.NinthPrefixExceptionalStates.complement from PrimeFactors.NinthPrefixExceptionalStates

def reduce (k : ℕ) (z : Pair) : Pair := (z.1%width k,z.2%width k)

noncomputable def waiting (k : ℕ) (z : Pair) : Prop :=
  ambiguous (candidates k (z.1*z.2) (raw (width k) z.1 z.2))

private theorem pos (k : ℕ) : 0<width k := by unfold width; positivity

private theorem add_width (k d : ℕ) : width (k+d)=width k*2^d := by
  dsimp [width]; rw [pow_add]; ring

private theorem coarse_one (k p q : ℕ) : (p%width k*(q%width k))%8=(p*q)%8 :=
  ((Nat.mod_modEq p (width k)).mul (Nat.mod_modEq q (width k))).of_dvd
    ((by decide : 8∣64).trans (dvd_mul_right ..))

private theorem row {k N p q : ℕ} {w : ℕ → ℕ} (one : p*q%8=1)
    (prod : p*q≡N [MOD width k]) (bits : ∀ i∈lowMenu k,raw (width k) p q i=w i) :
    reduce k (p,q)∈candidates k N w := by
  obtain ⟨po,qo⟩:=Nat.odd_mul.mp (Nat.odd_iff.mpr (show (p*q)%2=1 by omega))
  refine mem_filter.mpr ⟨mem_eligible.mpr ⟨Nat.mod_lt _ (pos k),Nat.mod_lt _ (pos k),
    (coarse_one k p q).trans one⟩,((Nat.mod_modEq p _).mul (Nat.mod_modEq q _)).trans prod,?_⟩
  intro i hi
  have eq : raw (width k) p q i=raw (width k) (p%width k) (q%width k) i :=
    DyadicParityLaneCollapse.reduce_factors (pos k) ((by decide : 2∣64).trans (dvd_mul_right ..)) po qo i
  exact eq.symm.trans (bits i hi)

/-- The ambiguity test in the actual residue decoder holds exactly on the
six rows identified by the all-width classification, including for sparse readings. -/
theorem waiting_iff {k p q : ℕ} (one : p*q%8=1) :
    waiting k (p,q) ↔ reduce k (p,q)∈exceptional (width k) := by
  have here : reduce k (p,q)∈candidates k (p*q) (raw (width k) p q) := row one .rfl (fun _ _=>rfl)
  constructor
  · rintro ⟨x,hx,y,hy,diff⟩
    by_cases eq : oriented ((reduce k (p,q)).1+(reduce k (p,q)).2)=oriented (x.1+x.2)
    · exact PrimeFactors.NinthPrefixResidueDecoder.rival_member here hy (eq ▸ diff)
    · exact PrimeFactors.NinthPrefixResidueDecoder.rival_member here hx eq
  · intro member
    obtain ⟨a,b,prod,bits,diff⟩:=(needs_final_iff one).mpr member
    have one' : a*b%8=1 := Eq.trans (prod.symm.of_dvd ((by decide : 8∣64).trans (dvd_mul_right ..))) one
    refine ⟨_,here,_,row one' prod.symm (fun i hi=>(bits i (low_bound k hi)).symm),?_⟩
    simpa only [reduce,PrimeFactors.NinthPrefixResidueDecoder.oriented_reduce] using diff

private theorem nested {k d : ℕ} {z : Pair} (h : z∈exceptional (width (k+d))) :
    reduce k z∈exceptional (width k) := by
  have big : 64≤width k := by dsimp [width]; have:=Nat.two_pow_pos k; omega
  have big' : 64≤width (k+d) := by dsimp [width]; have:=Nat.two_pow_pos (k+d); omega
  have dvd : width k∣width (k+d) := ⟨_,add_width k d⟩
  have neg {a : ℕ} (l : 0<a) (small : a<width k) (fine : a≤width (k+d)) :
      (width (k+d)-a)%width k=width k-a := by
    apply PrimeFactors.NinthPrefixExceptionalStates.complement l small (c:=a) (a:=a)
    · rwa [Nat.add_sub_of_le fine]
    · exact Nat.mod_eq_of_lt small
  simp only [exceptional,ten,twentySix,mem_union,mem_insert,mem_singleton] at h ⊢
  rcases h with (rfl|rfl|rfl|rfl)|(rfl|rfl) <;>
    simp [reduce,Nat.mod_eq_of_lt (by omega : 1<width k),Nat.mod_eq_of_lt (by omega : 3<width k),
      Nat.mod_eq_of_lt (by omega : 9<width k),neg (a:=1) (by decide) (by omega) (by omega),
      neg (a:=3) (by decide) (by omega) (by omega),neg (a:=9) (by decide) (by omega) (by omega)]

/-- All earlier stages of a row ambiguous at a later stage are ambiguous too. -/
theorem waiting_before {k d p q : ℕ} (one : p*q%8=1) (h : waiting (k+d) (p,q)) : waiting k (p,q) := by
  apply (waiting_iff one).mpr
  have dvd : width k∣width (k+d) := ⟨_,add_width k d⟩
  simpa only [reduce,Nat.mod_mod_of_dvd _ dvd] using nested ((waiting_iff one).mp h)

private def pack (H : ℕ) (t : Pair × Pair) : Pair :=
  (t.1.1+H*t.2.1,t.1.2+H*t.2.2)

private def unpack (H : ℕ) (z : Pair) : Pair × Pair :=
  ((z.1%H,z.2%H),(z.1/H,z.2/H))

private theorem triangular {H a b u v : ℕ} (h : 0<H) (ha : a<H) (hb : b<H) :
    unpack H (pack H ((a,b),(u,v)))=((a,b),(u,v)) := by
  simp [unpack,pack,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ h,Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb,Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb]

/-- Every eligible earlier pair has four independent ordered lifts per further
level, regardless of the product residue of its lifts. -/
theorem lift_count (k d : ℕ) (S : Finset Pair) (eligibleS : S ⊆ eligible k) :
    ((eligible (k+d)).filter fun z=>reduce k z∈S).card=S.card*4^d := by
  let T:=2^d
  let rows := S ×ˢ ((range T) ×ˢ (range T))
  have eq : (eligible (k+d)).filter (fun z=>reduce k z∈S) = rows.image (pack (width k)) := by
    ext ⟨p,q⟩
    constructor
    · intro h
      obtain ⟨e,cell⟩:=mem_filter.mp h
      obtain ⟨hp,hq,_⟩:=mem_eligible.mp e
      have bound {x : ℕ} (h : x<width (k+d)) : x/width k<T := (Nat.div_lt_iff_lt_mul (pos k)).mpr
        (by simpa only [add_width,Nat.mul_comm (width k)] using h)
      exact mem_image.mpr ⟨unpack (width k) (p,q),mem_product.mpr ⟨cell,
        mem_product.mpr ⟨mem_range.mpr (bound hp),mem_range.mpr (bound hq)⟩⟩,
        Prod.ext (Nat.mod_add_div ..) (Nat.mod_add_div ..)⟩
    · intro h
      obtain ⟨⟨⟨a,b⟩,⟨u,v⟩⟩,hrow,eq⟩:=mem_image.mp h
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj eq
      obtain ⟨old,uv⟩:=mem_product.mp hrow
      obtain ⟨au,bv⟩:=mem_product.mp uv
      obtain ⟨ha,hb,one⟩:=mem_eligible.mp (eligibleS old)
      have back:=congrArg Prod.fst (triangular (u:=u) (v:=v) (pos k) ha hb)
      have bound {a u : ℕ} (lo : a<width k) (hi : u∈range T) : a+width k*u<width (k+d) := by
        rw [add_width]
        calc _ < width k + width k*u := Nat.add_lt_add_right lo _
             _ = width k*(u+1) := by ring
             _ ≤ _ := Nat.mul_le_mul_left _ (mem_range.mp hi)
      have good : ((a+width k*u)*(b+width k*v))%8=1 := by
        rw [←coarse_one k,show (a+width k*u)%width k=a from congrArg Prod.fst back,
          show (b+width k*v)%width k=b from congrArg Prod.snd back]; exact one
      exact mem_filter.mpr ⟨mem_eligible.mpr ⟨bound ha au,bound hb bv,good⟩,(congrArg (fun z : Pair=>z∈S) back).mpr old⟩
  rw [eq,Finset.card_image_iff.mpr ?_]
  · change (S ×ˢ ((range T) ×ˢ (range T))).card=_
    rw [card_product,card_product,card_range,←mul_pow]; rfl
  · rintro ⟨⟨a,b⟩,⟨u,v⟩⟩ h ⟨⟨a',b'⟩,⟨u',v'⟩⟩ h' eq
    obtain ⟨ha,hb,_⟩:=mem_eligible.mp (eligibleS (mem_product.mp h).1)
    obtain ⟨ha',hb',_⟩:=mem_eligible.mp (eligibleS (mem_product.mp h').1)
    exact ((triangular (pos k) ha hb).symm.trans (congrArg (unpack _) eq)).trans (triangular (pos k) ha' hb')



open scoped Classical in
theorem waiting_count (k d : ℕ) :
    ((eligible (k+d)).filter (waiting k)).card=6*4^d := by
  classical
  have eq : (eligible (k+d)).filter (waiting k) =
      (eligible (k+d)).filter (fun z=>reduce k z∈exceptional (width k)) := by
    ext ⟨p,q⟩
    simp only [mem_filter]
    exact and_congr_right fun h=>waiting_iff (mem_eligible.mp h).2.2
  rw [eq,lift_count _ _ _ (PrimeFactors.NinthPrefixExceptionalStates.exceptional_subset k),exceptional_card]

theorem population (K : ℕ) : (eligible K).card=256*4^K := by
  rw [eligible_card]
  dsimp [width]
  rw [show 64*2^K/2=32*2^K by omega, show 64*2^K/8=8*2^K by omega,
    show (4:ℕ)=2*2 by decide,mul_pow]
  ring

open scoped Classical in
/-- Number of actual refinements requested before the finite cap. The nesting
theorem ensures that waiting occurs at an initial segment of levels. -/
noncomputable def refinements (K : ℕ) (z : Pair) : ℕ :=
  ∑ k∈range K, if waiting k z then 1 else 0

/-- Total refinements over the entire ordered residue population at the cap. -/
theorem total (K : ℕ) : (∑ z∈eligible K, refinements K z)=8*(4^K-1) := by
  classical
  calc
    _ = ∑ i∈range K, ((eligible K).filter (waiting i)).card := by
      unfold refinements
      rw [sum_comm]; simp [sum_boole]
    _ = ∑ i∈range K, 24*4^(K-1-i) := by
      apply sum_congr rfl
      intro i hi
      have lt:=mem_range.mp hi
      have h:=waiting_count i (K-i)
      rw [Nat.add_sub_of_le lt.le] at h
      rw [h,show K-i=(K-1-i)+1 by omega,pow_succ]; ring
    _ = 24*(∑ i∈range K,4^i) := by rw [←mul_sum,sum_range_reflect (fun i : ℕ=>4^i) K]
    _ = _ := by
      have geo:=geom_sum_mul_add (3:ℕ) K
      change (∑ i∈range K,4^i)*3+1=4^K at geo
      omega

/-- Exact mean under the specified finite uniform distribution. -/
theorem mean (K : ℕ) :
    ((∑ z∈eligible K, refinements K z : ℕ):ℚ)/(eligible K).card=(1-(1/4:ℚ)^K)/32 := by
  rw [total,population]
  have pos : 0<(4:ℕ)^K := by positivity
  push_cast [Nat.cast_sub (by omega : 1≤4^K),div_pow,one_pow]
  field_simp
  ring

/-- Five base readings and two per requested refinement. The strict upper
bound applies at every finite cap, including zero. -/
theorem mean_readings (K : ℕ) :
    let avg := ((∑ z∈eligible K, (5+2*refinements K z) : ℕ):ℚ)/(eligible K).card
    avg = 5+(1-(1/4:ℚ)^K)/16 ∧ avg<81/16 := by
  dsimp only
  have nonzero : ((eligible K).card:ℚ)≠0 := by rw [population]; positivity
  have sum : (∑ z∈eligible K, (5+2*refinements K z)) =
      5*(eligible K).card+2*(∑ z∈eligible K,refinements K z) := by
    rw [sum_add_distrib,←mul_sum]; simp [Nat.mul_comm]
  rw [sum,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat,add_div,
    mul_div_assoc,mul_div_assoc,div_self nonzero,mul_one,mean]
  have positive : 0<(1/4:ℚ)^K := by positivity
  constructor <;> linarith



open scoped Classical in
/-- One final reading above one ninth on each unresolved row supplies an
answer throughout the sample. Only six rows incur this additional cost. -/
theorem complete_readings (K : ℕ) :
    let avg := ((∑ z∈eligible K, (5+2*refinements K z + if waiting K z then 1 else 0) : ℕ):ℚ) /
      (eligible K).card
    avg = 81/16-5/(128*4^K) ∧ avg<81/16 := by
  classical
  dsimp only
  have six : (∑ z∈eligible K, if waiting K z then 1 else 0 : ℕ)=6 := by
    simpa [sum_boole] using waiting_count K 0
  have eq : ((∑ z∈eligible K, (5+2*refinements K z + if waiting K z then 1 else 0) : ℕ):ℚ) /
      (eligible K).card = 81/16-5/(128*4^K) := by
    rw [sum_add_distrib,Nat.cast_add,add_div,(mean_readings K).1,six,population]
    push_cast
    rw [div_pow,one_pow]
    field_simp
    ring
  exact ⟨eq,eq.trans_lt (sub_lt_self _ (by positivity))⟩

end PrimeFactors.NinthUniformRefinements
