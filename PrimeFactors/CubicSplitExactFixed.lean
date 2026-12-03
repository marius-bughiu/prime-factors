import PrimeFactors.CubicSplitPermutationCount

/-! Count the completely fixed, distinct, norm-one spectra in a finite
cyclic group. Two distinct fixed roots have a unique possible third root. -/
namespace PrimeFactors.CubicSplitExactFixed

open Finset CubicSplitPermutationCount CubicMixedPermutationCount
open scoped Classical
open private spec maps complete unique from PrimeFactors.CubicSplitPermutationCount
open private mem_kernel inter from PrimeFactors.CubicMixedPermutationCount
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

def third (x y : G) := (x*y)⁻¹
def repeated (x : G) := third x x

omit [DecidableEq G] [Fintype G] in
private theorem repeated_iff (x y : G) : third x y=x ↔ y=repeated x := by
  change (x*y)⁻¹=x ↔ y=(x*x)⁻¹
  rw [inv_eq_iff_mul_eq_one,eq_inv_iff_mul_eq_one]
  rw [show x*y*x=y*(x*x) by ac_rfl]

omit [DecidableEq G] [Fintype G] in
private theorem triple_iff (x : G) : repeated x=x ↔ x^3=1 := by
  change (x*x)⁻¹=x ↔ x^3=1
  rw [inv_eq_iff_mul_eq_one]
  simp [pow_succ]

noncomputable def fixed (G : Type*) [CommGroup G] [Fintype G] (q : ℕ) := kernel G (q-1)

omit [DecidableEq G] in
theorem mem_fixed {q : ℕ} (pos : 0<q) (x : G) : x∈fixed G q ↔ x^q=x := by
  rw [fixed,mem_kernel]
  have eq : x^(q-1)*x=x^q:=by rw [←pow_succ,Nat.sub_add_cancel pos]
  rw [←eq];exact mul_eq_right.symm

theorem kernel_card [IsCyclic G] (k : ℕ) : (kernel G k).card=k.gcd (Fintype.card G) := by
  have eq : kernel G k=univ.filter (fun x : G=>x^k=1) := by ext x; exact mem_kernel.trans (by simp)
  rw [eq]; exact FrobeniusFixedCounts.cyclic_count G _

theorem fixed_card [IsCyclic G] (q : ℕ) : (fixed G q).card=(q-1).gcd (Fintype.card G) :=
  kernel_card _

noncomputable def stationary (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (q : ℕ) :=
  (split G q).filter (·⊆fixed G q)

theorem spec_stationary {q : ℕ} {S : Finset G} (h : S∈stationary G q) :
    S∈split G q ∧ S⊆fixed G q := mem_filter.mp h

private theorem third_set (x y : G) {q : ℕ} (pos : 0<q) (hx : x∈fixed G q) (hy : y∈fixed G q)
    (xy : x≠y) (xz : third x y≠x) (yz : third x y≠y) :
    {x,y,third x y}∈stationary G q := by
  have third_fixed : third x y∈fixed G q := by
    rw [mem_fixed pos] at hx hy ⊢
    simp [third,inv_pow,mul_pow,hx,hy]
  have subset : {x,y,third x y}⊆fixed G q := by
    exact insert_subset hx (insert_subset hy (singleton_subset_iff.mpr third_fixed))
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_,?_,?_⟩,subset⟩
  · simp [xy,Ne.symm xz,Ne.symm yz]
  · simp [xy,Ne.symm xz,Ne.symm yz]
    simp [third,←mul_assoc]
  · exact image_congr (fun z hz=>(mem_fixed pos z).mp (subset hz)) |>.trans (by simp)

theorem stationary_count [IsCyclic G] {q : ℕ} (qp : 0<q) :
    let g:=(q-1).gcd (Fintype.card G)
    6*(stationary G q).card+3*g=g^2+2*(g.gcd 3) := by
  classical
  let K:=fixed G q
  let D:=K∩kernel G 3
  let E:=K\D
  let A:=stationary G q
  have e_spec (x : G) : x∈E ↔ x∈K ∧ repeated x≠x := by
    simp only [E,D,mem_sdiff,mem_inter,mem_kernel,ne_eq,triple_iff]
    tauto
  have rep_mem {x : G} (h : x∈K) : repeated x∈K := by
    rw [mem_fixed qp] at h ⊢
    simp [repeated,third,inv_pow,mul_pow,h]
  let L:=E.image (fun x=>(x,repeated x))
  let R:=E.image (fun x=>(repeated x,x))
  have lc : L.card=E.card := card_image_of_injective _ fun _ _ e=>congrArg Prod.fst e
  have rc : R.card=E.card := card_image_of_injective _ fun _ _ e=>congrArg Prod.snd e
  have dis : Disjoint L R := by
    apply disjoint_left.mpr
    rintro z hz hw
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hz
    obtain ⟨y,hy,eq⟩:=mem_image.mp hw
    have a : repeated y=x:=congrArg Prod.fst eq
    have b : y=repeated x:=congrArg Prod.snd eq
    have same : third x y=third y x:=by simp [third,mul_comm]
    have c:=(repeated_iff x y).mpr b
    have d:=(repeated_iff y x).mpr a.symm
    exact ((e_spec x).mp hx).2 (b.symm.trans (d.symm.trans (same.symm.trans c)))
  have sub : L∪R⊆K.offDiag := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨x,hx,rfl⟩:=mem_image.mp h
      obtain ⟨hk,ne⟩:=(e_spec x).mp hx
      exact mem_offDiag.mpr ⟨hk,rep_mem hk,ne.symm⟩
    · obtain ⟨x,hx,rfl⟩:=mem_image.mp h
      obtain ⟨hk,ne⟩:=(e_spec x).mp hx
      exact mem_offDiag.mpr ⟨rep_mem hk,hk,ne⟩
  have union_eq : A.biUnion offDiag=K.offDiag\(L∪R) := by
    ext z;rcases z with ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨S,hs,hxy⟩:=mem_biUnion.mp h
      obtain ⟨xs,ys,xy⟩:=mem_offDiag.mp hxy
      obtain ⟨ok,subS⟩:=spec_stationary hs
      have all:=complete (spec ok).1 (spec ok).2.1 xy xs ys
      have card : ({x,y,third x y}:Finset G).card=3:=by rw [←show S={x,y,third x y} from all];exact (spec ok).1
      refine mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨subS xs,subS ys,xy⟩,?_⟩
      intro bad
      rcases mem_union.mp bad with left|right
      · obtain ⟨u,_,eq⟩:=mem_image.mp left
        have xu : u=x:=congrArg Prod.fst eq
        subst u
        have h : third x y=x:=(repeated_iff ..).mpr (congrArg Prod.snd eq).symm
        simp [h,xy,xy.symm] at card
      · obtain ⟨u,_,eq⟩:=mem_image.mp right
        have yu : u=y:=congrArg Prod.snd eq
        subst u
        have h : third y x=y:=(repeated_iff ..).mpr (congrArg Prod.fst eq).symm
        have swap : third x y=third y x:=by simp [third,mul_comm]
        simp [swap,h,xy] at card
    · intro h
      obtain ⟨both,avoid⟩:=mem_sdiff.mp h
      obtain ⟨hx,hy,xy⟩:=mem_offDiag.mp both
      have nx : third x y≠x := by
        intro eq
        have byx:=(repeated_iff x y).mp eq
        exact avoid (mem_union_left _ (mem_image.mpr ⟨x,(e_spec x).mpr ⟨hx,by simpa only [←byx] using xy.symm⟩,by simp [byx]⟩))
      have ny : third x y≠y := by
        intro eq
        have swap : third y x=third x y:=by simp [third,mul_comm]
        have byy:=(repeated_iff y x).mp (swap.trans eq)
        exact avoid (mem_union_right _ (mem_image.mpr ⟨y,(e_spec y).mpr ⟨hy,by simpa only [←byy] using xy⟩,by simp [byy]⟩))
      exact mem_biUnion.mpr ⟨_,third_set x y qp hx hy xy nx ny,mem_offDiag.mpr ⟨by simp,by simp,xy⟩⟩
  have dis_pairs : (A:Set (Finset G)).PairwiseDisjoint offDiag := by
    intro S hs T ht ne;apply disjoint_left.mpr
    rintro ⟨x,y⟩ h1 h2
    obtain ⟨xs,ys,xy⟩:=mem_offDiag.mp h1
    obtain ⟨xt,yt,_⟩:=mem_offDiag.mp h2
    exact ne (unique (spec_stationary hs).1 (spec_stationary ht).1 xy xs ys xt yt)
  have each (S) (hs : S∈A) : S.offDiag.card=6:=by
    rw [offDiag_card,(spec (spec_stationary hs).1).1]
  have sum:=card_sdiff_add_card_eq_card sub
  rw [←union_eq,card_biUnion dis_pairs,sum_congr rfl each,sum_const,Nat.nsmul_eq_mul,
    card_union_of_disjoint dis,lc,rc,offDiag_card] at sum
  have dc : D.card=((q-1).gcd (Fintype.card G)).gcd 3 := by
    have d : D=kernel G ((q-1).gcd 3) := by
      ext x
      simp only [D,K,fixed,mem_inter,mem_kernel,←orderOf_dvd_iff_pow_eq_one,Nat.dvd_gcd_iff]
    rw [d,kernel_card,Nat.gcd_assoc,Nat.gcd_comm 3 (Fintype.card G),←Nat.gcd_assoc]
  have rest:=card_sdiff_add_card_eq_card (inter_subset_left (s₁:=K) (s₂:=kernel G 3))
  change E.card+D.card=K.card at rest
  have kc : K.card=(q-1).gcd (Fintype.card G):=fixed_card q
  have off : K.card≤K.card*K.card:=by nlinarith
  dsimp only
  rw [←kc,show K.card.gcd 3=D.card by rw [kc,dc]]
  change 6*A.card+3*K.card=K.card^2+2*D.card
  rw [sq];omega

end PrimeFactors.CubicSplitExactFixed
