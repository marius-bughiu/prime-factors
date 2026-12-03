import PrimeFactors.OddGridSeparatingSchedules

/-! Supplied coordinates of finite words. An initial fixed sample separates
all pairs with a prescribed disagreement fraction; a second fixed set can
separate every distinct word in an observed finite cell. -/
namespace PrimeFactors.FiniteObservationSchedules

open Finset
open private half_block from PrimeFactors.OddGridSeparatingSchedules
open scoped Classical

variable {ι α β : Type*}

def Agree (w : ι→α→β) (S : Finset α) (x y : ι) := ∀ j∈S,w x j=w y j

/-- The schedule depends on the candidate set and its known word model,
before any actual row or answers are chosen. -/
theorem sample [DecidableEq α] [DecidableEq β] (C : Finset ι) (A : Finset α) (w : ι→α→β) (bad : ι→ι→Prop)
    {m keep den block : ℕ} (size : C.card<2^m) (ap : 0<A.card) (mp : 0<m)
    (dp : 0<den) (bp : 0<block) (decay : 2*keep^block≤den^block)
    (cap : ∀x∈C,∀y∈C,bad x y → den*(A.filter (fun j=>w x j=w y j)).card≤keep*A.card) :
    ∃ S : Finset α,S⊆A ∧ S.card≤2*block*m ∧ ∀x∈C,∀y∈C,Agree w S x y → ¬bad x y := by
  classical
  let H := A.card
  let k := block*(2*m)
  let p := keep*H/den
  let pairs := (C×ˢC).filter (fun v=>bad v.1 v.2)
  let pass (v : ι×ι) := A.filter (fun j=>w v.1 j=w v.2 j)
  have pass_bound (v : ι×ι) (hv : v∈pairs) : (pass v).card≤p := by
    obtain ⟨prod,b⟩:=mem_filter.mp hv
    obtain ⟨x,y⟩:=mem_product.mp prod
    exact (Nat.le_div_iff_mul_le dp).mpr (by rw [mul_comm]; exact cap _ x _ y b)
  have n : pairs.card<2^(2*m) := calc
    _ ≤ (C×ˢC).card := card_filter_le ..
    _ = C.card^2 := by rw [card_product,pow_two]
    _ < (2^m)^2 := Nat.pow_lt_pow_left size (by decide)
    _ = _ := by rw [←pow_mul,Nat.mul_comm]
  have room : pairs.card*p^k<H^k := by
    by_cases z : p=0
    · rw [z,zero_pow (show k≠0 by dsimp [k]; positivity),mul_zero]; exact pow_pos ap _
    · apply (Nat.mul_lt_mul_of_pos_right n (pow_pos (Nat.pos_of_ne_zero z) _)).trans_le
      dsimp only [k]; rw [pow_mul p,pow_mul H,←mul_pow]
      exact Nat.pow_le_pow_left (half_block dp (Nat.mul_div_le (keep*H) den) decay) _
  let pool := Fintype.piFinset (fun _ : Fin k=>A)
  have less : (pairs.biUnion (fun v=>Fintype.piFinset (fun _ : Fin k=>pass v))).card < pool.card := by
    rw [Fintype.card_piFinset_const]; exact (surviving_sample_count pairs pass p k pass_bound).trans_lt room
  obtain ⟨f,inp,out⟩ := exists_mem_not_mem_of_card_lt_card less
  have legal := Fintype.mem_piFinset.mp inp
  refine ⟨univ.image f,?_,card_image_le.trans (by simp [k,Nat.mul_left_comm,Nat.mul_assoc]),?_⟩
  · intro j hj; obtain ⟨i,_,rfl⟩:=mem_image.mp hj; exact legal i
  · intro x hx y hy same b
    apply out; apply mem_biUnion.mpr
    refine ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,b⟩,?_⟩
    exact Fintype.mem_piFinset.mpr fun i=>mem_filter.mpr ⟨legal i,same _ (mem_image_of_mem _ (mem_univ i))⟩

/-- A single set of at most k−1 coordinates distinguishes all the restricted
words of a prescribed k-member population. Even coincident words are allowed. -/
theorem complete [DecidableEq α] (C : Finset ι) (A : Finset α) (w : ι→α→β) :
    ∃ S : Finset α,S⊆A ∧ S.card≤C.card-1 ∧ ∀x∈C,∀y∈C,Agree w S x y → Agree w A x y := by
  classical
  induction C using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,by simp,by simp⟩
  | insert x C hx ih =>
    obtain ⟨S,sub,size,correct⟩:=ih
    rw [card_insert_of_not_mem hx]
    by_cases split : ∃y∈C,Agree w S x y ∧ ¬Agree w A x y
    · obtain ⟨y,hy,shared,apart⟩:=split
      unfold Agree at apart; push_neg at apart
      obtain ⟨j,hj,ne⟩:=apart
      have restrict {a b : ι} (h : Agree w (insert j S) a b) : Agree w S a b :=
        fun z hz=> h z (mem_insert_of_mem hz)
      have fresh (z : ι) (hz : z∈C) (h : Agree w (insert j S) x z) : False := by
        have yz : Agree w S y z := fun a ha=>(shared a ha).symm.trans (restrict h a ha)
        exact ne ((h j (mem_insert_self ..)).trans ((correct y hy z hz yz j hj).symm))
      refine ⟨insert j S,insert_subset hj sub,?_,?_⟩
      · have positive := card_pos.mpr ⟨y,hy⟩; have inc:=card_insert_le j S; omega
      · intro a ha b hb h
        rcases mem_insert.mp ha with ax|oldA
        · subst a; rcases mem_insert.mp hb with bx|oldB
          · subst b; exact fun _ _=>rfl
          · exact (fresh _ oldB h).elim
        · rcases mem_insert.mp hb with bx|oldB
          · subst b; exact (fresh _ oldA (fun _ hj=>(h _ hj).symm)).elim
          · exact correct _ oldA _ oldB (restrict h)
    · refine ⟨S,sub,by omega,?_⟩
      intro a ha b hb h
      rcases mem_insert.mp ha with ax|oldA
      · subst a; rcases mem_insert.mp hb with bx|oldB
        · subst b; exact fun _ _=>rfl
        · exact Classical.byContradiction fun bad=>split ⟨_,oldB,h,bad⟩
      · rcases mem_insert.mp hb with bx|oldB
        · subst b
          have eq : Agree w A x a := Classical.byContradiction fun bad=>split ⟨_,oldA,(fun _ hj=>(h _ hj).symm),bad⟩
          exact fun _ hj=>(eq _ hj).symm
        · exact correct _ oldA _ oldB h

end PrimeFactors.FiniteObservationSchedules
