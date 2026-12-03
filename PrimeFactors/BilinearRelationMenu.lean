import PrimeFactors.ShortOddBilinearRelations

/-! # Counting isolated shapes in an entire menu of short relations -/

namespace PrimeFactors.BilinearRelationMenu

open Finset BilinearRelationIntersection ShortOddBilinearRelations

variable {K : Type*} [Field K]

def Witness (f g : Form K) (z : K×K) := Independent f g ∧ Common f g z.1 z.2 ∧
  (¬∀ y, Common f g z.1 y) ∧ (¬∀ x, Common f g x z.2)

/-- The vanishing menu rows have rank at least two and fail to share either
whole coordinate line through z. Different rows may witness the two failures. -/
def Exceptional (M : Finset (Form K)) (z : K×K) :=
  (∃a∈M,∃b∈M, Independent a b ∧ Common a b z.1 z.2) ∧
  (∃a∈M, eval a z.1 z.2=0 ∧ ¬∀ y,eval a z.1 y=0) ∧
  (∃b∈M, eval b z.1 z.2=0 ∧ ¬∀ x,eval b x z.2=0)

private theorem independent_symm {f g : Form K} (I : Independent f g) : Independent g f := by
  obtain ⟨i,j,h⟩:=I;exact ⟨j,i,by simpa only [mul_comm] using h⟩

private theorem not_self (f : Form K) : ¬Independent f f := by
  rintro ⟨i,j,bad⟩; exact bad (mul_comm ..)

private theorem rev {f g : Form K} {z : K×K} (p : Witness f g z) : Witness g f z := by
  obtain ⟨i,h,l,r⟩:=p
  exact ⟨independent_symm i,h.symm,fun line=>l (fun y=>(line y).symm),fun line=>r (fun x=>(line x).symm)⟩

private theorem other {a b f : Form K} (ind : Independent a b) (nz : ¬∀ i,f i=0) :
    Independent f a ∨ Independent f b := by
  by_contra! no
  obtain ⟨s,sa⟩:=((dependent_iff f a).mp no.1).resolve_left nz
  obtain ⟨t,tb⟩:=((dependent_iff f b).mp no.2).resolve_left nz
  obtain ⟨i,j,bad⟩:=ind
  exact bad (by rw [sa i,sa j,tb i,tb j];ring)

/-- Two rows suffice as witnesses, even if absence of a common ruling
was originally witnessed by different pairs involving three or more rows. -/
theorem select_pair {M : Finset (Form K)} {z : K×K} (h : Exceptional M z) :
    ∃a∈M,∃b∈M, Witness a b z := by
  obtain ⟨⟨a,ma,b,mb,ab,abz⟩,⟨f,mf,fz,noV⟩,⟨g,mg,gz,noH⟩⟩:=h
  by_cases fg : Independent f g
  · exact ⟨f,mf,g,mg,fg,⟨fz,gz⟩,fun l=>noV (fun y=>(l y).1),fun l=>noH (fun x=>(l x).2)⟩
  have nz : ¬∀ i,f i=0 := by intro zero;apply noV;intro y;simp [eval,zero]
  obtain ⟨s,scale⟩:=((dependent_iff f g).mp fg).resolve_left nz
  have noH' : ¬∀x,eval f x z.2=0 := by
    intro all;apply noH;intro x
    have e : eval g x z.2=s*eval f x z.2:=by simp only [eval,scale];ring
    rw [e,all x,mul_zero]
  have make (k : Form K) (I : Independent f k) (p : eval k z.1 z.2=0) : Witness f k z :=
    ⟨I,⟨fz,p⟩,fun l=>noV (fun y=>(l y).1),fun l=>noH' (fun x=>(l x).1)⟩
  rcases other ab nz with fa|fb
  · exact ⟨f,mf,a,ma,make a fa abz.1⟩
  · exact ⟨f,mf,b,mb,make b fb abz.2⟩

/-- Each unordered pair of rows contributes at most two points. This counts
all isolated shapes in a finite sample with no field-size hypothesis. -/
theorem count (M : Finset (Form K)) (S : Finset (K×K))
    (inside : ∀z∈S, Exceptional M z) : S.card≤2*M.card.choose 2 := by
  classical
  let fiber (P : Finset (Form K)):=S.filter (fun z=>∃a∈P,∃b∈P,Witness a b z)
  have covers : S⊆(M.powersetCard 2).biUnion fiber := by
    intro z hz
    obtain ⟨a,ma,b,mb,wit⟩:=select_pair (inside z hz)
    have ne : a≠b:=fun e=>not_self b (e ▸ wit.1)
    have good : {a,b}∈M.powersetCard 2:=mem_powersetCard.mpr
      ⟨insert_subset ma (singleton_subset_iff.mpr mb),by simp [ne]⟩
    exact mem_biUnion.mpr ⟨_,good,mem_filter.mpr ⟨hz,⟨a,by simp,b,by simp,wit⟩⟩⟩
  have cap (P : Finset (Form K)) (mem : P∈M.powersetCard 2) : (fiber P).card≤2 := by
    obtain ⟨f,g,_,rfl⟩:=card_eq_two.mp (mem_powersetCard.mp mem).2
    have get (z : K×K) (h : z∈fiber {f,g}) : Witness f g z := by
      obtain ⟨_,a,ha,b,hb,wit⟩:=mem_filter.mp h
      simp only [mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · exact (not_self _ wit.1).elim
      · exact wit
      · exact rev wit
      · exact (not_self _ wit.1).elim
    by_cases nonempty : (fiber {f,g}).Nonempty
    · obtain ⟨z,hz⟩:=nonempty
      exact off_lines (get _ hz).1 _ (fun z h=>(get z h).2.1) (fun z h=>(get z h).2.2)
    · simp [not_nonempty_iff_eq_empty.mp nonempty]
  exact ((card_le_card covers).trans (card_biUnion_le_card_mul _ _ 2 cap)).trans_eq (by rw [card_powersetCard,mul_comm])

/-- The box of odd signed integer coefficients has at most 2 ceil(R/2)
possibilities on each of four coordinates, even after reduction modulo p. -/
theorem menu_size {p R : ℕ} (M : Finset (Form (ZMod p)))
    (data : ∀f∈M,∃g : Form ℤ, Short R g ∧ OddEntries g ∧ reduce p g=f) :
    M.card≤(2*((R+1)/2))^4 := by
  classical
  let d:=(R+1)/2
  let col:=(range (2*d)).image (fun i : ℕ=>2*(i:ℤ)+1-2*(d:ℤ))
  let box:=Fintype.piFinset (fun _ : Fin 4=>col)
  have one {n : ℤ} (no : Odd n) (size : |n|≤R) : n∈col := by
    obtain ⟨k,eq⟩:=no
    obtain ⟨lo,hi⟩:=abs_le.mp size
    refine mem_image.mpr ⟨(k+d).toNat,mem_range.mpr ?_,?_⟩ <;> dsimp only [d] at * <;> omega
  have cover : M⊆box.image (reduce p) := by
    intro f mf;obtain ⟨g,sz,od,rfl⟩:=data f mf
    exact mem_image.mpr ⟨g,Fintype.mem_piFinset.mpr (fun i=>one (od i) (sz i)),rfl⟩
  have size : col.card≤2*d:=card_image_le.trans (card_range _).le
  have total : box.card=col.card^4:=by simp [box,Fintype.card_piFinset_const]
  exact ((card_le_card cover).trans card_image_le).trans (total.le.trans (Nat.pow_le_pow_left size 4))

/-- The isolated normalized choices in a radius-R odd relation menu occupy
at most (2 ceil(R/2))^8 affine points, at every prime and every radius. -/
theorem radius_count {p R : ℕ} [Fact p.Prime] (M : Finset (Form (ZMod p))) (S : Finset (ZMod p×ZMod p))
    (data : ∀f∈M,∃g : Form ℤ, Short R g ∧ OddEntries g ∧ reduce p g=f)
    (inside : ∀z∈S,Exceptional M z) : S.card≤(2*((R+1)/2))^8 := by
  have b:=count M S inside
  rw [Nat.choose_two_right] at b
  have lim:=Nat.mul_le_mul_right M.card (Nat.sub_le M.card 1)
  have small : S.card≤M.card^2:=b.trans (by rw [pow_two];nlinarith only [Nat.div_mul_le_self (M.card*(M.card-1)) 2,lim])
  exact small.trans ((Nat.pow_le_pow_left (menu_size M data) 2).trans_eq (by rw [←pow_mul]))

end PrimeFactors.BilinearRelationMenu
