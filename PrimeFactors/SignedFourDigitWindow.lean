import PrimeFactors.DisjointSignedDigitSearch
import PrimeFactors.SignedTrinomialMenu

/-! From two supplied odd centers, permit two further signed binary positions
on each side. Distinct lowest positions are read from the product residual.
A common lowest position is guessed once on a branch; both remaining factors
then have at most one displacement. -/
namespace PrimeFactors.SignedFourDigitWindow
open Finset SignedTrinomialRecovery

abbrev Digit := ℕ × Bool

def sign (s : Bool) : ℤ := if s then 1 else -1
def term (a : Digit) : ℤ := sign a.2 * 2^a.1
noncomputable def value (xs : List Digit) : ℤ := (xs.map term).sum

/-- The order prevents repeated positions within one factor. Across the two
factors the positions may coincide. -/
structure Valid (h : ℕ) (xs : List Digit) : Prop where
  ordered : xs.Pairwise (fun a b => a.1<b.1)
  limits : ∀ a∈xs, 0<a.1 ∧ a.1 ≤ h

private theorem sign_unit (s : Bool) : UnitSign (sign s) := by cases s <;> simp [sign,UnitSign]
private theorem sign_odd (s : Bool) : Odd (sign s) := by cases s <;> simp [sign]

private theorem term_even {a : Digit} (pos : 0<a.1) : Even (term a) :=
  (Even.pow_of_ne_zero (show Even (2:ℤ) by decide) pos.ne').mul_left _

private theorem value_dvd {n : ℕ} {xs : List Digit} (low : ∀ a∈xs,n ≤ a.1) : (2:ℤ)^n∣value xs := by
  induction xs with
  | nil => simp [value]
  | cons a xs ih =>
    exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow (2:ℤ) (low a (by simp))) (sign a.2))
      (ih (fun b hb => low b (by simp [hb])))

private theorem Valid.tail {a : Digit} {xs : List Digit} {h : ℕ} (v : Valid h (a::xs)) : Valid h xs :=
  ⟨(List.pairwise_cons.mp v.ordered).2,fun b hb => v.limits b (by simp [hb])⟩

/-- Either center may already be a factor. With at most one nonzero shift
on both sides the other six candidates are enough. -/
noncomputable def terminal (N : ℤ) (z : ℤ × ℤ) : Finset ℤ := {z.1,z.2} ∪ SignedTrinomialRecovery.candidates N z.1 z.2

private theorem terminal_hit {N p q : ℤ} {z : ℤ × ℤ} {xs ys : List Digit} (prod : N=p*q) (pos : 0 ≤ p+q)
    (oa : Odd z.1) (ob : Odd z.2) (left : p=z.1+value xs) (right : q=z.2+value ys)
    (small : xs.length+ys.length ≤ 2) : p∈terminal N z ∨ q∈terminal N z := by
  cases xs with
  | nil => left; simp [left,terminal,value]
  | cons a xs =>
    cases ys with
    | nil => right; simp [right,terminal,value]
    | cons b ys =>
      simp only [List.length_cons] at small
      obtain rfl : xs=[] := List.length_eq_zero_iff.mp (by omega)
      obtain rfl : ys=[] := List.length_eq_zero_iff.mp (by omega)
      simp [value,term] at left right
      have within := oriented_subset (N:=N) (A:=z.1) (B:=z.2) (sign_unit a.2) (sign_unit b.2)
      exact (oriented_hit prod pos oa ob (sign_unit a.2) (sign_unit b.2) left right).imp
        (fun h => mem_union_right _ (within h)) (fun h => mem_union_right _ (within h))

private def joint (z : ℤ × ℤ) (i : ℕ) (s : Bool × Bool) : ℤ × ℤ :=
  (z.1+sign s.1*2^i,z.2+sign s.2*2^i)

/-- A common lowest exponent consumes one move on each factor. -/
noncomputable def shared (N : ℤ) (h : ℕ) (z : ℤ × ℤ) : Finset ℤ :=
  (Icc 1 h).biUnion fun i => (univ : Finset (Bool × Bool)).biUnion fun s => terminal N (joint z i s)

/-- A common exponent may be guessed immediately or after one unequal read.
Two unequal reads exhaust a factor or leave at most two shifts in total. -/
noncomputable def search (N : ℤ) (h : ℕ) : ℕ → ℤ × ℤ → Finset ℤ
  | 0, z => terminal N z
  | d+1, z => terminal N z ∪ shared N h z ∪
      (DisjointSignedDigitSearch.children N z).toFinset.biUnion (search N h d)

noncomputable def candidates (N : ℤ) (h : ℕ) (z : ℤ × ℤ) := search N h 2 z

private theorem read {N p q : ℤ} {z : ℤ × ℤ} {a b : Digit} {xs ys : List Digit} {h : ℕ}
    (prod : N=p*q) (ob : Odd z.2) (left : p=z.1+value (a::xs)) (right : q=z.2+value (b::ys))
    (vx : Valid h (a::xs)) (vy : Valid h (b::ys)) (first : a.1<b.1) : low N z.1 z.2=2^a.1 := by
  have x := value_dvd (n:=a.1+1) (xs:=xs) (List.pairwise_cons.mp vx.ordered).1
  have y := value_dvd (n:=a.1+1) (xs:=b::ys) (by
    intro m hm
    rcases List.mem_cons.mp hm with rfl | mem
    · exact first
    · have := (List.pairwise_cons.mp vy.ordered).1 m mem; omega)
  apply DisjointSignedDigitSearch.left_read prod ob (sign_odd a.2)
  · simpa only [left,value,List.map_cons,List.sum_cons,term,add_sub_add_left_eq_sub,add_sub_cancel_left] using x
  · simpa only [right,add_sub_cancel_left] using y

private theorem covers {N p q : ℤ} (h d : ℕ) (z : ℤ × ℤ) (xs ys : List Digit)
    (prod : N=p*q) (pos : 0 ≤ p+q) (oa : Odd z.1) (ob : Odd z.2)
    (left : p=z.1+value xs) (right : q=z.2+value ys) (vx : Valid h xs) (vy : Valid h ys)
    (nx : xs.length ≤ 2) (ny : ys.length ≤ 2) (budget : xs.length+ys.length ≤ d+2) :
    p∈search N h d z ∨ q∈search N h d z := by
  induction d generalizing z xs ys with
  | zero => exact terminal_hit prod pos oa ob left right budget
  | succ d ih =>
    by_cases small : xs.length+ys.length ≤ 2
    · exact (terminal_hit prod pos oa ob left right small).imp
        (fun h => mem_union_left _ (mem_union_left _ h)) (fun h => mem_union_left _ (mem_union_left _ h))
    cases xs with
    | nil => simp only [List.length_nil,List.length_cons,zero_add,add_zero] at small nx ny; omega
    | cons a xs =>
      cases ys with
      | nil => simp only [List.length_nil,List.length_cons,zero_add,add_zero] at small nx ny; omega
      | cons b ys =>
        have apos := (vx.limits a (by simp)).1
        have bpos := (vy.limits b (by simp)).1
        have nextA : p=(z.1+term a)+value xs := by simpa [value,add_assoc] using left
        have nextB : q=(z.2+term b)+value ys := by simpa [value,add_assoc] using right
        simp only [List.length_cons] at nx ny budget
        have child {w : ℤ × ℤ} (hw : w∈DisjointSignedDigitSearch.children N z)
            (hit : p∈search N h d w ∨ q∈search N h d w) : p∈search N h (d+1) z ∨ q∈search N h (d+1) z :=
          hit.imp (fun g => mem_union_right _ (mem_biUnion.mpr ⟨w,List.mem_toFinset.mpr hw,g⟩))
            (fun g => mem_union_right _ (mem_biUnion.mpr ⟨w,List.mem_toFinset.mpr hw,g⟩))
        rcases lt_trichotomy a.1 b.1 with earlier | equal | later
        · have step := read prod ob left right vx vy earlier
          apply child (w:=(z.1+term a,z.2))
          · cases ss : a.2 <;> simp [DisjointSignedDigitSearch.children,term,sign,ss,step,sub_eq_add_neg]
          · exact ih _ xs (b::ys) (oa.add_even (term_even apos)) ob nextA right vx.tail vy (by omega) (by simpa using ny) (by simp; omega)
        · let w := joint z a.1 (a.2,b.2)
          have wA : w.1=z.1+term a := rfl
          have wB : w.2=z.2+term b := by simp [w,joint,term,equal]
          have hit := terminal_hit (z:=w) prod pos (wA ▸ oa.add_even (term_even apos)) (wB ▸ ob.add_even (term_even bpos))
            (wA ▸ nextA) (wB ▸ nextB) (by omega)
          have sub : terminal N w ⊆ search N h (d+1) z := fun _ g => mem_union_left _ (mem_union_right _
            (mem_biUnion.mpr ⟨a.1,mem_Icc.mpr (vx.limits a (by simp)),mem_biUnion.mpr ⟨(a.2,b.2),mem_univ _,g⟩⟩))
          exact hit.imp (fun g => sub g) (fun g => sub g)
        · have step := read (z:=(z.2,z.1)) (prod.trans (mul_comm p q)) oa right left vy vx later
          have same : low N z.1 z.2=2^b.1 := by simpa [low,mul_comm] using step
          apply child (w:=(z.1,z.2+term b))
          · cases ss : b.2 <;> simp [DisjointSignedDigitSearch.children,term,sign,ss,same,sub_eq_add_neg]
          · exact ih _ (a::xs) ys oa (ob.add_even (term_even bpos)) left nextB vx vy.tail (by simpa using nx) (by omega) (by simp; omega)

/-- Recovery from supplied centers allowing a shared interior position and
either sign at any coordinate. -/
theorem complete {N p q : ℤ} (h : ℕ) (z : ℤ × ℤ) (xs ys : List Digit) (prod : N=p*q) (pos : 0 ≤ p+q)
    (oa : Odd z.1) (ob : Odd z.2) (left : p=z.1+value xs) (right : q=z.2+value ys)
    (vx : Valid h xs) (vy : Valid h ys) (nx : xs.length ≤ 2) (ny : ys.length ≤ 2) :
    p∈candidates N h z ∨ q∈candidates N h z := covers h 2 z xs ys prod pos oa ob left right vx vy nx ny (by omega)

private theorem terminal_size (N : ℤ) (z : ℤ × ℤ) : (terminal N z).card ≤ 8 :=
  (card_union_le ..).trans (Nat.add_le_add (show ({z.1,z.2} : Finset ℤ).card ≤ 2 from card_le_two) (candidates_size N z.1 z.2))

private theorem shared_size (N : ℤ) (h : ℕ) (z : ℤ × ℤ) : (shared N h z).card ≤ 32*h := by
  have atI (i : ℕ) : ((univ : Finset (Bool × Bool)).biUnion (fun s => terminal N (joint z i s))).card ≤ 32 :=
    (card_biUnion_le_card_mul _ _ 8 (fun _ _ => terminal_size ..)).trans_eq (by decide)
  have cap := card_biUnion_le_card_mul (Icc 1 h) _ 32 (fun i _ => atI i)
  simpa only [shared,Nat.card_Icc,Nat.add_sub_cancel,mul_comm h 32] using cap

private def work (h : ℕ) : ℕ → ℕ
  | 0 => 8
  | d+1 => 8+32*h+4*work h d

private theorem search_size (N : ℤ) (h d : ℕ) (z : ℤ × ℤ) : (search N h d z).card ≤ work h d := by
  induction d generalizing z with
  | zero => exact terminal_size ..
  | succ d ih =>
    have count : (DisjointSignedDigitSearch.children N z).toFinset.card ≤ 4 := List.toFinset_card_le _
    have cap := (card_biUnion_le_card_mul _ (search N h d) _ (fun w _ => ih w)).trans (Nat.mul_le_mul_right _ count)
    exact (card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add (terminal_size ..) (shared_size ..))) cap)

/-- The number of candidates grows linearly with the exponent ceiling. -/
theorem size (N : ℤ) (h : ℕ) (z : ℤ × ℤ) : (candidates N h z).card ≤ 160*h+168 := by
  have h := search_size N h 2 z
  simp only [work] at h
  exact h.trans_eq (by ring)

/-- A strictly increasing finite list of signed powers below `2^n` has
absolute sum less than `2^n`, by domination of its largest term. -/
theorem abs_value_lt {xs : List Digit} {n : ℕ} (distinct : xs.Pairwise (fun a b => a.1<b.1))
    (upper : ∀ a∈xs,a.1<n) : |value xs|<(2:ℤ)^n := by
  induction xs using List.reverseRecOn generalizing n with
  | nil => simp [value]
  | append_singleton ys a ih =>
    obtain ⟨ordered,_,lt⟩ := List.pairwise_append.mp distinct
    have old := ih ordered (fun b hb => lt b hb a (by simp))
    have next := upper a (by simp)
    have bit : |term a|=(2:ℤ)^a.1 := by cases h : a.2 <;> simp [term,sign,h,abs_of_nonneg (show (0:ℤ) ≤ 2^a.1 by positivity)]
    have total : value (ys++[a])=value ys+term a := by simp [value]
    rw [total]
    calc
      |value ys+term a|  ≤  |value ys|+|term a| := abs_add_le ..
      _ < 2^(a.1+1) := by rw [bit,pow_succ]; omega
      _  ≤  _ := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) next

/-- Nonadjacent signed binary digits with a leading positive digit, a units
digit, and at most two interior digits. Thus the representation has weight at most four. -/
def Shape (k : ℕ) (p : ℤ) : Prop := SignedTrinomialCenters.InWidth k p ∧
  ∃ (L : ℕ) (bottom : Bool) (xs : List Digit), 2 ≤ L ∧ xs.length ≤ 2 ∧
    xs.Pairwise (fun a b => a.1+2 ≤ b.1) ∧ (∀ a∈xs,2 ≤ a.1 ∧ a.1+2 ≤ L) ∧ p=2^L+sign bottom+value xs

open SignedTrinomialCenters

private theorem choose_center {k : ℕ} {p : ℤ} (shape : Shape k p) :
    ∃ (c : Fin 4) (xs : List Digit), xs.length ≤ 2 ∧ Valid (k-1) xs ∧ p=center k c+value xs ∧ p ≡ digit c [ZMOD 4] := by
  obtain ⟨width,L,b,xs,Lbig,nx,order,limits,eq⟩ := shape
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show L≠0 by omega)
  have ord : xs.Pairwise (fun a b => a.1<b.1) := order.imp (by intro a b ab; omega)
  have bound : |sign b+value xs|<(2:ℤ)^r := by
    have bod : ((0,b)::xs).Pairwise (fun a b => a.1<b.1) := List.pairwise_cons.mpr ⟨fun a ha => (limits a ha).1.trans_lt' (by decide : (0:ℕ)<2),ord⟩
    have all (a : Digit) (ha : a∈(0,b)::xs) : a.1<r := by
      rcases List.mem_cons.mp ha with e|ins
      · rw [e]; change 0<r; omega
      · have := limits a ins; omega
    have rem := abs_value_lt bod all
    simpa [value,term] using rem
  obtain ⟨lower,upper⟩ := abs_lt.mp bound
  have pos : 0<(2:ℤ)^r := by positivity
  have below : p<(2:ℤ)^(r+2) := by rw [eq,pow_succ,pow_succ]; omega
  have above : (2:ℤ)^r<p := by rw [eq,pow_succ]; omega
  have opts : r+1=k ∨ r=k := by
    obtain ⟨pl,pu⟩ := width
    rcases lt_or_ge k r with small | large
    · have h := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (show k+1 ≤ r by omega); omega
    · by_cases near : k ≤ r+1
      · omega
      · have h := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (show r+2 ≤ k by omega); omega
  have v : Valid (k-1) xs := ⟨ord,by intro a ha; have := limits a ha; omega⟩
  have mod : p ≡ sign b [ZMOD 4] := by
    have dtop : (4:ℤ)∣2^(r+1 : ℕ) := pow_dvd_pow (2:ℤ) Lbig
    have dx : (4:ℤ)∣value xs := value_dvd (n:=2) (fun a ha => (limits a ha).1)
    have m := ((Int.modEq_zero_iff_dvd.mpr dtop).add (Int.ModEq.refl (sign b))).add (Int.modEq_zero_iff_dvd.mpr dx)
    simpa only [eq,zero_add,add_zero] using m
  rcases opts with top | top <;> cases b
  · exact ⟨0,xs,nx,v,by simpa [center,digit,sign,←top] using eq,by simpa [digit,sign] using mod⟩
  · exact ⟨1,xs,nx,v,by simpa [center,digit,sign,←top] using eq,by simpa [digit,sign] using mod⟩
  · exact ⟨2,xs,nx,v,by simpa [center,digit,sign,←top] using eq,by simpa [digit,sign] using mod⟩
  · exact ⟨3,xs,nx,v,by simpa [center,digit,sign,←top] using eq,by simpa [digit,sign] using mod⟩

open private PrimeFactors.SignedTrinomialMenu.odd_center from PrimeFactors.SignedTrinomialMenu

/-- Only center pairs matching the product modulo four are tested. -/
noncomputable def atWidth (k : ℕ) (N : ℤ) : Finset ℤ :=
  (pairs (N%4)).biUnion fun c => candidates N (k-1) (center k c.1,center k c.2)

/-- Public menu, with the factor width read from the product alone. -/
noncomputable def publicMenu (N : ℕ) : Finset ℤ := atWidth (N.log2/2) N

theorem public_size (N : ℕ) : (publicMenu N).card ≤ (pairs ((N:ℤ)%4)).card*(160*(N.log2/2-1)+168) :=
  card_biUnion_le_card_mul _ _ _ (fun c _ => size N (N.log2/2-1) (center (N.log2/2) c.1,center (N.log2/2) c.2))

/-- At the 1024-bit factor width there are fewer than a million arithmetic
candidates, even before removing repeated centers and impossible guesses. -/
theorem full_width_size {N : ℕ} (width : N.log2/2=1023) : (publicMenu N).card ≤ 982128 := by
  have cap := public_size N
  rw [width] at cap
  exact cap.trans (Nat.mul_le_mul_right _ (SignedTrinomialMenu.pairs_cap _))

private theorem at_pair {k : ℕ} {N p q : ℤ} {c d : Fin 4} {xs ys : List Digit}
    (width : 2 ≤ k) (prod : N=p*q) (pos : 0 ≤ p+q) (order : c≤d)
    (left : p=center k c+value xs) (right : q=center k d+value ys)
    (pm : p ≡ digit c [ZMOD 4]) (qm : q ≡ digit d [ZMOD 4])
    (vx : Valid (k-1) xs) (vy : Valid (k-1) ys) (nx : xs.length ≤ 2) (ny : ys.length ≤ 2) :
    p∈atWidth k N ∨ q∈atWidth k N := by
  have h : N ≡ digit c*digit d [ZMOD 4] := prod ▸ pm.mul qm
  have member : (c,d)∈pairs (N%4) := mem_filter.mpr ⟨mem_univ _,order,h.symm⟩
  have sub : candidates N (k-1) (center k c,center k d) ⊆ atWidth k N := fun _ h => mem_biUnion.mpr ⟨(c,d),member,h⟩
  have hit := complete (k-1) (center k c,center k d) xs ys prod pos
    (PrimeFactors.SignedTrinomialMenu.odd_center width c) (PrimeFactors.SignedTrinomialMenu.odd_center width d)
    left right vx vy nx ny
  exact hit.imp (fun g => sub g) (fun g => sub g)

/-- The product-only menu recovers a genuine proper divisor whenever both
factors have equal width and at most four nonadjacent signed binary digits. -/
theorem public_recover {N p q k : ℕ} (width : 2 ≤ k) (prod : N=p*q) (P : Shape k p) (Q : Shape k q) :
    (p:ℤ)∈checked N (publicMenu N) ∨ (q:ℤ)∈checked N (publicMenu N) := by
  obtain ⟨c,xs,nx,vx,left,pm⟩ := choose_center P
  obtain ⟨d,ys,ny,vy,right,qm⟩ := choose_center Q
  have w := SignedTrinomialMenu.read_width prod P.1 Q.1
  have prodZ : (N:ℤ)=(p:ℤ)*q := by exact_mod_cast prod
  have pos : 0 ≤ (p:ℤ)+q := by positivity
  have hit : (p:ℤ)∈atWidth k N ∨ (q:ℤ)∈atWidth k N := by
    rcases le_total c d with cd|dc
    · exact at_pair width prodZ pos cd left right pm qm vx vy nx ny
    · exact (at_pair width (prodZ.trans (mul_comm ..)) (by positivity) dc right left qm pm vy vx ny nx).symm
  have small := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) width
  have pl := P.1.1
  have ql := Q.1.1
  unfold publicMenu
  rw [w]
  rcases hit with ph|qh
  · exact Or.inl (mem_filter.mpr ⟨ph,by omega,by rw [prodZ]; nlinarith,⟨q,prodZ⟩⟩)
  · exact Or.inr (mem_filter.mpr ⟨qh,by omega,by rw [prodZ]; nlinarith,⟨p,prodZ.trans (mul_comm ..)⟩⟩)

end PrimeFactors.SignedFourDigitWindow
