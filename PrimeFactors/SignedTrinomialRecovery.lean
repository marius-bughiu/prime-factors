import PrimeFactors.FloorSquareShift
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.Finset.Sym
import Mathlib.Algebra.Ring.Int.Parity

/-! Supplied odd centers `A,B` and one signed power-of-two displacement per
factor suffice to recover a divisor in a bounded integer menu. Unequal
exponents reveal the smaller scale in `|N-AB|`. At equal exponents the known
centers determine either the factor sum or the absolute difference. -/
namespace PrimeFactors.SignedTrinomialRecovery
open Finset

def UnitSign (s : ℤ) : Prop := s=1 ∨ s= -1

def low (N A B : ℤ) : ℤ := FloorSquareShift.twoPart (N-A*B).natAbs

/-- The factor on the smaller scale determines the exact power of two in
`|N-AB|`. The opposite center and this factor's signed multiplier need only be odd. -/
theorem unequal {N A B p q s t : ℤ} {i j : ℕ} (product : N=p*q) (left : p=A+s*2^i)
    (right : q=B+t*2^j) (smaller : i<j) (oddB : Odd B) (odds : Odd s) : low N A B=2^i := by
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt smaller)
  let C := s*B + 2*((2:ℤ)^k*t*p)
  have oddC : Odd C := (odds.mul oddB).add_even ⟨_,two_mul _⟩
  have difference : N-A*B=C*2^i := by rw [product,right,eq,pow_add,pow_succ]; dsimp [C]; linear_combination B*left
  have mag := congrArg Int.natAbs difference
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_ofNat] at mag
  change (N-A*B).natAbs=C.natAbs*2^i at mag
  unfold low
  rw [mag,FloorSquareShift.twoPart_odd_mul _ oddC.natAbs]
  push_cast
  rfl

/-- Signed quadratic identity for a common displacement scale `x`. -/
theorem signed_discriminant {N A B p q s t x : ℤ} (product : N=p*q) (left : p=A+s*x)
    (right : q=B+t*x) (hs : UnitSign s) (ht : UnitSign t) :
    (s*B-t*A)^2+4*s*t*N=(s*B+t*A+2*s*t*x)^2 := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> rw [product,left,right] <;> ring

/-- Greater positive factor given its absolute difference from its companion. -/
def differenceReader (N A B : ℤ) : ℤ := (((A-B).natAbs:ℤ) + (((A-B).natAbs:ℤ)^2+4*N).sqrt)/2

/-- Greater positive factor given the sum of the two factors. -/
def sumReader (N A B : ℤ) : ℤ := (A+B + ((A+B)^2-4*N).sqrt)/2

private theorem sqrt_sq (x : ℤ) : (x^2).sqrt=|x| := by rw [pow_two,Int.sqrt_eq,Int.natCast_natAbs]

private theorem half {p q : ℤ} : (|p-q|+(p+q))/2=max p q := by
  rcases le_total p q with le | le
  · rw [abs_of_nonpos (by omega),max_eq_right le]; omega
  · rw [abs_of_nonneg (by omega),max_eq_left le]; omega

theorem difference_read {N A B p q : ℤ} (product : N=p*q) (pos : 0≤p+q) (diff : p-q=A-B) :
    differenceReader N A B=max p q := by
  rw [differenceReader,Int.natCast_natAbs,←diff,sq_abs,product,show (p-q)^2+4*(p*q)=(p+q)^2 by ring,sqrt_sq,abs_of_nonneg pos]
  exact half

theorem sum_read {N A B p q : ℤ} (product : N=p*q) (total : p+q=A+B) : sumReader N A B=max p q := by
  rw [sumReader,←total,product,show (p+q)^2-4*(p*q)=(p-q)^2 by ring,sqrt_sq,add_comm]
  exact half

/-- The middle signs select exactly one square-root expression at equal exponents. -/
theorem equal_read {N A B p q s t x : ℤ} (product : N=p*q) (pos : 0≤p+q) (left : p=A+s*x)
    (right : q=B+t*x) (hs : UnitSign s) (ht : UnitSign t) :
    (if s=t then differenceReader N A B else sumReader N A B)=max p q := by
  split
  · rename_i eq
    exact difference_read product pos (by rw [left,right,eq]; ring)
  · rename_i ne
    have opposite : s= -t := by rcases hs with h | h <;> rcases ht with g | g <;> omega
    exact sum_read product (by rw [left,right,opposite]; ring)

/-- Two unequal-scale alternatives and just one square root for supplied signs. -/
noncomputable def oriented (N A B s t : ℤ) : Finset ℤ :=
  {A+s*low N A B, B+t*low N A B, if s=t then differenceReader N A B else sumReader N A B}

theorem oriented_size (N A B s t : ℤ) : (oriented N A B s t).card≤3 := Finset.card_le_three

/-- For either exponent order, at least one of the true factors occurs among
three candidates. Exponents are unrestricted and are absent from the reader. -/
theorem oriented_hit {N A B p q s t : ℤ} {i j : ℕ} (product : N=p*q) (pos : 0≤p+q)
    (oddA : Odd A) (oddB : Odd B) (hs : UnitSign s) (ht : UnitSign t)
    (left : p=A+s*2^i) (right : q=B+t*2^j) :
    p∈oriented N A B s t ∨ q∈oriented N A B s t := by
  have signOdd {x : ℤ} (h : UnitSign x) : Odd x := by rcases h with rfl | rfl <;> decide
  rcases lt_trichotomy i j with ij | rfl | ji
  · left
    simp only [oriented,mem_insert,mem_singleton]
    exact Or.inl (by rw [unequal product left right ij oddB (signOdd hs),left])
  · have eq := equal_read product pos left right hs ht
    have hit : max p q∈oriented N A B s t := by simp [oriented,eq]
    rcases le_total p q with le | le
    · exact Or.inr (max_eq_right le ▸ hit)
    · exact Or.inl (max_eq_left le ▸ hit)
  · right
    have cut := unequal (N:=N) (A:=B) (B:=A) (product.trans (mul_comm p q)) right left ji oddA (signOdd ht)
    have swap : low N A B=low N B A := by simp [low,mul_comm]
    simp only [oriented,mem_insert,mem_singleton]
    exact Or.inr (Or.inl (by rw [swap,cut,right]))

/-- Six sign-free candidates per unordered choice of centers. -/
noncomputable def candidates (N A B : ℤ) : Finset ℤ :=
  {A+low N A B,A-low N A B} ∪ {B+low N A B,B-low N A B} ∪ {differenceReader N A B,sumReader N A B}

theorem candidates_size (N A B : ℤ) : (candidates N A B).card≤6 := by
  calc
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add (card_union_le _ _) (card_le_two)
    _ ≤ _ := by have a := @card_le_two ℤ _ (A+low N A B) (A-low N A B); have b := @card_le_two ℤ _ (B+low N A B) (B-low N A B); omega

theorem oriented_subset {N A B s t : ℤ} (hs : UnitSign s) (ht : UnitSign t) : oriented N A B s t ⊆ candidates N A B := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    simp [oriented,candidates,sub_eq_add_neg,Finset.subset_iff]

/-- The six-candidate menu is symmetric in its centers, including both square-root readers. -/
theorem candidates_swap (N A B : ℤ) : candidates N A B=candidates N B A := by
  have l : low N A B=low N B A := by simp [low,mul_comm]
  have d : differenceReader N A B=differenceReader N B A := by simp only [differenceReader,Int.natCast_natAbs,abs_sub_comm A B]
  have s : sumReader N A B=sumReader N B A := by simp only [sumReader,add_comm A B]
  unfold candidates
  rw [l,d,s,union_comm ({A+low N B A,A-low N B A} : Finset ℤ) _]

/-- The menu over an unordered finite set of possible centers, including repeated pairs. -/
noncomputable def centerMenu (N : ℤ) (C : Finset ℤ) : Finset ℤ :=
  C.sym2.biUnion (Sym2.lift ⟨candidates N,candidates_swap N⟩)

theorem pair_subset {N A B : ℤ} {C : Finset ℤ} (ha : A∈C) (hb : B∈C) : candidates N A B ⊆ centerMenu N C := by
  intro z hz
  exact mem_biUnion.mpr ⟨_,mk_mem_sym2_iff.mpr ⟨ha,hb⟩,hz⟩

theorem center_size (N : ℤ) (C : Finset ℤ) : (centerMenu N C).card ≤ (C.card+1).choose 2 * 6 := by
  rw [←card_sym2]
  apply card_biUnion_le_card_mul
  intro h _
  exact Sym2.ind (fun a b => candidates_size N a b) h

theorem four_centers (N : ℤ) {C : Finset ℤ} (cap : C.card≤4) : (centerMenu N C).card≤60 := by
  have chooseBound := Nat.choose_le_choose 2 (Nat.add_le_add_right cap 1)
  exact (center_size N C).trans (show (C.card+1).choose 2*6≤(5:ℕ).choose 2*6 from Nat.mul_le_mul_right _ chooseBound)

/-- Every retained output is a genuine proper divisor. -/
noncomputable def checked (N : ℤ) (menu : Finset ℤ) : Finset ℤ := menu.filter (fun d => 1<d ∧ d<N ∧ d∣N)

theorem sound {N d : ℤ} {menu : Finset ℤ} (hit : d∈checked N menu) : 1<d ∧ d<N ∧ d∣N := (mem_filter.mp hit).2

theorem checked_hit {N A B p q s t : ℤ} {i j : ℕ} (product : N=p*q) (hp : 1<p) (hq : 1<q)
    (oddA : Odd A) (oddB : Odd B) (hs : UnitSign s) (ht : UnitSign t)
    (left : p=A+s*2^i) (right : q=B+t*2^j) :
    p∈checked N (candidates N A B) ∨ q∈checked N (candidates N A B) := by
  rcases oriented_hit product (by omega) oddA oddB hs ht left right with h | h
  · exact Or.inl (mem_filter.mpr ⟨oriented_subset hs ht h,hp,by rw [product]; nlinarith,⟨q,product⟩⟩)
  · exact Or.inr (mem_filter.mpr ⟨oriented_subset hs ht h,hq,by rw [product]; nlinarith,⟨p,product.trans (mul_comm p q)⟩⟩)

end PrimeFactors.SignedTrinomialRecovery
