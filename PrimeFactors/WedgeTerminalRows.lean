import PrimeFactors.DivisorPrefixModFour

/-! # The final rows of the strict two-square wedge

At a positive coordinate a, the final ordinate is floor(sqrt(D−a²)). Sufficiently
close to the diagonal, the sum of these coordinates has just two consecutive
values. The terminal subtotal and an exact representation test follow from
the two diagonal coordinates a+b and b−a.
-/

namespace PrimeFactors.WedgeTerminalRows

open Finset DivisorPrefixModFour

def height (D : ℕ) := (D/2).sqrt
def diagonal (D : ℕ) := (2*D).sqrt
def rowTop (D a : ℕ) := (D-a^2).sqrt
def gap (D j : ℕ) := (2*D-j^2).sqrt
def cutoff (D : ℕ) := (diagonal D-gap D (diagonal D)+1)/2

/-- k complete positive rows fit the band; the second inequality enforces
enough squared distance between the neighboring diagonals. -/
def Band (D k : ℕ) : Prop := k≤height D ∧ (2*k)^2+1≤2*diagonal D

private theorem root_bounds (D : ℕ) :
    2*height D≤diagonal D ∧ diagonal D≤2*height D+1 := by
  have lo := Nat.sqrt_le' (D/2)
  have hi := Nat.lt_succ_sqrt' (D/2)
  change (height D)^2≤D/2 at lo
  change D/2<(height D+1)^2 at hi
  constructor
  · apply Nat.le_sqrt'.mpr
    have w : 2*(height D)^2≤D := by omega
    nlinarith only [w]
  · apply Nat.le_of_lt_succ
    apply Nat.sqrt_lt'.mpr
    have w : D<2*(height D+1)^2 := by omega
    nlinarith only [w]

private theorem row_data {a D : ℕ} (ah : a≤height D) :
    a≤rowTop D a ∧ a^2+(rowTop D a)^2≤D := by
  have t := (Nat.pow_le_pow_left ah 2).trans (Nat.sqrt_le' (D/2))
  have h : a^2≤D := by omega
  have b := Nat.sub_add_cancel h
  have u := Nat.sqrt_le' (D-a^2)
  constructor
  · apply Nat.le_sqrt'.mpr
    omega
  · change a^2+(D-a^2).sqrt^2≤D
    omega

private theorem upper_label {a D : ℕ} (ah : a≤height D) : a+rowTop D a≤diagonal D := by
  obtain ⟨ab,disk⟩ := row_data ah
  obtain ⟨g,hg⟩ := Nat.exists_eq_add_of_le ab
  rw [hg] at disk ⊢
  apply Nat.le_sqrt'.mpr
  nlinarith only [disk,Nat.zero_le (g^2)]

private theorem feasible {a D j : ℕ} (ah : a≤height D) (le : 2*a≤j) :
    j≤a+rowTop D a ↔ j^2+(j-2*a)^2≤2*D := by
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le le
  have h : a^2≤D := (Nat.le_add_right ..).trans (row_data ah).2
  have remaining := Nat.sub_add_cancel h
  have eq : 2*((a+g)^2+a^2)=(2*a+g)^2+g^2 := by ring
  rw [Nat.add_sub_cancel_left]
  change 2*a+g≤a+(D-a^2).sqrt ↔ _
  rw [show 2*a+g≤a+(D-a^2).sqrt ↔ a+g≤(D-a^2).sqrt by omega,Nat.le_sqrt']
  omega

/-- The upper label is feasible exactly at and above this single public
row cutoff. This test is valid over the whole strict wedge. -/
theorem upper_iff {D a : ℕ} (ah : a≤height D) :
    a+rowTop D a=diagonal D ↔ cutoff D≤a := by
  have le := (Nat.mul_le_mul_left 2 ah).trans (root_bounds D).1
  have top := upper_label ah
  have f := feasible ah le
  have bound := Nat.sqrt_le' (2*D)
  change (diagonal D)^2≤2*D at bound
  have budget := Nat.sub_add_cancel bound
  have g : diagonal D-2*a≤gap D (diagonal D) ↔ (diagonal D-2*a)^2≤2*D-(diagonal D)^2 := Nat.le_sqrt'
  unfold cutoff
  omega

/-- Every row in the band lies on one of the two final diagonals. -/
theorem two_labels {D k a : ℕ} (band : Band D k) (lo : height D-k<a) (hi : a≤height D) :
    a+rowTop D a=diagonal D-1 ∨ a+rowTop D a=diagonal D := by
  obtain ⟨ab,_⟩ := row_data hi
  have top := upper_label hi
  have ⟨base,limit⟩ := root_bounds D
  have ⟨count,room⟩ := band
  by_cases close : diagonal D-1≤2*a
  · omega
  · have use := feasible hi (Nat.le_of_lt (Nat.lt_of_not_ge close))
    have small : diagonal D-1-2*a≤2*k := by omega
    have sq := Nat.pow_le_pow_left small 2
    have cp : 0<diagonal D := by omega
    have decomp : (diagonal D-1)^2 + 2*diagonal D = (diagonal D)^2+1 := by
      obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero cp.ne'
      rw [eq,Nat.succ_sub_one,Nat.succ_eq_add_one]; ring
    have topSq : (diagonal D)^2≤2*D := Nat.sqrt_le' _
    have lower := use.mpr (by omega)
    omega

/-- The exact subtotal is indexed from the last row back toward the origin. -/
noncomputable def terminalSum (D k : ℕ) :=
  ∑ i∈range k, (rowTop D (height D-i) - (height D-i))

def lowerRows (D k : ℕ) := k - min k (height D + 1 - cutoff D)

/-- Charge one lost ordinate for every row on the lower diagonal. -/
theorem subtotal {D k : ℕ} (band : Band D k) :
    terminalSum D k + lowerRows D k = k*(diagonal D-2*height D) + k*(k-1) := by
  have count := band.1
  have center := (root_bounds D).1
  have rows (i : ℕ) (hi : i∈range k) :
      (rowTop D (height D-i) - (height D-i)) + (if height D-i<cutoff D then 1 else 0) =
        diagonal D-2*height D + 2*i := by
    have ik := mem_range.mp hi
    have h := two_labels band (a:=height D-i) (by omega) (Nat.sub_le ..)
    have up := upper_iff (D:=D) (a:=height D-i) (Nat.sub_le ..)
    have ab := (row_data (D:=D) (a:=height D-i) (Nat.sub_le ..)).1
    split_ifs <;> omega
  have eq := sum_congr rfl rows
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at eq
  have lost : (range k).filter (fun i => height D-i<cutoff D)=Ico (min k (height D+1-cutoff D)) k := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]; omega
  rw [sum_boole,lost,Nat.card_Ico] at eq
  have triangle : (∑ i∈range k, 2*i) = k*(k-1) := by
    rw [←mul_sum,mul_comm 2]
    exact sum_range_id_mul_two k
  simpa only [terminalSum,lowerRows,Nat.cast_id,triangle] using eq

/-- The exact row partition matches the ordinary geometric wedge count. -/
theorem wedge_partition {D k : ℕ} (fit : k≤height D) :
    (wedge D).card=(∑ a∈Ioc 0 (height D-k), (rowTop D a-a))+terminalSum D k := by
  let f := fun a => rowTop D a-a
  have total : (wedge D).card = ∑ a∈Ioc 0 (height D), f a := by
    rw [wedge_rows]
    have sets : Icc 1 (D/2).sqrt=Ioc 0 (height D) := by ext i; simp [height]; omega
    rw [sets]
    apply sum_congr rfl
    intro a _
    simp only [f,rowTop,pow_two]
  have tail : (∑ a∈Ioc (height D-k) (height D), f a) = terminalSum D k := by
    apply sum_bij' (fun a _ => height D-a) (fun i _ => height D-i)
    · intro a ha
      obtain ⟨lo,hi⟩ := mem_Ioc.mp ha
      apply mem_range.mpr; omega
    · intro i hi
      have := mem_range.mp hi
      apply mem_Ioc.mpr; omega
    · intro a ha
      obtain ⟨lo,hi⟩ := mem_Ioc.mp ha
      omega
    · intro i hi
      have := mem_range.mp hi
      omega
    · intro a ha
      obtain ⟨_,hi⟩ := mem_Ioc.mp ha
      rw [show height D-(height D-a)=a by omega]
  rw [total,←sum_Ioc_consecutive f (Nat.zero_le (height D-k)) (Nat.sub_le ..),tail]

/-- Closed arithmetic value of the full terminal subtotal. -/
def blockValue (D k : ℕ) :=
  k*(diagonal D-2*height D) + k*(k-1) - lowerRows D k

theorem block_value {D k : ℕ} (band : Band D k) : terminalSum D k=blockValue D k := by
  have h := subtotal band
  unfold blockValue
  omega

/-- Remove the certified rows from the original wedge evaluation. -/
theorem wedge_compressed {D k : ℕ} (band : Band D k) :
    (wedge D).card=(∑ a∈Ioc 0 (height D-k), (rowTop D a-a))+blockValue D k := by
  rw [wedge_partition band.1,block_value band]

set_option exponentiation.threshold 8192 in
private theorem full_height {D : ℕ} (size : 2^2047≤D) : 2^1023≤height D := by
  apply Nat.le_sqrt'.mpr
  apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
  exact (by decide +kernel : (2^1023)^2*2≤2^2047).trans size

set_option exponentiation.threshold 8192 in
/-- All 2048-bit cutoffs admit the same terminal block of 2^511 rows. -/
theorem full_band {D : ℕ} (size : 2^2047≤D) : Band D (2^511) := by
  have h := full_height size
  have c := (Nat.mul_le_mul_left 2 h).trans (root_bounds D).1
  exact ⟨(by decide +kernel : 2^511≤2^1023).trans h,
    (by decide +kernel : (2*2^511)^2+1≤2*(2*2^1023)).trans (Nat.mul_le_mul_left 2 c)⟩

set_option exponentiation.threshold 8192 in
/-- Number of positive rows left by this single block at full input size. -/
theorem remaining_rows {D : ℕ} (size : 2^2047≤D) : 2^1022<height D-2^511 := by
  have h := full_height size
  have room : 2^1022+2^511<2^1023 := by decide +kernel
  omega

/-- An exact strict two-square representation whose smaller coordinate
belongs to the specified terminal rows. -/
def Representation (D k a b : ℕ) : Prop :=
  height D-k<a ∧ a≤height D ∧ a<b ∧ a^2+b^2=D

private theorem representation_norm {D a b : ℕ} (ab : a≤b) (eq : a^2+b^2=D) :
    (a+b)^2+(b-a)^2=2*D := by
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le ab
  rw [Nat.add_sub_cancel_left,←eq]
  ring

/-- A row on the lower diagonal is strictly inside the circle throughout
this band. Every exact representation lies on the upper diagonal. -/
theorem representation_label {D k a b : ℕ} (band : Band D k) (rep : Representation D k a b) :
    a+b=diagonal D := by
  obtain ⟨lo,hi,ab,eq⟩ := rep
  have actual : rowTop D a=b := by rw [rowTop,←eq,Nat.add_sub_cancel_left,Nat.sqrt_eq']
  have either := two_labels band lo hi
  rw [actual] at either
  rcases either with low | hit
  · have ⟨base,upper⟩ := root_bounds D
    have ⟨fits,room⟩ := band
    have cp : diagonal D=(a+b)+1 := by omega
    have short : b-a<2*k := by omega
    have sq := Nat.pow_lt_pow_left short (by decide : 2≠0)
    have top : (diagonal D)^2≤2*D := Nat.sqrt_le' _
    have norm := representation_norm ab.le eq
    rw [cp] at top room
    nlinarith only [sq,top,room,norm]
  · exact hit

/-- The only possible ordered coordinates on the upper diagonal. -/
def candidate (D : ℕ) : ℕ×ℕ :=
  let a := (diagonal D-gap D (diagonal D))/2
  (a,diagonal D-a)

/-- One perfect-square test, a positive gap, integral coordinates, and the
original row bounds. -/
def accepts (D k : ℕ) : Bool :=
  let c := diagonal D
  let g := gap D c
  decide (g^2=2*D-c^2 ∧ 0<g ∧ g≤c ∧ (c-g)%2=0 ∧
    height D-k<(candidate D).1 ∧ (candidate D).1≤height D)

/-- The single checked candidate is equivalent to existence and gives both
coordinates of any strict terminal representation. -/
theorem representation_iff {D k a b : ℕ} (band : Band D k) :
    Representation D k a b ↔ accepts D k=true ∧ (a,b)=candidate D := by
  constructor
  · intro rep
    have sum := representation_label band rep
    obtain ⟨lo,hi,ab,eq⟩ := rep
    have norm := representation_norm ab.le eq
    rw [sum] at norm
    have delta : 2*D-(diagonal D)^2=(b-a)^2 := by omega
    have gapEq : gap D (diagonal D)=b-a := by rw [gap,delta,Nat.sqrt_eq']
    have candidateEq : candidate D=(a,b) := by
      unfold candidate
      rw [gapEq,←sum]
      apply Prod.ext <;> dsimp <;> omega
    refine ⟨?_,candidateEq.symm⟩
    simp only [accepts,decide_eq_true_eq,candidateEq,gapEq]
    exact ⟨delta.symm,by omega,by omega,by omega,lo,hi⟩
  · rintro ⟨check,ans⟩
    simp only [accepts,decide_eq_true_eq] at check
    obtain ⟨sq,gp,gc,par,lo,hi⟩ := check
    have ca : (candidate D).1=a := congrArg Prod.fst ans.symm
    have cb : (candidate D).2=b := congrArg Prod.snd ans.symm
    rw [ca] at lo hi
    change (diagonal D-gap D (diagonal D))/2=a at ca
    change diagonal D-(diagonal D-gap D (diagonal D))/2=b at cb
    have c : diagonal D=2*a+gap D (diagonal D) := by omega
    have bEq : b=a+gap D (diagonal D) := by omega
    have top : (diagonal D)^2≤2*D := Nat.sqrt_le' _
    have norm : (diagonal D)^2+(gap D (diagonal D))^2=2*D := by omega
    have eq : (diagonal D)^2+(gap D (diagonal D))^2=2*(a^2+b^2) := by
      calc
        _ = (2*a+gap D (diagonal D))^2+(gap D (diagonal D))^2 := by rw [←c]
        _ = _ := by rw [bEq]; ring
    exact ⟨lo,hi,by omega,by omega⟩

theorem exists_iff {D k : ℕ} (band : Band D k) :
    (∃ a b, Representation D k a b) ↔ accepts D k=true := by
  constructor
  · rintro ⟨a,b,good⟩
    exact ((representation_iff band).mp good).1
  · intro good
    exact ⟨(candidate D).1,(candidate D).2,(representation_iff band).mpr ⟨good,rfl⟩⟩

/-- An immediate exclusion requires only the parity of the upper diagonal. -/
theorem parity_required {D k a b : ℕ} (band : Band D k) (rep : Representation D k a b) :
    diagonal D%2=D%2 := by
  have square (x : ℕ) : x^2%2=x%2 := by
    rw [pow_two,Nat.mul_mod]
    have bin : x%2=0 ∨ x%2=1 := by omega
    rcases bin with h | h <;> rw [h]
  rw [←representation_label band rep,←rep.2.2.2,Nat.add_mod,Nat.add_mod (a^2),square,square]

private theorem h1 : height 100017=223 := (Nat.eq_sqrt.mpr (by decide +kernel)).symm
private theorem h2 : height 100016=223 := (Nat.eq_sqrt.mpr (by decide +kernel)).symm
private theorem h3 : height 100019=223 := (Nat.eq_sqrt.mpr (by decide +kernel)).symm
private theorem c1 : diagonal 100017=447 := (Nat.eq_sqrt.mpr (by decide +kernel)).symm
private theorem c2 : diagonal 100016=447 := (Nat.eq_sqrt.mpr (by decide +kernel)).symm
private theorem c3 : diagonal 100019=447 := (Nat.eq_sqrt.mpr (by decide +kernel)).symm
private theorem g1 : gap 100017 447=15 := (Nat.eq_sqrt.mpr (by decide +kernel)).symm
private theorem g2 : gap 100016 447=14 := (Nat.eq_sqrt.mpr (by decide +kernel)).symm
private theorem g3 : gap 100019 447=15 := (Nat.eq_sqrt.mpr (by decide +kernel)).symm
private theorem first : Band 100017 12 := by rw [Band,h1,c1]; decide
private theorem second : Band 100016 12 := by rw [Band,h2,c2]; decide

private theorem cut1 : cutoff 100017=216 := by rw [cutoff,c1,g1]
private theorem cut2 : cutoff 100016=217 := by rw [cutoff,c2,g2]
private theorem lost1 : lowerRows 100017 12=4 := by rw [lowerRows,h1,cut1]; decide
private theorem lost2 : lowerRows 100016 12=5 := by rw [lowerRows,h2,cut2]; decide
private theorem sum1 : terminalSum 100017 12=140 := by
  rw [block_value first,blockValue,c1,h1,lost1]
private theorem sum2 : terminalSum 100016 12=139 := by
  rw [block_value second,blockValue,c2,h2,lost2]
private theorem ans1 : candidate 100017=(216,231) := by rw [candidate,c1,g1]
private theorem ans2 : candidate 100016=(216,231) := by rw [candidate,c2,g2]
private theorem ans3 : candidate 100019=(216,231) := by rw [candidate,c3,g3]
private theorem hit1 : accepts 100017 12=true := by
  simp only [accepts,c1,g1,h1,ans1]; decide +kernel
private theorem hit2 : accepts 100016 12=false := by
  simp only [accepts,c2,g2,h2,ans2]; decide +kernel
private theorem hit3 : accepts 100019 12=false := by
  simp only [accepts,c3,g3,h3,ans3]; decide +kernel

/-- A nonconstant terminal block with an exact representation, followed by a
neighboring cutoff whose integer square-root remainder rejects the candidate. -/
theorem controls :
    Band 100017 12 ∧ height 100017=223 ∧ diagonal 100017=447 ∧ cutoff 100017=216 ∧
    lowerRows 100017 12=4 ∧ terminalSum 100017 12=140 ∧ candidate 100017=(216,231) ∧
    accepts 100017 12=true ∧ Band 100016 12 ∧ terminalSum 100016 12=139 ∧
    accepts 100016 12=false ∧ diagonal 100019%2=100019%2 ∧ accepts 100019 12=false :=
  ⟨first,h1,c1,cut1,lost1,sum1,ans1,hit1,second,sum2,hit2,by rw [c3],hit3⟩

end PrimeFactors.WedgeTerminalRows
