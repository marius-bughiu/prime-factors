import PrimeFactors.SignedBinaryWeight
import PrimeFactors.FloorSquareShift
import PrimeFactors.SignedFourDigitWindow
import Mathlib.Data.Nat.Prime.Basic

/-! A residue class of exponents can retain an entire factor even when
normalization changes the signed product word on other classes. -/
namespace PrimeFactors.SignedDigitResidueRead

open SignedBinaryWeight

/-- The signed integer contributed by all digits in one exponent class. -/
noncomputable def slice (d r : ℕ) (xs : List Digit) : ℤ :=
  (xs.map fun x => if x.1 % d = r then term x else 0).sum

private noncomputable def rowSlice (d r : ℕ) (x : Digit) (ys : List Digit) : ℤ :=
  (ys.map fun y => if (x.1+y.1) % d = r then term x*term y else 0).sum

/-- Count raw product occurrences with multiplicity and with their signs. -/
noncomputable def rawSlice (d r : ℕ) (xs ys : List Digit) : ℤ :=
  (xs.map fun x => rowSlice d r x ys).sum

theorem filtered (d r : ℕ) (xs : List Digit) :
    slice d r xs = value (xs.filter fun x => x.1 % d = r) := by
  induction xs with
  | nil => simp [slice,value]
  | cons x xs ih =>
    by_cases h : x.1%d=r
    · simp [slice,value,h,List.filter_cons] at ih ⊢
      exact ih
    · simpa [slice,value,h,List.filter_cons] using ih

private theorem grid_row {d r : ℕ} (x : Digit) (ys : List Digit) (grid : x.1%d=0) :
    rowSlice d r x ys=term x*slice d r ys := by
  induction ys with
  | nil => simp [rowSlice,slice]
  | cons y ys ih =>
    have eq : (x.1+y.1)%d=y.1%d := by rw [Nat.add_mod,grid,zero_add,Nat.mod_mod]
    change (if (x.1+y.1)%d=r then term x*term y else 0)+rowSlice d r x ys =
      term x*((if y.1%d=r then term y else 0)+slice d r ys)
    rw [eq,ih,mul_add]
    split_ifs <;> simp

/-- Shifts from a factor supported at multiples of d preserve every residue
class, even when multiple products land on the same exponent. -/
theorem grid_factor {d r : ℕ} (xs ys : List Digit) (grid : ∀ x∈xs, x.1%d=0) :
    rawSlice d r xs ys=value xs*slice d r ys := by
  induction xs with
  | nil => simp [rawSlice,value]
  | cons x xs ih =>
    change rowSlice d r x ys+rawSlice d r xs ys=(term x+value xs)*slice d r ys
    rw [grid_row _ _ (grid _ List.mem_cons_self),ih (fun z hz => grid z (List.mem_cons_of_mem _ hz)),add_mul]

/-- A scalar equality on the selected slice suffices. Other slices and the
total number of raw versus normalized digits may all change. -/
theorem gcd_read {p q d r : ℕ} (xs ys : List Digit) (rep : value xs=p)
    (grid : ∀ x∈xs, x.1%d=0)
    (preserved : slice d r (target (p*q))=rawSlice d r xs ys) :
    Nat.gcd (p*q) (slice d r (target (p*q))).natAbs=p*Nat.gcd q (slice d r ys).natAbs := by
  rw [preserved,grid_factor _ _ grid,rep,Int.natAbs_mul,Int.natAbs_natCast,Nat.gcd_mul_left]

/-- A single off-grid term gives a scaled signed copy of p itself. -/
theorem single {p d r : ℕ} {word xs ys : List Digit} {digit : Digit}
    (rep : value xs=p) (grid : ∀ x∈xs, x.1%d=0)
    (onlyOne : (ys.filter fun y => y.1%d=r)=[digit])
    (preserved : slice d r word=rawSlice d r xs ys) :
    slice d r word=(p:ℤ)*term digit := by
  rw [preserved,grid_factor _ _ grid,rep,filtered,onlyOne]
  simp [value]

/-- For an odd cofactor, that copy gives p exactly via a single gcd. -/
theorem single_gcd {p q d r : ℕ} {xs ys : List Digit} {digit : Digit}
    (odd : Odd q) (rep : value xs=p) (grid : ∀ x∈xs, x.1%d=0)
    (onlyOne : (ys.filter fun y => y.1%d=r)=[digit])
    (preserved : slice d r (target (p*q))=rawSlice d r xs ys) :
    Nat.gcd (p*q) (slice d r (target (p*q))).natAbs=p := by
  rw [gcd_read _ _ rep grid preserved,filtered,onlyOne]
  have mag : (term digit).natAbs=2^digit.1 := by
    rcases digit with ⟨i,b⟩
    cases b <;> simp [term,sign,Int.natAbs_pow]
  simp only [value,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,mag,
    (odd.coprime_two_right.pow_right digit.1).gcd_eq_one,mul_one]

private theorem value_dvd (k : ℕ) (xs : List Digit) (above : ∀ x∈xs, k≤x.1) :
    (2:ℤ)^k ∣ value xs := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    change (2:ℤ)^k ∣ term x+value xs
    exact dvd_add ((pow_dvd_pow _ (above _ List.mem_cons_self)).trans (dvd_mul_left _ _))
      (ih fun y hy => above y (List.mem_cons_of_mem _ hy))

private theorem first_coeff {x : Digit} {xs : List Digit}
    (ordered : (x::xs).Pairwise (fun a b => a.1+2 ≤ b.1)) :
    ∃ t : ℤ, value (x::xs)=2^x.1*(sign x.2+4*t) := by
  obtain ⟨t,tval⟩ := value_dvd (x.1+2) xs (List.pairwise_cons.mp ordered).1
  refine ⟨t,?_⟩
  change sign x.2*2^x.1+value xs=_
  rw [tval,pow_add]
  ring

private theorem next_not_dvd {x : Digit} {xs : List Digit}
    (ordered : (x::xs).Pairwise (fun a b => a.1+2 ≤ b.1)) :
    ¬ (2:ℤ)^(x.1+1) ∣ value (x::xs) := by
  obtain ⟨t,val⟩ := first_coeff ordered
  rintro ⟨c,hc⟩
  rw [val,pow_succ,mul_assoc] at hc
  have eq := mul_left_cancel₀ (show (2:ℤ)^x.1≠0 by positivity) hc
  cases h : x.2 <;> simp [h,sign] at eq <;> omega

private theorem first_le {x y : Digit} {xs ys : List Digit}
    (xo : (x::xs).Pairwise (fun a b => a.1+2 ≤ b.1))
    (yo : (y::ys).Pairwise (fun a b => a.1+2 ≤ b.1))
    (eq : value (x::xs)=value (y::ys)) : x.1≤y.1 := by
  by_contra! h
  apply next_not_dvd yo
  rw [← eq]
  apply value_dvd
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hz
  · omega
  · have := (List.pairwise_cons.mp xo).1 z hz
    omega

/-- An increasing list with at least one unused position between digits is
the unique nonadjacent signed representation of its integer value. -/
theorem separated_unique (xs ys : List Digit)
    (xo : xs.Pairwise (fun a b => a.1+2 ≤ b.1))
    (yo : ys.Pairwise (fun a b => a.1+2 ≤ b.1)) (eq : value xs=value ys) : xs=ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact False.elim (next_not_dvd yo (eq ▸ (by simp [value])))
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (next_not_dvd xo (eq ▸ (by simp [value])))
    | cons y ys =>
      have index := le_antisymm (first_le xo yo eq) (first_le yo xo eq.symm)
      obtain ⟨v,hv⟩ := first_coeff xo
      obtain ⟨w,hw⟩ := first_coeff yo
      have scaled := eq
      rw [hv,hw,←index] at scaled
      have hs := mul_left_cancel₀ (show (2:ℤ)^x.1≠0 by positivity) scaled
      have bit : x.2=y.2 := by
        cases hx : x.2 <;> cases hy : y.2 <;> simp [hx,hy,sign] at hs ⊢ <;> omega
      have same : x=y := Prod.ext index bit
      subst y
      have tail : value xs=value ys := by
        apply add_left_cancel (a:=term x)
        change value (x::xs)=value (x::ys)
        exact eq
      exact congrArg (List.cons x) (ih _ (List.pairwise_cons.mp xo).2 (List.pairwise_cons.mp yo).2 tail)

/-- Checking a separately normalized word for the product needs only its
integer value, signs and spacing. -/
theorem target_of_separated {n : ℕ} (word : List Digit)
    (ordered : word.Pairwise (fun a b => a.1+2 ≤ b.1)) (rep : value word=n) :
    target n=word :=
  separated_unique _ _ (target_spec n).2.2.1 ordered ((target_spec n).1.trans rep.symm)

/-- Multiply a signed digit by another signed power of two. -/
def shift (b x : Digit) : Digit := (b.1+x.1,b.2==x.2)

private theorem term_shift (b x : Digit) : term (shift b x)=term x*term b := by
  obtain ⟨i,s⟩ := b
  obtain ⟨j,t⟩ := x
  cases s <;> cases t <;> simp [term,sign,shift,pow_add,mul_comm]

private theorem value_shift (b : Digit) (xs : List Digit) :
    value (xs.map (shift b))=value xs*term b := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    change term (shift b x)+value (xs.map (shift b))=(term x+value xs)*term b
    rw [term_shift,ih,add_mul]

/-- Independently normalize the regular part of q times p. If those digits
avoid the selected lane and merge nonadjacently with the shifted copy of p,
then the canonical public target has the desired slice. This certificate
uses no prior comparison against the public target. -/
theorem protected_merge {p q d r : ℕ} (xs regular merged : List Digit) (b : Digit)
    (rep : value xs=p) (grid : ∀ x∈xs, x.1%d=0) (lane : b.1%d=r)
    (rest : value regular=(p:ℤ)*((q:ℤ)-term b))
    (away : ∀ x∈regular, x.1%d≠r)
    (merge : merged.Perm (regular++xs.map (shift b)))
    (ordered : merged.Pairwise (fun a z => a.1+2≤z.1)) :
    slice d r (target (p*q))=(p:ℤ)*term b := by
  have values : value merged=value (regular++xs.map (shift b)) := (merge.map term).sum_eq
  have add (a c : List Digit) : value (a++c)=value a+value c := by simp [value]
  rw [add,value_shift,rest,rep] at values
  have canonical := target_of_separated merged ordered (n:=p*q) (by push_cast; linear_combination values)
  rw [canonical]
  have lanes : slice d r merged=slice d r (regular++xs.map (shift b)) :=
    (merge.map (fun x : Digit => if x.1%d=r then term x else 0)).sum_eq
  rw [lanes,filtered,List.filter_append]
  have noRegular : regular.filter (fun x => decide (x.1%d=r))=[] := by
    exact List.filter_eq_nil_iff.mpr (fun x hx => by simp [away x hx])
  have allShifted : (xs.map (shift b)).filter (fun x => decide (x.1%d=r))=xs.map (shift b) := by
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    simp [shift,Nat.add_mod (b.1),grid y hy,←lane]
  rw [noRegular,allShifted,List.nil_append,value_shift,rep]

/-- A signed nonadjacent expansion of a coefficient with magnitude at most
2^w stays in offsets 0 through w. This bounds the carry reach of one
regular radix block before applying the band criterion. -/
theorem coefficient_height {xs : List Digit} {w : ℕ}
    (ordered : xs.Pairwise (fun a z => a.1+2≤z.1)) (bound : |value xs|≤(2:ℤ)^w) :
    ∀ x∈xs, x.1≤w := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton ys a _ =>
    obtain ⟨oy,_,early⟩ := List.pairwise_append.mp ordered
    have top : a.1≤w := by
      by_contra! h
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show a.1≠0 by omega)
      have small : |value ys|<(2:ℤ)^k :=
        SignedFourDigitWindow.abs_value_lt (oy.imp (by intro x y g; omega))
          (fun x hx => by have := early x hx a (by simp); omega)
      have upper := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show w≤k by omega)
      have total : value (ys++[a])=value ys+term a := by simp [value]
      rw [total] at bound
      obtain ⟨lo,hi⟩ := abs_le.mp bound
      obtain ⟨min',max'⟩ := abs_lt.mp small
      cases ha : a.2 <;> simp only [term,sign,ha,Bool.false_eq_true,if_false,if_true,
        neg_one_mul,one_mul,hk,pow_succ] at lo hi <;> omega
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · have := early x hx a (by simp)
      omega
    · simpa only [List.mem_singleton.mp hx] using top

private theorem band_gap {d w r a b : ℕ} (left : w+2≤r) (right : r+2≤d)
    (low : a%d≤w) (high : b%d=r) : a+2≤b ∨ b+2≤a := by
  by_contra! h
  have cases' : a=b ∨ a+1=b ∨ b+1=a := by omega
  rcases cases' with rfl|rfl|rfl
  · omega
  · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1<d),
      Nat.mod_eq_of_lt (by omega : a%d+1<d)] at high
    omega
  · rw [Nat.add_mod, high,Nat.mod_eq_of_lt (by omega : 1<d),Nat.mod_eq_of_lt (by omega : r+1<d)] at low
    omega

/-- A margin of one unused position on each side of the protected residue
forces the canonical merge. The regular digits may include arbitrary carries
within the lower band of each radix block. -/
theorem protected_band {p q d r w : ℕ} (xs regular : List Digit) (b : Digit)
    (rep : value xs=p) (grid : ∀ x∈xs, x.1%d=0) (lane : b.1%d=r)
    (rest : value regular=(p:ℤ)*((q:ℤ)-term b))
    (xs_order : xs.Pairwise (fun a z => a.1+2≤z.1))
    (reg_order : regular.Pairwise (fun a z => a.1+2≤z.1))
    (band : ∀ x∈regular, x.1%d≤w) (left : w+2≤r) (right : r+2≤d) :
    slice d r (target (p*q))=(p:ℤ)*term b := by
  let combined := regular++xs.map (shift b)
  let cmp (x y : Digit) := decide (x.1≤y.1)
  let word := combined.mergeSort cmp
  have perm : word.Perm combined := List.mergeSort_perm _ _
  have near (x : Digit) (hx : x∈xs.map (shift b)) : x.1%d=r := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    simp [shift,Nat.add_mod (b.1),grid y hy,←lane]
  have ord : (xs.map (shift b)).Pairwise (fun a z => a.1+2≤z.1) :=
    List.pairwise_map.mpr (xs_order.imp (by intro a z gap; simp only [shift]; omega))
  let apart (a z : Digit) := a.1+2≤z.1 ∨ z.1+2≤a.1
  have both : combined.Pairwise apart := List.pairwise_append.mpr
    ⟨reg_order.imp Or.inl,ord.imp Or.inl,fun x hx y hy => band_gap left right (band x hx) (near y hy)⟩
  have gaps : word.Pairwise apart := perm.symm.pairwise both (fun h => h.symm)
  have sorted : word.Pairwise (fun a z => cmp a z=true) := List.sorted_mergeSort (le:=cmp)
    (by intro a z c az zc; change decide (a.1≤c.1)=true; exact decide_eq_true (le_trans (of_decide_eq_true az) (of_decide_eq_true zc)))
    (by intro a z; simpa [cmp] using le_total a.1 z.1) combined
  apply protected_merge xs regular word b rep grid lane rest (fun x hx => by have := band x hx; omega) perm
  apply (sorted.and gaps).imp
  intro a z pair
  have o : a.1≤z.1 := of_decide_eq_true pair.1
  rcases pair.2 with good|opp
  · exact good
  · omega

private noncomputable def coeffWord (z : ℤ) : List Digit :=
  if 0≤z then target z.natAbs else (target z.natAbs).map (shift (0,false))

private theorem coeff_spec (z : ℤ) : value (coeffWord z)=z ∧
    (coeffWord z).Pairwise (fun a b => a.1+2≤b.1) := by
  have spec := target_spec z.natAbs
  unfold coeffWord
  split_ifs with h
  · exact ⟨by rw [spec.1,Int.natCast_natAbs,abs_of_nonneg h],spec.2.2.1⟩
  · constructor
    · rw [value_shift,spec.1,Int.natCast_natAbs,abs_of_neg (lt_of_not_ge h)]
      simp [term,sign]
    · exact List.pairwise_map.mpr (spec.2.2.1.imp (by simp [shift]))

private noncomputable def placed (d : ℕ) (c : ℕ × ℤ) : List Digit :=
  (coeffWord c.2).map (shift (c.1*d,true))

private theorem block_sum (d : ℕ) (blocks : List (ℕ × ℤ)) :
    value (blocks.flatMap (placed d))=(blocks.map fun c => c.2*(2:ℤ)^(c.1*d)).sum := by
  induction blocks with
  | nil => simp [value]
  | cons c cs ih =>
    rw [List.flatMap_cons,show ∀ x y, value (x++y)=value x+value y by simp [value],ih]
    simp [placed,value_shift,(coeff_spec c.2).1,term,sign]

/-- A coefficient-only sufficient condition. Write the regular product in
radix 2^d with signed coefficients of magnitude at most 2^w and distinct
increasing block indices. A single term at residue r is protected whenever
w+2 ≤ r and r+2 ≤ d. No digit of the normalized product is an input. -/
theorem coefficient_blocks {p q d r w : ℕ} (xs : List Digit) (b : Digit)
    (blocks : List (ℕ × ℤ)) (rep : value xs=p) (grid : ∀ x∈xs, x.1%d=0)
    (xs_order : xs.Pairwise (fun a z => a.1+2≤z.1)) (lane : b.1%d=r)
    (coeffs : (blocks.map fun c => c.2*(2:ℤ)^(c.1*d)).sum=(p:ℤ)*((q:ℤ)-term b))
    (indices : blocks.Pairwise (fun c e => c.1<e.1))
    (sm : ∀ c∈blocks, |c.2|≤(2:ℤ)^w) (left : w+2≤r) (right : r+2≤d) :
    slice d r (target (p*q))=(p:ℤ)*term b := by
  have height (c) (hc : c∈blocks) (x) (hx : x∈coeffWord c.2) : x.1≤w :=
    coefficient_height (coeff_spec _).2 (by rw [(coeff_spec _).1]; exact sm c hc) x hx
  apply protected_band xs (blocks.flatMap (placed d)) b rep grid lane
    ((block_sum d blocks).trans coeffs) xs_order _ _ left right
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro c _
      exact List.pairwise_map.mpr ((coeff_spec c.2).2.imp (by intro a z gap; simp only [shift]; omega))
    · apply indices.imp_of_mem
      intro c e hc _ earlier u hu v hv
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hv
      have small := height c hc x hx
      have spacing := Nat.mul_le_mul_right d (show c.1+1≤e.1 by omega)
      rw [Nat.add_mul,one_mul] at spacing
      change c.1*d+x.1+2≤e.1*d+y.1
      omega
  · intro z hz
    obtain ⟨c,hc,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    have small := height c hc x hx
    change (c.1*d+x.1)%d≤w
    simpa [Nat.add_mod (c.1*d),Nat.mod_eq_of_lt (by omega : x.1<d)] using small

/-- A grid and an isolated digit alone do not ensure protection.
At 239 times 191 the normalized class at stride four has gcd one. -/
theorem unprotected_control :
    slice 4 2 (target (239*191))= -16320 ∧ Nat.gcd (239*191) 16320=1 ∧
    (239:ℤ)*(-(2^6))= -15296 := by
  let word : List Digit := [(0,true),(4,true),(6,true),(9,true),(12,false),(14,false),(16,true)]
  have can : target (239*191)=word := target_of_separated word (by decide) (by decide +revert)
  rw [can]
  decide

/-- Removing the complete power of two from a signed single-term copy gives
the odd factor without even computing a gcd with the product. -/
theorem odd_part {S : ℤ} {p : ℕ} (b : Digit) (odd : Odd p) (copy : S=(p:ℤ)*term b) :
    S.natAbs / FloorSquareShift.twoPart S.natAbs=p := by
  have mag : (term b).natAbs=2^b.1 := by
    rcases b with ⟨i,s⟩
    cases s <;> simp [term,sign,Int.natAbs_pow]
  rw [copy,Int.natAbs_mul,Int.natAbs_natCast,mag,FloorSquareShift.twoPart_odd_mul _ odd,
    Nat.mul_div_cancel _ (by positivity)]

end PrimeFactors.SignedDigitResidueRead
