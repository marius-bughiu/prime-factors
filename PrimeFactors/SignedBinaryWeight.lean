import Mathlib.Data.Nat.EvenOddRec
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! Compute a minimum-weight signed binary expansion of a public natural number.
The comparison class allows arbitrary lists of signed powers, including repeated
exponents. Choosing the even quotient in the odd step gives nonadjacent digits. -/
namespace PrimeFactors.SignedBinaryWeight

abbrev Digit := ℕ × Bool

def sign (b : Bool) : ℤ := if b then 1 else -1
def term (a : Digit) : ℤ := sign a.2 * 2^a.1
noncomputable def value (xs : List Digit) : ℤ := (xs.map term).sum

/-- The state holds the minimal costs for two consecutive numbers. -/
def costs : ℕ → ℕ × ℕ := Nat.evenOddRec (0,1)
  (fun _ z => (z.1,1+min z.1 z.2)) (fun _ z => (1+min z.1 z.2,z.2))

def cost (n : ℕ) := (costs n).1

private theorem costs_zero : costs 0=(0,1) := by simp [costs]
private theorem costs_even (n : ℕ) : costs (2*n)=((costs n).1,1+min (costs n).1 (costs n).2) := by
  unfold costs
  rw [Nat.evenOddRec_even _ _ _ (by decide)]
private theorem costs_odd (n : ℕ) : costs (2*n+1)=(1+min (costs n).1 (costs n).2,(costs n).2) := by
  unfold costs
  rw [Nat.evenOddRec_odd _ _ _ (by decide)]

private theorem costs_one : costs 1=(1,1) := by
  rw [show 1=2*0+1 by decide,costs_odd,costs_zero]
  decide

private theorem next (n : ℕ) : (costs n).2=cost (n+1) := by
  induction n using Nat.evenOddRec with
  | h0 => simp only [cost,costs_zero,Nat.zero_add,costs_one]
  | h_even n _ => simp only [cost,costs_even,costs_odd]
  | h_odd n ih => rw [costs_odd,show 2*n+1+1=2*(n+1) by omega,cost,costs_even]; exact ih

theorem cost_zero : cost 0=0 := by simp [cost,costs_zero]
theorem cost_double (n : ℕ) : cost (2*n)=cost n := by simp only [cost,costs_even]
theorem cost_odd (n : ℕ) : cost (2*n+1)=1+min (cost n) (cost (n+1)) := by
  change (costs (2*n+1)).1=_
  rw [costs_odd,←next]
  rfl

theorem adjacent (n : ℕ) : cost n≤cost (n+1)+1 ∧ cost (n+1)≤cost n+1 := by
  induction n using Nat.evenOddRec with
  | h0 => simp only [cost,costs_zero,Nat.zero_add,costs_one]; decide
  | h_even n ih => rw [cost_double,cost_odd]; omega
  | h_odd n ih => rw [show 2*n+1+1=2*(n+1) by omega,cost_double,cost_odd]; omega

/-- Changing an integer by any one binary power changes its cost by at most one. -/
theorem power_step (n k : ℕ) : cost (n+2^k)≤cost n+1 ∧ cost n≤cost (n+2^k)+1 := by
  induction k generalizing n with
  | zero => simpa only [pow_zero] using (adjacent n).symm
  | succ k ih =>
    obtain ⟨m,ev|od⟩ := Nat.even_or_odd' n
    · rw [ev,show 2*m+2^(k+1)=2*(m+2^k) by rw [pow_succ]; ring,cost_double,cost_double]
      exact ih m
    · rw [od,show 2*m+1+2^(k+1)=2*(m+2^k)+1 by rw [pow_succ]; ring,cost_odd,cost_odd,
        show m+2^k+1=(m+1)+2^k by omega]
      have := ih m
      have := ih (m+1)
      omega

/-- Separate positive and negative terms so that intermediate natural numbers
never require truncated subtraction. -/
private def powers (b : Bool) : List Digit → List ℕ
  | [] => []
  | a::xs => if a.2=b then a.1::powers b xs else powers b xs
private noncomputable def unsigned (xs : List ℕ) : ℕ := (xs.map (fun k => 2^k)).sum

private theorem split_signs (xs : List Digit) :
    value xs=(unsigned (powers true xs):ℤ)-unsigned (powers false xs) ∧
    (powers true xs).length+(powers false xs).length=xs.length := by
  induction xs with
  | nil => simp [value,powers,unsigned]
  | cons a xs ih =>
    obtain ⟨mag,len⟩ := ih
    change term a+value xs=_ ∧ _
    rw [mag]
    cases h : a.2 <;> simp [powers,unsigned,term,sign,h] <;> omega

private theorem sum_steps (xs : List ℕ) (n : ℕ) :
    cost (n+unsigned xs)≤cost n+xs.length ∧ cost n≤cost (n+unsigned xs)+xs.length := by
  induction xs generalizing n with
  | nil => simp [unsigned]
  | cons a xs ih =>
    have := power_step n a
    have := ih (n+2^a)
    change cost (n+(2^a+unsigned xs))≤cost n+(xs.length+1) ∧ cost n≤cost (n+(2^a+unsigned xs))+(xs.length+1)
    rw [←Nat.add_assoc]
    omega

/-- Every representation of a nonnegative `N`, even with repeated signed
powers and arbitrarily ordered digits, uses at least the computed cost. -/
theorem lower {N : ℕ} (xs : List Digit) (rep : value xs=N) : cost N≤xs.length := by
  obtain ⟨mag,len⟩ := split_signs xs
  have equal : N+unsigned (powers false xs)=unsigned (powers true xs) := by omega
  have neg := (sum_steps (powers false xs) N).2
  rw [equal] at neg
  have pos := (sum_steps (powers true xs) 0).1
  rw [Nat.zero_add,cost_zero,Nat.zero_add] at pos
  omega

/-- For an odd number choose the smaller-cost quotient. The even quotient
is always a minimizer, ensuring that the next digit position is empty. -/
private theorem prefer_even (n : ℕ) :
    min (cost n) (cost (n+1))=if n%2=0 then cost n else cost (n+1) := by
  obtain ⟨m,ev|od⟩ := Nat.even_or_odd' n
  · rw [ev,if_pos (by omega),cost_double,cost_odd]
    have := adjacent m
    omega
  · rw [od,if_neg (by omega),show 2*m+1+1=2*(m+1) by omega,cost_double,cost_odd]
    have := adjacent m
    omega

private def raiseBit (d : Digit) : Digit := (d.1+1,d.2)
private def doubleWord : List Digit → List Digit
  | [] => []
  | a::xs => raiseBit a::doubleWord xs

private theorem double_as_map (xs : List Digit) : doubleWord xs=xs.map raiseBit := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [doubleWord,ih]

private def oddWord (n : ℕ) (a b : List Digit) :=
  if n%2=0 then (0,true)::doubleWord a else (0,false)::doubleWord b

/-- Word states follow the same binary recursion as the numeric costs. -/
private def words : ℕ → List Digit × List Digit := Nat.evenOddRec ([],[(0,true)])
  (fun n z => (doubleWord z.1,oddWord n z.1 z.2))
  (fun n z => (oddWord n z.1 z.2,doubleWord z.2))

/-- The computed public target, in increasing order and with `true` for a positive sign. -/
def target (n : ℕ) : List Digit := (words n).1

private theorem double_value (xs : List Digit) : value (doubleWord xs)=2*value xs := by
  induction xs with
  | nil => simp [value,doubleWord]
  | cons a xs ih =>
    change term (raiseBit a)+value (doubleWord xs)=2*(term a+value xs)
    rw [ih]; simp only [term,raiseBit,pow_succ]; ring

private structure Good (n : ℕ) (xs : List Digit) : Prop where
  represents : value xs=n
  length_eq : xs.length=cost n
  apart : xs.Pairwise (fun a b => a.1+2≤b.1)
  even_empty : n%2=0 → ∀ a∈xs, 0<a.1

private theorem double_good {n : ℕ} {a : List Digit} (good : Good n a) : Good (2*n) (doubleWord a) where
  represents := by rw [double_value,good.represents]; norm_cast
  length_eq := by simp [double_as_map,good.length_eq,cost_double]
  apart := by rw [double_as_map]; exact List.pairwise_map.mpr (good.apart.imp (by intro x y le; dsimp [raiseBit]; omega))
  even_empty := by intro _ x hx; rw [double_as_map] at hx; obtain ⟨d,_,rfl⟩ := List.mem_map.mp hx; simp [raiseBit]

private theorem odd_good {n : ℕ} {a b : List Digit} (ga : Good n a) (gb : Good (n+1) b) :
    Good (2*n+1) (oddWord n a b) := by
  have dA := double_good ga
  have dB := double_good gb
  constructor
  · dsimp [oddWord]
    split
    · change 1+value (doubleWord a)=_; rw [double_value,ga.represents]; push_cast; ring
    · change -1+value (doubleWord b)=_; rw [double_value,gb.represents]; push_cast; ring
  · rw [cost_odd,prefer_even]
    unfold oddWord
    split <;> simp [double_as_map,ga.length_eq,gb.length_eq,Nat.add_comm]
  · unfold oddWord
    split
    · rename_i even
      refine List.pairwise_cons.mpr ⟨?_,dA.apart⟩
      intro d hd
      rw [double_as_map] at hd
      obtain ⟨d,mem,rfl⟩ := List.mem_map.mp hd
      have := ga.even_empty even d mem
      change 0+2≤d.1+1; omega
    · rename_i odd
      refine List.pairwise_cons.mpr ⟨?_,dB.apart⟩
      intro d hd
      rw [double_as_map] at hd
      obtain ⟨d,mem,rfl⟩ := List.mem_map.mp hd
      have := gb.even_empty (by omega) d mem
      change 0+2≤d.1+1; omega
  · omega

private theorem states_good (n : ℕ) : Good n (words n).1 ∧ Good (n+1) (words n).2 := by
  induction n using Nat.evenOddRec with
  | h0 =>
    rw [show words 0=([],[(0,true)]) by simp [words]]
    change Good 0 [] ∧ Good 1 [(0,true)]
    exact ⟨⟨by rfl,by simp [cost_zero],by simp,by simp⟩,⟨by rfl,by simp [cost,costs_one],by simp,by simp⟩⟩
  | h_even n ih =>
    unfold words
    rw [Nat.evenOddRec_even _ _ _ (by decide)]
    exact ⟨double_good ih.1,odd_good ih.1 ih.2⟩
  | h_odd n ih =>
    unfold words
    rw [Nat.evenOddRec_odd _ _ _ (by decide)]
    exact ⟨odd_good ih.1 ih.2,by rw [show 2*n+1+1=2*(n+1) by omega]; exact double_good ih.2⟩

/-- A signed nonadjacent target of minimum length, computed solely from `n`. -/
theorem target_spec (n : ℕ) : value (target n)=n ∧ (target n).length=cost n ∧
    (target n).Pairwise (fun a b => a.1+2≤b.1) ∧
    ∀ xs : List Digit, value xs=n → (target n).length≤xs.length := by
  have good := (states_good n).1
  exact ⟨good.represents,good.length_eq,good.apart,fun xs val => good.length_eq ▸ lower xs val⟩

/-- Pairwise multiplication of the signed powers in two words. Exponents that
coincide are retained, so the resulting length is exactly the product of lengths. -/
private def mulDigit (x y : Digit) : Digit := (x.1+y.1,x.2==y.2)

private theorem term_mul (x y : Digit) : term (mulDigit x y)=term x*term y := by
  obtain ⟨i,s⟩ := x
  obtain ⟨j,t⟩ := y
  cases s <;> cases t <;> simp [term,sign,mulDigit,pow_add]

private theorem value_append (xs ys : List Digit) : value (xs++ys)=value xs+value ys := by
  simp [value]

private theorem value_mul_map (x : Digit) (ys : List Digit) :
    value (ys.map (mulDigit x))=term x*value ys := by
  induction ys with
  | nil => simp [value]
  | cons y ys ih =>
    change term (mulDigit x y)+value (ys.map (mulDigit x))=term x*(term y+value ys)
    rw [term_mul,ih,mul_add]

private noncomputable def productWord (xs ys : List Digit) : List Digit :=
  xs.flatMap (fun x => ys.map (mulDigit x))

private theorem product_spec (xs ys : List Digit) : value (productWord xs ys)=value xs*value ys ∧
    (productWord xs ys).length=xs.length*ys.length := by
  induction xs with
  | nil => simp [value,productWord]
  | cons x xs ih =>
    change value (ys.map (mulDigit x)++productWord xs ys)=(term x+value xs)*value ys ∧
      (ys.map (mulDigit x)++productWord xs ys).length=(xs.length+1)*ys.length
    rw [value_append,value_mul_map,ih.1,add_mul,List.length_append,List.length_map,ih.2]
    simp [Nat.add_mul,Nat.add_comm]

/-- The nonadjacent target of a product is no longer than the raw signed
multiplication table, at any bit width and without an assumption about carries. -/
theorem product_budget {N : ℕ} (a b : List Digit) (prod : value a*value b=N) :
    (target N).length≤a.length*b.length := by
  obtain ⟨rep,len⟩ := product_spec a b
  rw [←len]
  exact (target_spec N).2.2.2 _ (rep.trans prod)

theorem target_distinct (n : ℕ) : ((target n).map Prod.fst).Nodup := by
  apply List.pairwise_map.mpr
  exact (target_spec n).2.2.1.imp (by intro a b gap; dsimp; omega)

end PrimeFactors.SignedBinaryWeight
