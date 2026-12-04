import PrimeFactors.SignedWeightedMaskPopulation

/-! A zero sum obtained by multiplying each nonadjacent signed digit by
one, two or four pairs each low four with an opposite one two positions
above it. In particular, no digit of weight two occurs. -/
namespace PrimeFactors.SignedBandWordCancellation
open SignedBinaryWeight SignedWeightedMaskPopulation

private theorem high_dvd (w : ℕ → ℤ) (xs : List Digit) (e : ℕ)
    (lo : ∀ a ∈ xs, e ≤ a.1) : (2 : ℤ)^e ∣ readWord w xs := by
  induction xs with
  | nil => simp [readWord]
  | cons a xs ih =>
    change (2 : ℤ)^e ∣ w a.1*term a + readWord w xs
    exact dvd_add (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (pow_dvd_pow _ (lo a List.mem_cons_self)) (sign a.2)) _)
      (ih fun b hb => lo b (List.mem_cons_of_mem _ hb))

private theorem first_weight (w : ℕ → ℤ) (x : Digit) (xs : List Digit) (k : ℕ)
    (below : ∀ a ∈ xs, x.1+k ≤ a.1) (zero : readWord w (x::xs)=0) :
    (2 : ℤ)^k ∣ w x.1 * sign x.2 := by
  obtain ⟨z,hz⟩ := high_dvd w xs _ below
  change w x.1*(sign x.2*2^x.1)+readWord w xs=0 at zero
  rw [hz,pow_add] at zero
  have eq : (2:ℤ)^x.1*(w x.1*sign x.2+2^k*z)=0 := by linear_combination zero
  have cancel := (mul_eq_zero.mp eq).resolve_left (by positivity)
  exact ⟨-z, by linear_combination cancel⟩

private theorem sign_cases (b : Bool) : sign b=1 ∨ sign b=(-1) := by
  cases b <;> simp [sign]

/-- Each lowest occurrence must be a four, matched immediately by an
oppositely signed one exactly two source positions higher. -/
theorem no_middle (w : ℕ → ℤ) :
    ∀ (xs : List Digit), xs.Pairwise (fun a b => a.1+2≤b.1) →
      (∀ a∈xs,w a.1=1 ∨ w a.1=2 ∨ w a.1=4) → readWord w xs=0 →
      ∀ a∈xs,w a.1≠2
  | [],_,_,_ => by simp
  | [x],_,colors,zero => by
    obtain ⟨z,hz⟩ := first_weight w x [] 3 (by simp) zero
    have choices := colors x (by simp)
    norm_num at hz
    rcases sign_cases x.2 with s|s <;> rw [s] at hz <;> rcases choices with h|h|h <;> omega
  | x::y::xs,apart,colors,zero => by
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp apart
    obtain ⟨after,ordered⟩ := List.pairwise_cons.mp rest
    have cx := colors x List.mem_cons_self
    have cy := colors y (by simp)
    have gap := before y List.mem_cons_self
    have four : w x.1=4 := by
      obtain ⟨z,hz⟩ := first_weight w x (y::xs) 2 before zero
      norm_num at hz
      rcases sign_cases x.2 with s|s <;> rw [s] at hz <;> rcases cx with h|h|h <;> omega
    have eq : y.1=x.1+2 := by
      by_contra diff
      have far (a : Digit) (ha : a∈y::xs) : x.1+3≤a.1 := by
        rcases List.mem_cons.mp ha with rfl|ha
        · omega
        · have := after a ha
          omega
      obtain ⟨z,hz⟩ := first_weight w x (y::xs) 3 far zero
      norm_num at hz
      rcases sign_cases x.2 with s|s <;> rw [s,four] at hz <;> omega
    obtain ⟨z,hz⟩ := high_dvd w xs (x.1+4) (fun a ha => by have := after a ha; omega)
    change w x.1*(sign x.2*2^x.1)+(w y.1*(sign y.2*2^y.1)+readWord w xs)=0 at zero
    rw [four,eq,hz,pow_add,pow_add] at zero
    norm_num at zero
    have reduced : (2:ℤ)^x.1*(4*(sign x.2+w y.1*sign y.2+4*z))=0 := by
      rw [eq]
      linear_combination zero
    have scaled := (mul_eq_zero.mp reduced).resolve_left (by positivity)
    have cancel : sign x.2+w y.1*sign y.2+4*z=0 := by linarith
    have matched : w y.1=1 ∧ z=0 := by
      rcases sign_cases x.2 with s|s <;> rcases sign_cases y.2 with t|t <;>
        rw [s,t] at cancel <;> rcases cy with h|h|h <;> rw [h] at cancel <;> omega
    have tail : readWord w xs=0 := by rw [hz,matched.2,mul_zero]
    have tailColors (a : Digit) (ha : a∈xs) := colors a (by simp [ha])
    have ih := no_middle w xs ordered tailColors tail
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · omega
    rcases List.mem_cons.mp ha with rfl|ha
    · omega
    · exact ih a ha

private noncomputable def subset (f : ℕ → Bool) (xs : List Digit) :=
  value (xs.filter fun a => f a.1)

private def weights (f g : ℕ → Bool) (i : ℕ) : ℤ :=
  if f i then 1 else if g i then 4 else 2

private theorem weighed (f g : ℕ → Bool) (xs : List Digit)
    (apart : ∀ a∈xs,f a.1=true → g a.1=false) :
    readWord (weights f g) xs=subset f xs+2*(value xs-subset f xs-subset g xs)+4*subset g xs := by
  induction xs with
  | nil => simp [readWord,subset,value]
  | cons a xs ih =>
    have old := ih fun b hb => apart b (List.mem_cons_of_mem _ hb)
    have dis := apart a List.mem_cons_self
    change weights f g a.1*term a+readWord (weights f g) xs=_
    rw [old]
    cases F : f a.1 <;> cases G : g a.1 <;>
      simp [dis,F,G,weights,subset,List.filter_cons,value] at * <;> ring

private theorem covers (f g : ℕ → Bool) (xs : List Digit)
    (apart : ∀ a∈xs,f a.1=true → g a.1=false)
    (all : ∀ a∈xs,weights f g a.1≠2) : value xs=subset f xs+subset g xs := by
  induction xs with
  | nil => simp [subset,value]
  | cons x xs ih =>
    have old := ih (fun a ha => apart a (List.mem_cons_of_mem _ ha))
      (fun a ha => all a (List.mem_cons_of_mem _ ha))
    have dis := apart x List.mem_cons_self
    have keep := all x List.mem_cons_self
    cases F : f x.1 <;> cases G : g x.1 <;>
      simp [F,G,weights,subset,List.filter_cons,value] at * <;> omega

/-- In the only possible cancellation relation every source digit is in
one of the two selected sets, so there is no nonzero residual word. -/
theorem empty_residual {n : ℕ} (f g : ℕ → Bool)
    (apart : ∀ a∈target n,f a.1=true → g a.1=false)
    (eq : SignedMaskEncoding.selected f n +
      2*((n:ℤ)-SignedMaskEncoding.selected f n-SignedMaskEncoding.selected g n) +
      4*SignedMaskEncoding.selected g n=0) :
    (n:ℤ)=SignedMaskEncoding.selected f n+SignedMaskEncoding.selected g n := by
  have zero := weighed f g (target n) apart
  rw [(target_spec n).1] at zero
  have h : readWord (weights f g) (target n)=0 := zero.trans eq
  have colors (a : Digit) (_ha : a∈target n) :
      weights f g a.1=1 ∨ weights f g a.1=2 ∨ weights f g a.1=4 := by
    cases F : f a.1 <;> cases G : g a.1 <;> simp [weights,F,G]
  exact (target_spec n).1.symm.trans (covers f g _ apart
    (no_middle (weights f g) _ (target_spec n).2.2.1 colors h))

end PrimeFactors.SignedBandWordCancellation
