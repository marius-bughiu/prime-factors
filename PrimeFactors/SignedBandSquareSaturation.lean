import PrimeFactors.SignedMaskEncoding

/-! A positive nonadjacent signed binary word has total absolute digit
mass strictly below twice its value. This bounds all three pieces of
a partition and classifies roots divisible by the entire product. -/
namespace PrimeFactors.SignedBandSquareSaturation

open SignedBinaryWeight

/-- Total magnitude of the signed powers in a word. -/
noncomputable def mass (xs : List Digit) : ℤ := (xs.map (fun x => |term x|)).sum

private theorem abs_term (x : Digit) : |term x| = (2:ℤ)^x.1 := by
  cases h : x.2 <;> simp [term,sign,h]

private theorem abs_value (xs : List Digit) : |value xs| ≤ mass xs := by
  induction xs with
  | nil => simp [value,mass]
  | cons x xs ih =>
    simpa [value,mass] using (abs_add_le (term x) (value xs)).trans (add_le_add_left ih _)

/-- The absolute mass of all lower digits is less than one third of
the first allowed power above them. This bound uses a two-position gap. -/
theorem lower_mass (xs : List Digit) (top : ℕ)
    (ordered : xs.Pairwise (fun i j => i.1+2≤j.1))
    (below : ∀ i∈xs, i.1+2≤top) : 3*mass xs < (2:ℤ)^top := by
  induction xs using List.reverseRecOn generalizing top with
  | nil => simp [mass]
  | append_singleton xs x ih =>
    obtain ⟨prior,_,gap⟩ := List.pairwise_append.mp ordered
    have low := ih x.1 prior (fun i hi => gap i hi x (by simp))
    have cap := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (below x (by simp))
    rw [pow_add] at cap
    simp only [mass,List.map_append,List.map_cons,List.map_nil,List.sum_append,
      List.sum_cons,List.sum_nil,add_zero,abs_term] at low ⊢
    linarith

/-- A nonempty signed word with separated digits has less than twice
its net magnitude in absolute digit mass. Both leading signs are allowed. -/
theorem word_budget (xs : List Digit) (ne : xs≠[])
    (ordered : xs.Pairwise (fun i j => i.1+2≤j.1)) : mass xs < 2*|value xs| := by
  rcases xs.eq_nil_or_concat' with nil|⟨ys,x,rfl⟩
  · contradiction
  obtain ⟨prior,_,gap⟩ := List.pairwise_append.mp ordered
  have lower := lower_mass ys x.1 prior (fun i hi => gap i hi x (by simp))
  have deficit : |term x| ≤ |value ys + term x| + mass ys := calc
    _ = |(value ys + term x) + -value ys| := by ring_nf
    _ ≤ |value ys + term x| + |-value ys| := abs_add_le ..
    _ ≤ |value ys + term x| + mass ys := by simpa only [abs_neg] using add_le_add_left (abs_value ys) _
  rw [←abs_term x] at lower
  change _ < 2*|value (ys++[x])|
  rw [show mass (ys++[x]) = mass ys + |term x| by simp [mass],
      show value (ys++[x])=value ys+term x by simp [value]]
  linarith

private noncomputable def group (f : ℕ → Bool) (xs : List Digit) : ℤ :=
  value (xs.filter fun x => f x.1)

private theorem group_cons (f : ℕ → Bool) (x : Digit) (xs : List Digit) :
    group f (x::xs) = (if f x.1 then term x else 0)+group f xs := by
  cases h : f x.1 <;> simp [group,List.filter_cons,h,value]

private theorem partition_budget (xs : List Digit) (f g : ℕ → Bool)
    (apart : ∀ x∈xs, f x.1=true → g x.1=false) :
    |group f xs| + |group g xs| + |value xs - group f xs - group g xs| ≤ mass xs := by
  induction xs with
  | nil => simp [group,value,mass]
  | cons x xs ih =>
    have prev := ih (fun y hy => apart y (List.mem_cons_of_mem _ hy))
    rw [group_cons,group_cons,show mass (x::xs)=|term x|+mass xs by rfl,
      show value (x::xs)=term x+value xs by rfl]
    cases a : f x.1 <;> cases b : g x.1
    · simp only [Bool.false_eq_true,↓reduceIte,zero_add]
      rw [show term x+value xs-group f xs-group g xs =
        term x+(value xs-group f xs-group g xs) by ring]
      linarith [abs_add_le (term x) (value xs-group f xs-group g xs)]
    · simp only [Bool.false_eq_true,↓reduceIte,zero_add]
      rw [show term x+value xs-group f xs-(term x+group g xs) =
        value xs-group f xs-group g xs by ring]
      linarith [abs_add_le (term x) (group g xs)]
    · simp only [Bool.false_eq_true,↓reduceIte,zero_add]
      rw [show term x+value xs-(term x+group f xs)-group g xs =
        value xs-group f xs-group g xs by ring]
      linarith [abs_add_le (term x) (group f xs)]
    · have h := apart x List.mem_cons_self a
      simp [b] at h

/-- Two disjoint digit masks and their remaining word have total
magnitude below twice the positive input. -/
theorem mask_budget {N : ℕ} (pos : 0<N) (f g : ℕ → Bool)
    (apart : ∀ x∈target N, f x.1=true → g x.1=false) :
    let S := SignedMaskEncoding.selected f N
    let T := SignedMaskEncoding.selected g N
    |S|+|T|+|(N:ℤ)-S-T| < 2*(N:ℤ) := by
  have hv := (target_spec N).1
  have nonempty : target N ≠ [] := by
    intro nil
    rw [nil] at hv
    simp [value] at hv
    omega
  have small := (partition_budget (target N) f g apart).trans_lt
    (word_budget _ nonempty (target_spec N).2.2.1)
  simpa only [hv,abs_of_nonneg (show 0≤(N:ℤ) by exact_mod_cast Nat.zero_le N)] using small

/-- Each component lies in the open interval (-N/2,3N/2). -/
theorem group_bounds {N S T R : ℤ} (sum : S+T+R=N) (budget : |S|+|T|+|R|<2*N) :
    (-N<2*S ∧ 2*S<3*N) ∧ (-N<2*T ∧ 2*T<3*N) ∧ (-N<2*R ∧ 2*R<3*N) := by
  have := le_abs_self S
  have := le_abs_self T
  have := le_abs_self R
  have := neg_le_abs S
  have := neg_le_abs T
  have := neg_le_abs R
  omega

/-- A root divisible by N must be twice N or minus N. -/
theorem root_multiple {N S T X Y k : ℤ} (pos : 0<N) (sn : S≠0) (tn : T≠0)
    (budget : |S|+|T|+|N-S-T|<2*N) (sum : X+Y=N+S-T) (prod : X*Y=N*S)
    (sat : X=N*k) : k=2 ∨ k= -1 := by
  have sEq : S=k*Y := mul_left_cancel₀ pos.ne' (by rw [←prod,sat]; ring)
  have tEq : T=(1-k)*(N-Y) := by
    rw [sat] at sum
    linear_combination sum + sEq
  obtain ⟨⟨ls,hs⟩,⟨lt,ht⟩,_⟩ := group_bounds (show S+T+(N-S-T)=N by ring) budget
  by_cases big : 3≤k
  · have half : 2*Y<N := by
      apply lt_of_not_ge
      intro h
      nlinarith [mul_nonneg (show 0≤k-3 by omega) (show 0≤Y by linarith only [pos,h])]
    have bad : T≤ -N := by
      nlinarith [mul_nonneg (show 0≤k-3 by omega) (show 0≤N-Y by omega)]
    omega
  by_cases small : k≤ -2
  · have half : 2*Y<N := by
      apply lt_of_not_ge
      intro h
      nlinarith [mul_nonneg (show 0≤ -2-k by omega) (show 0≤Y by linarith only [pos,h])]
    have bad : 3*N≤2*T := by
      nlinarith [mul_nonneg (show 0≤ -2-k by omega) (show 0≤N-Y by omega)]
    omega
  have z : k≠0 := by intro h; simp [h] at sEq; contradiction
  have o : k≠1 := by intro h; simp [h] at tEq; contradiction
  omega

/-- The two possible saturation multipliers give two exact, signed linear
relations between the observed groups and the rest of the public word. -/
theorem classify {N S T X Y : ℤ} (pos : 0<N) (sn : S≠0) (tn : T≠0)
    (budget : |S|+|T|+|N-S-T|<2*N) (sum : X+Y=N+S-T) (prod : X*Y=N*S)
    (sat : N∣X) : S+2*(N-S-T)+4*T=0 ∨ T+2*(N-S-T)+4*S=0 := by
  obtain ⟨k,eqn⟩ := sat
  have sEq : S=k*Y := mul_left_cancel₀ pos.ne' (by rw [←prod,eqn]; ring)
  rcases root_multiple pos sn tn budget sum prod eqn with rfl|rfl
  · left; nlinarith
  · right; nlinarith

end PrimeFactors.SignedBandSquareSaturation
