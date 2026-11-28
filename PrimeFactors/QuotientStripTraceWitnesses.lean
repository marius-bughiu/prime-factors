import PrimeFactors.QuotientStripAdaptiveTrace

/-!
# Real witnesses for integer trace labels

On a nonempty rounded factor interval the weighted trace is continuous, so
every integer in its enclosure is attained. Each witness has a ratio in the
original ratio bin. When the weights are not both zero a single integer
label can arise at at most two positive factor coordinates.
-/

namespace PrimeFactors.QuotientStripTraceWitnesses
open QuotientStripTraceWidth QuotientStripAdaptiveTrace

/-- Discard the enclosure of an empty rounded factor interval, where the
conditional real extrema need not describe an image. -/
noncomputable def liveLabels (K lo hi : ℝ) (a b : ℕ) : Finset ℤ :=
  if firstX K hi≤lastX K lo then enclosure K lo hi a b else ∅

theorem mem_liveLabels {K lo hi : ℝ} {a b : ℕ} {z : ℤ} :
    z∈liveLabels K lo hi a b ↔ firstX K hi≤lastX K lo ∧ z∈enclosure K lo hi a b := by
  by_cases domain : firstX K hi≤lastX K lo <;> simp [liveLabels,domain]

private theorem domain_ratio {K lo hi x : ℝ} (kp : 0<K) (one : 1≤lo) (order : lo≤hi)
    (mem : x∈Set.Icc (firstX K hi:ℝ) (lastX K lo:ℝ)) :
    0<x ∧ K^2/x^2∈Set.Icc lo hi := by
  have lp : 0<lo := by linarith
  have hp := lp.trans_le order
  have lr := Real.sqrt_pos.mpr lp
  have hr := Real.sqrt_pos.mpr hp
  have small : K/Real.sqrt hi≤x := (Int.le_ceil _).trans mem.1
  have large : x≤K/Real.sqrt lo := mem.2.trans (Int.floor_le _)
  have xp := (div_pos kp hr).trans_le small
  have upper := (le_div_iff₀ lr).mp large
  have lower := (div_le_iff₀ hr).mp small
  refine ⟨xp,(le_div_iff₀ (sq_pos_of_pos xp)).mpr ?_,(div_le_iff₀ (sq_pos_of_pos xp)).mpr ?_⟩
  · have bound := pow_le_pow_left₀ (mul_nonneg xp.le lr.le) upper 2
    rw [mul_pow,Real.sq_sqrt lp.le] at bound
    linarith only [bound]
  · have bound := pow_le_pow_left₀ kp.le lower 2
    rw [mul_pow,Real.sq_sqrt hp.le] at bound
    linarith only [bound]

/-- Every enclosed integer is the trace of a real point on the product curve
over the given ratio bin when the rounded factor domain is nonempty. -/
theorem realizes {K lo hi : ℝ} {a b : ℕ} {z : ℤ} (kp : 0<K) (one : 1≤lo)
    (order : lo≤hi) (domain : firstX K hi≤lastX K lo) (mem : z∈enclosure K lo hi a b) :
    ∃ x : ℝ, x∈Set.Icc (firstX K hi:ℝ) (lastX K lo:ℝ) ∧ 0<x ∧
      trace K a b x=z ∧ K^2/x^2∈Set.Icc lo hi := by
  let I := Set.Icc (firstX K hi:ℝ) (lastX K lo:ℝ)
  let V := values K lo hi a b
  have pos {x : ℝ} (hx : x∈I) : x≠0 := (domain_ratio kp one order hx).1.ne'
  have cont : ContinuousOn (trace K a b) I := by
    unfold trace
    exact (continuousOn_const.mul continuousOn_id).add
      (continuousOn_const.div continuousOn_id (fun x hx => pos hx))
  have connect : IsConnected V := (isConnected_Icc (by exact_mod_cast domain :
    (firstX K hi:ℝ)≤(lastX K lo:ℝ))).image _ cont
  have compact : IsCompact V := isCompact_Icc.image_of_continuousOn cont
  have equal := eq_Icc_of_connected_compact connect compact
  obtain ⟨zl,zh⟩ := Finset.mem_Icc.mp mem
  have inV : (z:ℝ)∈V := by
    rw [equal]
    exact ⟨(Int.le_ceil _).trans (by exact_mod_cast zl : (lowerTrace K lo hi a b:ℝ)≤z),
      (by exact_mod_cast zh : (z:ℝ)≤(upperTrace K lo hi a b:ℝ)).trans (Int.floor_le _)⟩
  obtain ⟨x,xm,traceEq⟩ := inV
  obtain ⟨xp,ratio⟩ := domain_ratio kp one order xm
  exact ⟨x,xm,xp,traceEq,ratio⟩

theorem realizes_live {K lo hi : ℝ} {a b : ℕ} {z : ℤ} (kp : 0<K) (one : 1≤lo)
    (order : lo≤hi) (mem : z∈liveLabels K lo hi a b) :
    ∃ x : ℝ, x∈Set.Icc (firstX K hi:ℝ) (lastX K lo:ℝ) ∧ 0<x ∧
      trace K a b x=z ∧ K^2/x^2∈Set.Icc lo hi := by
  obtain ⟨domain,zm⟩ := mem_liveLabels.mp mem
  exact realizes kp one order domain zm

/-- Positive solutions of one trace equation coincide or form the two roots
of the trace quadratic. A purely reciprocal trace is injective. -/
theorem two_values {K x x₀ : ℝ} {a b : ℕ} (kp : 0<K) (weights : 0<a+b) (xp : 0<x)
    (x₀p : 0<x₀) (same : trace K a b x=trace K a b x₀) :
    x=x₀ ∨ x=(b:ℝ)*K^2/(a*x₀) := by
  unfold trace at same
  field_simp [xp.ne',x₀p.ne'] at same
  have split : (x-x₀)*((a:ℝ)*x*x₀-b*K^2)=0 := by linear_combination same
  rcases mul_eq_zero.mp split with eq|both
  · exact Or.inl (sub_eq_zero.mp eq)
  · by_cases zero : a=0
    · have bp : 0<(b:ℝ) := by exact_mod_cast (show 0<b by omega)
      simp only [zero,Nat.cast_zero,zero_mul,zero_sub,neg_eq_zero] at both
      exact False.elim ((mul_pos bp (sq_pos_of_pos kp)).ne' both)
    · have ap : 0<(a:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero zero
      right
      apply (eq_div_iff (mul_pos ap x₀p).ne').mpr
      linarith only [both]

private theorem card_pair {α : Type*} [DecidableEq α] (S : Finset α) (a b : α)
    (inside : ∀ t∈S, t=a ∨ t=b) : S.card≤2 := by
  have sub : S⊆{a,b} := by
    intro t tm
    simpa only [Finset.mem_insert,Finset.mem_singleton] using inside t tm
  exact (Finset.card_le_card sub).trans (by simpa using Finset.card_insert_le a ({b}:Finset α))

/-- Finite sets of positive witnesses at a fixed integer label have size at most two. -/
theorem at_most_two {K : ℝ} {a b : ℕ} (kp : 0<K) (weights : 0<a+b) (z : ℤ)
    (S : Finset ℝ) (hits : ∀ x∈S, 0<x ∧ trace K a b x=z) : S.card≤2 := by
  classical
  rcases S.eq_empty_or_nonempty with empty|⟨x₀,mem⟩
  · simp [empty]
  · apply card_pair S x₀ ((b:ℝ)*K^2/(a*x₀))
    intro x xm
    exact two_values kp weights (hits x xm).1 (hits x₀ mem).1 ((hits x xm).2.trans (hits x₀ mem).2.symm)

/-- The same bound holds for the distinct ratios of all witnesses to one label. -/
theorem at_most_two_ratios {K : ℝ} {a b : ℕ} (kp : 0<K) (weights : 0<a+b) (z : ℤ)
    (S : Finset ℝ) (hits : ∀ ρ∈S, ∃ x : ℝ, 0<x ∧ trace K a b x=z ∧ K^2/x^2=ρ) :
    S.card≤2 := by
  classical
  rcases S.eq_empty_or_nonempty with empty|⟨ρ₀,mem⟩
  · simp [empty]
  · obtain ⟨x₀,x₀p,eq₀,r₀⟩ := hits ρ₀ mem
    apply card_pair S ρ₀ (K^2/((b:ℝ)*K^2/(a*x₀))^2)
    intro ρ rm
    obtain ⟨x,xp,eq,r⟩ := hits ρ rm
    rcases two_values kp weights xp x₀p (eq.trans eq₀.symm) with l|h
    · exact Or.inl (by rwa [←r,l])
    · exact Or.inr (by rw [←r,h])

end PrimeFactors.QuotientStripTraceWitnesses
