import PrimeFactors.QuotientStripFixedRationalLimit
import PrimeFactors.QuotientStripTraceWitnesses

/-!
# Occurrence of the genuine 3:2 sum from either real trace root

A positive value of the weighted trace can come from the true smaller
factor or from its second quadratic root. The two witness ratios multiply
to (3/2)^2. This bounds the extra prime pairs whose genuine sum occurs
even though their true ratio lies outside the fixed interval.
-/

namespace PrimeFactors.QuotientStripFixedRationalMirror
open Finset MixedPrefixSample QuotientStripFixedRationalPrimeBand
open QuotientStripTraceWidth QuotientStripAdaptiveTrace QuotientStripTraceWitnesses
open scoped Classical
set_option exponentiation.threshold 4096
attribute [local irreducible] primes eligible hits

private theorem nonzero_live {K lo hi : ℝ} {a b : ℕ} {z : ℤ} (nz : z≠0)
    (m : z∈enclosure K lo hi a b) : z∈liveLabels K lo hi a b := by
  apply mem_liveLabels.mpr
  refine ⟨?_,m⟩
  by_contra empty
  have none : values K lo hi a b=∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    rintro t ⟨x,⟨l,h⟩,_⟩
    exact empty (by exact_mod_cast l.trans h)
  apply nz
  obtain ⟨low,high⟩ := mem_Icc.mp m
  exact le_antisymm (by simpa only [upperTrace,none,Real.sSup_empty,Int.floor_zero] using high)
    (by simpa only [lowerTrace,none,Real.sInf_empty,Int.ceil_zero] using low)

/-- A live genuine sum has either the true ratio or its reflected ratio in
the fixed band. This statement includes positive nonprime inputs. -/
theorem either_ratio {p q : ℕ} (pp : 0<p) (qp : 0<q)
    (m : ((3*p+2*q:ℕ):ℤ)∈labels (p*q) 15) :
    let I := Set.Icc (3/2-radius 15) (3/2+radius 15)
    (q:ℝ)/p∈I ∨ (3/2:ℝ)^2/((q:ℝ)/p)∈I := by
  let K := Real.sqrt ((p*q:ℕ):ℝ)
  have kp : 0<K := Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos pp qp)
  have proot : K^2=(p:ℝ)*q := by
    dsimp only [K]
    rw [Real.sq_sqrt (Nat.cast_nonneg _),Nat.cast_mul]
  have ppos : 0<(p:ℝ) := by exact_mod_cast pp
  have qpos : 0<(q:ℝ) := by exact_mod_cast qp
  have live := nonzero_live (by positivity : ((3*p+2*q:ℕ):ℤ)≠0) m
  obtain ⟨x,_,xp,tr,ratio⟩ := realizes_live kp (by norm_num [radius]) (by norm_num [radius]) live
  have same : trace K 3 2 x=trace K 3 2 p := by
    rw [tr]
    unfold trace
    rw [proot]
    push_cast
    field_simp
    ring
  obtain h|h := two_values kp (by decide : 0<3+2) xp ppos same
  · left
    convert ratio using 1
    rw [h,proot]
    field_simp
    ring
  · right
    convert ratio using 1
    rw [h,proot]
    norm_num
    field_simp
    ring

/-- The union of an additive band about c and its reciprocal image has
the same lower endpoint. Its upper endpoint is c²/(c-r). -/
theorem envelope {c r t : ℝ} (rn : 0≤r) (one : 1≤c-r) (tp : 0<t)
    (inc : t∈Set.Icc (c-r) (c+r) ∨ c^2/t∈Set.Icc (c-r) (c+r)) :
    t∈Set.Icc (c-r) (c^2/(c-r)) := by
  have lp : 0<c-r := by linarith
  rcases inc with actual|mirror
  · exact ⟨actual.1,actual.2.trans ((le_div_iff₀ lp).mpr (by nlinarith only [sq_nonneg r]))⟩
  · have low := (le_div_iff₀ tp).mp mirror.1
    have high := (div_le_iff₀ tp).mp mirror.2
    have up : 0<c+r := by linarith
    refine ⟨?_,(le_div_iff₀ lp).mpr (by linarith only [low])⟩
    by_contra! small
    have bound := mul_lt_mul_of_pos_left small up
    nlinarith only [bound,high,sq_nonneg r]

theorem overshoot {c r : ℝ} (one : 1≤c-r) :
    c^2/(c-r)≤c+r+r^2 := by
  apply (div_le_iff₀ (by linarith : 0<c-r)).mpr
  nlinarith only [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr one)]

/-- The exact upper endpoint for the fixed wider band; the second root only
adds a strip of ratio width at most the squared radius. -/
theorem necessary {p q : ℕ} (pp : 0<p) (qp : 0<q)
    (m : ((3*p+2*q:ℕ):ℤ)∈labels (p*q) 15) :
    (q:ℝ)/p∈Set.Icc (3/2-radius 15) ((3/2:ℝ)^2/(3/2-radius 15)) :=
  envelope (by norm_num [radius]) (by norm_num [radius]) (by positivity) (either_ratio pp qp m)

/-- The genuine weighted sum occurs in the enclosure, regardless of which
ratio witnessed it. The sum in this definition uses the unknown prime pair. -/
noncomputable def occurrences := eligible.filter fun t =>
  ((3*t.1+2*t.2:ℕ):ℤ)∈labels (t.1*t.2) 15

/-- Ratio hits are among the genuine-sum occurrences. -/
theorem includes_hits : hits 15⊆occurrences := by
  rintro ⟨p,q⟩ hm
  exact mem_filter.mpr ⟨(mem_hits.mp hm).1,true_label (by decide) hm⟩

private theorem count_band (S : Finset (ℕ×ℕ)) (c r : ℝ) (H : ℕ)
    (data : ∀ p q : ℕ, (p,q)∈S → p∈primes ∧ q∈primes ∧ (q:ℝ)/p∈Set.Icc (c-r) (c+r))
    (price : ∀ t : ℝ, t≤2^1024 → 2*r*t+1≤H) : S.card≤primes.card*H := by
  classical
  let Q p := primes.filter fun q : ℕ => (q:ℝ)/(p:ℕ)∈Set.Icc (c-r) (c+r)
  have each (p : ℕ) (pm : p∈primes) : (Q p).card≤H := by
    rw [primes,mem_filter,mem_Ico] at pm
    have cap : (p:ℝ)≤(2:ℝ)^1024 := by exact_mod_cast pm.1.2.le.trans (by decide +kernel : 2*X≤2^1024)
    exact QuotientStripFixedRationalLimit.partner_bound pm.2.pos (price _ cap) _
      (fun q qm => (mem_filter.mp qm).2)
  have cover : S⊆primes.biUnion fun p => (Q p).image fun q => (p,q) := by
    rintro ⟨p,q⟩ h
    obtain ⟨pm,qm,ratio⟩ := data p q h
    exact mem_biUnion.mpr ⟨p,pm,mem_image_of_mem _ (mem_filter.mpr ⟨qm,ratio⟩ : q∈Q p)⟩
  exact (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ (fun p pm => card_image_le.trans (each p pm)))

private theorem info {p q : ℕ} (hm : (p,q)∈occurrences) :
    p∈primes ∧ q∈primes ∧ (p,q)∈eligible ∧
    3/2-radius 15≤(q:ℝ)/p ∧ (q:ℝ)/p≤3/2+radius 15+(radius 15)^2 := by
  obtain ⟨el,lab⟩ := mem_filter.mp hm
  have e := el
  rw [eligible,sample,mem_filter] at e
  obtain ⟨pm,qm,_⟩ := MixedPrefixSample.mem_ordered.mp e.1
  have pos (n : ℕ) (h : n∈primes) : 0<n := by rw [primes,mem_filter] at h; exact h.2.pos
  have loc := necessary (pos p pm) (pos q qm) lab
  exact ⟨pm,qm,el,loc.1,loc.2.trans (overshoot (by norm_num [radius]))⟩

private theorem normalize {S : Finset (ℕ×ℕ)} {e H : ℕ}
    (count : S.card≤primes.card*H) (budget : 41056*(2^e*H)≤X) :
    2^e*S.card<eligible.card := by
  have lt := (Nat.mul_le_mul_right primes.card budget).trans_lt SquareRootPhasePopulation.marginal
  apply Nat.lt_of_mul_lt_mul_left (a:=41056)
  exact (show 41056*(2^e*S.card)≤41056*(2^e*H)*primes.card by
    calc _ = (41056*2^e)*S.card := by ac_rfl
         _ ≤ _ := Nat.mul_le_mul_left _ count
         _ = _ := by ac_rfl).trans_lt lt

/-- The upper rarity bound for genuine-label occurrence also covers the
reflected root. Other possible labels and gcd recoveries are outside this
event. -/
theorem rare : 2^483*occurrences.card<eligible.card := by
  apply normalize (H:=2^524) _ (by decide +kernel)
  apply count_band _ (3/2) (radius 15+(radius 15)^2)
  · intro p q hm
    obtain ⟨pm,qm,_,l,h⟩ := info hm
    exact ⟨pm,qm,by nlinarith only [l,sq_nonneg (radius 15)],by linarith only [h]⟩
  · intro t bound
    unfold radius
    push_cast
    linarith only [bound]

private theorem extra_ratio {p q : ℕ} (hm : (p,q)∈occurrences \ hits 15) :
    p∈primes ∧ q∈primes ∧ (q:ℝ)/p∈Set.Icc
      ((3/2+radius 15+(radius 15)^2/2)-(radius 15)^2/2)
      ((3/2+radius 15+(radius 15)^2/2)+(radius 15)^2/2) := by
  obtain ⟨inc,miss⟩ := mem_sdiff.mp hm
  obtain ⟨pm,qm,el,l,h⟩ := info inc
  have outside : 3/2+radius 15<(q:ℝ)/p := by
    by_contra! bound
    exact miss (mem_hits.mpr ⟨el,l,bound⟩)
  exact ⟨pm,qm,by linarith only [outside],by linarith only [h]⟩

private theorem extra_budget (t : ℝ) (bound : t≤2^1024) :
    2*((radius 15)^2/2)*t+1≤3686401 := by
  unfold radius
  linarith only [bound]

/-- At one smaller prime, at most 3,686,401 additional integers can be
partners whose genuine sum appears beyond the direct ratio band. -/
theorem extras_per_prime {p : ℕ} (pm : p∈primes) (S : Finset ℕ)
    (extra : ∀ q∈S, (p,q)∈occurrences \ hits 15) : S.card≤3686401 := by
  rw [primes,mem_filter,mem_Ico] at pm
  have cap : (p:ℝ)≤(2:ℝ)^1024 := by exact_mod_cast pm.1.2.le.trans (by decide +kernel : 2*X≤2^1024)
  exact QuotientStripFixedRationalLimit.partner_bound pm.2.pos (extra_budget _ cap) S
    (fun q qm => (extra_ratio (extra q qm)).2.2)

/-- Extra genuine labels beyond direct ratio membership occur for fewer
than one in 2^985 eligible pairs. -/
theorem extras_rare : 2^985*(occurrences \ hits 15).card<eligible.card := by
  apply normalize (H:=3686401) _ (by decide +kernel)
  exact count_band _ _ _ 3686401 (fun _ _ => extra_ratio) extra_budget

end PrimeFactors.QuotientStripFixedRationalMirror
