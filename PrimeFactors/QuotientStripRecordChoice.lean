import PrimeFactors.RationalRecordConvergent

/-!
# Public rational records for choosing trace weights

The two inputs to the reflected trace-width envelope are the absolute error
and the maximum of the denominator and the scaled numerator. One ordinary
convergent, or an initial integer, is at least as good in both quantities.
-/

namespace PrimeFactors.QuotientStripRecordChoice

private theorem unique_nearest {x : ℝ} {u v : ℕ}
    (hu : |(u:ℝ)-x| < 1/2) (hv : |(v:ℝ)-x| < 1/2) : u=v := by
  obtain ⟨ul,uh⟩ := abs_lt.mp hu
  obtain ⟨vl,vh⟩ := abs_lt.mp hv
  have a : u < v+1 := by exact_mod_cast (show (u:ℝ) < v+1 by linarith)
  have b : v < u+1 := by exact_mod_cast (show (v:ℝ) < u+1 by linarith)
  omega

private theorem convergent_of_strict {p q c d : ℕ} (pp : 0<p) (pq : p≤q)
    (cp : 0<c) (dp : 0<d)
    (record : ∀ u v : ℕ, 0<u → 0<v → v≤d → (u,v)≠(c,d) →
      |(c:ℝ)-d*((q:ℝ)/p)| < |(u:ℝ)-v*((q:ℝ)/p)|) :
    ∃ i, (c:ℚ)/d=((q:ℝ)/p).convergent i := by
  let R := (q:ℝ)/p
  have cop : c.Coprime d := by
    by_contra no
    obtain ⟨g,gp,⟨u,eu⟩,⟨v,ev⟩⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
    have up : 0<u := by
      by_contra! zero
      have eq : u=0 := by omega
      rw [eq,mul_zero] at eu
      omega
    have vp : 0<v := by
      by_contra! zero
      have eq : v=0 := by omega
      rw [eq,mul_zero] at ev
      omega
    have vd : v<d := by rw [ev]; nlinarith only [Nat.mul_le_mul_right v gp.two_le,vp]
    have distinct : (u,v)≠(c,d) := fun h => vd.ne (congrArg Prod.snd h)
    have h := record u v up vp vd.le distinct
    change |(c:ℝ)-d*R| < |(u:ℝ)-v*R| at h
    have eq : (c:ℝ)-d*R = g*((u:ℝ)-v*R) := by rw [eu,ev]; push_cast; ring
    rw [eq,abs_mul,abs_of_nonneg (Nat.cast_nonneg g)] at h
    exact (not_lt_of_ge (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast gp.one_lt.le))) h
  apply RationalRecordConvergent.positive_record pp pq cp dp cop
  intro u v up vp vd ne
  have fact (a b : ℕ) : (p:ℝ)*a-q*b = p*((a:ℝ)-b*((q:ℝ)/p)) := by
    field_simp [show (p:ℝ)≠0 by positivity]
    ring
  have h : |(p:ℝ)*c-q*d| < |(p:ℝ)*u-q*v| := by
    rw [fact,fact,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg p)]
    exact mul_lt_mul_of_pos_left (record u v up vp vd ne) (by positivity)
  exact_mod_cast h

/-- For a target between one and two, over every denominator cap one can
restrict to ordinary convergents together with the two integer starting rows. -/
theorem choose {p q a b : ℕ} (pp : 0<p) (lower : p≤q) (upper : q≤2*p)
    (ap : 0<a) (bp : 0<b) :
    let R := (q:ℝ)/p
    ∃ c d : ℕ, 0<c ∧ 0<d ∧ d≤b ∧
      max (d:ℝ) (c/R) ≤ max (b:ℝ) (a/R) ∧ |(c:ℝ)-d*R| ≤ |(a:ℝ)-b*R| ∧
      ((d=1 ∧ (c=1 ∨ c=2)) ∨ ∃ i, (c:ℚ)/d=R.convergent i) := by
  let R := (q:ℝ)/p
  have pp' : (0:ℝ)<p := by exact_mod_cast pp
  have rl : 1≤R := (le_div_iff₀ pp').2 (by simpa using (show (p:ℝ)≤q by exact_mod_cast lower))
  have rh : R≤2 := (div_le_iff₀ pp').2 (by exact_mod_cast upper)
  have rp : 0<R := by linarith only [rl]
  change ∃ c d : ℕ, 0<c ∧ 0<d ∧ d≤b ∧ max (d:ℝ) (c/R) ≤ max (b:ℝ) (a/R) ∧
    |(c:ℝ)-d*R| ≤ |(a:ℝ)-b*R| ∧ ((d=1 ∧ (c=1 ∨ c=2)) ∨ ∃ i, (c:ℚ)/d=R.convergent i)
  by_cases one : b=1
  · subst b
    by_cases aa : a=1
    · subst a
      exact ⟨1,1,by decide,by decide,le_rfl,le_rfl,le_rfl,Or.inl ⟨rfl,Or.inl rfl⟩⟩
    have two : (2:ℝ)≤a := by exact_mod_cast (show 2≤a by omega)
    refine ⟨2,1,by decide,by decide,le_rfl,?_,?_,Or.inl ⟨rfl,Or.inr rfl⟩⟩
    · exact max_le_max le_rfl (div_le_div_of_nonneg_right (by simpa using two) rp.le)
    · simp only [Nat.cast_ofNat,Nat.cast_one,one_mul]
      rw [abs_of_nonneg (sub_nonneg.mpr rh),abs_of_nonneg (sub_nonneg.mpr (rh.trans two))]
      linarith
  let E := |(a:ℝ)-b*R|
  have bbig : (2:ℝ)≤b := by exact_mod_cast (show 2≤b by omega)
  have bR : (b:ℝ)≤b*R := le_mul_of_one_le_right (Nat.cast_nonneg _) rl
  by_cases fine : E < 1/2
  · classical
    let valid (v : ℕ) := 0<v ∧ ∃ u : ℕ, 0<u ∧ |(u:ℝ)-v*R| ≤ E
    have ub : valid b := ⟨bp,a,ap,le_rfl⟩
    have ex : ∃ v, valid v := ⟨b,ub⟩
    let d := Nat.find ex
    have db : d≤b := Nat.find_min' ex ub
    obtain ⟨dp,c,cp,good⟩ := Nat.find_spec ex
    change |(c:ℝ)-d*R|≤E at good
    have near := good.trans_lt fine
    have record (u v : ℕ) (up : 0<u) (vp : 0<v) (vd : v≤d) (ne : (u,v)≠(c,d)) :
        |(c:ℝ)-d*R| < |(u:ℝ)-v*R| := by
      by_contra bad
      have ok := le_of_not_gt bad
      rcases vd.lt_or_eq with earlier | rfl
      · exact Nat.find_min ex earlier ⟨vp,u,up,ok.trans good⟩
      · exact ne (Prod.ext (unique_nearest (ok.trans_lt near) near) rfl)
    refine ⟨c,d,cp,dp,db,?_,good,Or.inr (convergent_of_strict pp lower cp dp record)⟩
    rcases db.lt_or_eq with earlier | eq
    · have h : (d:ℝ)+1≤b := by exact_mod_cast (show d+1≤b by omega)
      have mul := mul_le_mul_of_nonneg_right h rp.le
      have ccap : (c:ℝ)≤b*R := by
        obtain ⟨_,ch⟩ := abs_lt.mp near
        linarith only [mul,rl,ch]
      exact (max_le (by exact_mod_cast db) ((div_le_iff₀ rp).2 ccap)).trans (le_max_left _ _)
    · have ca : c=a := unique_nearest (by simpa [eq] using near) fine
      rw [ca,eq]
  · have cgood (c : ℕ) (hc : 0<c) (bound : c≤2) (init : c=1 ∨ c=2)
        (err : |(c:ℝ)-R| ≤ 1/2) :
        ∃ c d : ℕ, 0<c ∧ 0<d ∧ d≤b ∧ max (d:ℝ) (c/R) ≤ max (b:ℝ) (a/R) ∧
        |(c:ℝ)-d*R| ≤ |(a:ℝ)-b*R| ∧ ((d=1 ∧ (c=1 ∨ c=2)) ∨ ∃ i, (c:ℚ)/d=R.convergent i) := by
      have cap := (show (c:ℝ)≤2 by exact_mod_cast bound).trans (bbig.trans bR)
      refine ⟨c,1,hc,by decide,by omega,?_,?_,Or.inl ⟨rfl,init⟩⟩
      · exact (max_le (by exact_mod_cast (show 1≤b by omega)) ((div_le_iff₀ rp).2 cap)).trans (le_max_left _ _)
      · simpa only [Nat.cast_one,one_mul] using err.trans (le_of_not_gt fine)
    by_cases mid : R≤3/2
    · apply cgood 1 (by decide) (by decide) (Or.inl rfl)
      rw [Nat.cast_one,abs_of_nonpos (sub_nonpos.mpr rl)]
      linarith
    · apply cgood 2 (by decide) (by decide) (Or.inr rfl)
      rw [Nat.cast_ofNat,abs_of_nonneg (sub_nonneg.mpr rh)]
      linarith

end PrimeFactors.QuotientStripRecordChoice
