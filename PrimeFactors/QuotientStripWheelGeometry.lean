import PrimeFactors.QuotientStripWideSlopeSeparation

/-!
# Congruence classes in a stationary strip band

A direction with denominator v has enough vertical range to place K labels
in any prescribed class modulo M when 32v(1+MK) ≤ r. Consecutive rounded
blocks cover the whole height interval. Their width is less than two, so the
K labels occupy different blocks whenever M ≥ 2.
-/

namespace PrimeFactors.QuotientStripWheelGeometry

open QuotientStripWideSlopeGeometry QuotientStripWideSlopeGeometry.Band
set_option maxHeartbeats 700000
set_option exponentiation.threshold 4096

/-- The first aligned endpoint retains height inversely proportional to the
slope denominator; the constant uses the rounded sixth-root inequalities. -/
theorem proportional_height {s r u v t L a : ℝ} (G : Band s r u v t L)
    (low : t-L ≤ a) (high : a ≤ t-L+2*r) :
    2*u*t + r/(32*v) ≤ F s u v a := by
  obtain ⟨rp,vp,_,up,sp⟩ := G.basic
  have dist : 9*L/10 ≤ t-a := by linarith only [G.span_bounds.2,high,G.lp.le]
  have small : a≤t := by linarith only [dist,G.lp.le]
  have ap := (G.slope_at low small).1
  have as' : a≤s := by linarith only [small,G.center.2,sp.le]
  have distSq := pow_le_pow_left₀ (by linarith only [G.lp.le] : 0≤9*L/10) dist 2
  have energy : v*L^2 ≤ u*(t-a)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left distSq up.le,
      mul_le_mul_of_nonneg_right G.ratioLow (sq_nonneg L),mul_nonneg vp.le (sq_nonneg L)]
  have paired : L*a ≤ 4*r*(u*(t-a)^2) := calc
    _ ≤ L*s := mul_le_mul_of_nonneg_left as' G.lp.le
    _ = 4*r*(v*L^2) := by rw [← G.span]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left energy (by positivity)
  have lower : L/(4*r) ≤ u*(t-a)^2/a :=
    (div_le_div_iff₀ (by positivity) ap).mpr (by linarith only [paired])
  have r2 : r^2 ≤ 8*v*L := by
    apply le_of_mul_le_mul_left _ rp
    nlinarith only [G.rootLo,G.span]
  have scale : r/(32*v) ≤ L/(4*r) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith only [r2])
  linarith only [G.offset ap,lower,scale]

/-- For any modulus at least two, the public congruence can survive on K
different full strips for a direction. Only the height requirement changes
with K and the modulus. The chain and its selected direction stay fixed. -/
theorem retained {s r u v t L : ℝ} (G : Band s r u v t L)
    (A B : ℕ → ℝ) (k K : ℕ) (M c : ℤ) (width : 2≤M)
    (budget : 32*v*(1+(M:ℝ)*(K:ℝ)) ≤ r)
    (blocks : ∀ i≤k, t-L≤A i ∧ B i-A i=2*r-1 ∧ B i≤t)
    (next : ∀ i<k, A (i+1)=B i+1)
    (first : A 0 ≤ t-L+2*r) (last : t-4*r ≤ B k) :
    ∃ (z : Fin K → ℤ) (index : Fin K → ℕ), Function.Injective index ∧
      ∀ j, z j ≡ c [ZMOD M] ∧ 0 < (z j:ℝ)^2-4*u*v*s^2 ∧ index j ≤ k ∧
        F s u v (B (index j))-pad s v (A (index j)) (B (index j)) ≤ z j ∧
        (z j:ℝ) ≤ F s u v (A (index j)) ∧
        2*u*t < (z j:ℝ) ∧ (z j:ℝ) ≤ 2*u*t+1+(M:ℝ)*((j:ℕ)+1) := by
  classical
  have mp : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have vp := G.basic.2.1
  have firstVal := proportional_height G (blocks 0 (Nat.zero_le _)).1 first
  have rise : 1+(M:ℝ)*(K:ℝ) ≤ r/(32*v) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [budget])
  let base := 2*u*t+1
  let h : ℤ := ⌈(base-(c:ℝ))/(M:ℝ)⌉
  let z (j : Fin K) : ℤ := c+M*(h+(j:ℕ))
  have zl := (div_le_iff₀ mp).mp (Int.le_ceil ((base-(c:ℝ))/(M:ℝ)))
  have zh := (lt_div_iff₀ mp).mp (show (h:ℝ)-1 < (base-(c:ℝ))/(M:ℝ) by
    have := Int.ceil_lt_add_one ((base-(c:ℝ))/(M:ℝ)); dsimp only [h]; linarith)
  change base-(c:ℝ) ≤ (h:ℝ)*M at zl
  have point (j : Fin K) : base ≤ (z j:ℝ) ∧ (z j:ℝ) ≤ F s u v (A 0) := by
    have jp : (0:ℝ)≤(j:ℕ) := by positivity
    have jk : ((j:ℕ):ℝ)+1 ≤ K := by exact_mod_cast (show (j:ℕ)+1≤K from j.isLt)
    dsimp only [z]; push_cast
    dsimp only [base] at *
    constructor
    · nlinarith only [zl,mul_nonneg mp.le jp]
    · nlinarith only [zh,firstVal,rise,mul_le_mul_of_nonneg_left jk mp.le]
  have exists_block (j : Fin K) : ∃ i≤k,
      F s u v (B i)-pad s v (A i) (B i)≤z j ∧ (z j:ℝ)≤F s u v (A i) := by
    apply QuotientStripTailCover.chain_cover (fun i => F s u v (B i)-pad s v (A i) (B i))
      (fun i => F s u v (A i)) k (z j:ℝ) (point j).2
    · have ht := G.last_height last (blocks k le_rfl).2.2
      obtain ⟨lo,full,hi⟩ := blocks k le_rfl
      have ab : A k≤B k := by linarith only [full,G.rp]
      have ap := (G.slope_at lo (ab.trans hi)).1
      have bp := ap.trans_le ab
      have pd : 0≤pad s v (A k) (B k) := by unfold pad; positivity
      have start := (point j).1
      dsimp only [base] at start
      linarith only [ht,pd,start]
    · intro i ik
      change F s u v (B i)-pad s v (A i) (B i) ≤ F s u v (A (i+1))
      rw [next i ik]
      obtain ⟨lo,full,hi⟩ := blocks i ik.le
      exact G.adjacent lo full hi
  choose I fits member using exists_block
  have separated {a b : Fin K} (ab : a<b) : I a≠I b := by
    intro eqn
    have step : (a:ℕ)+1≤(b:ℕ) := ab
    have stepZ : (a:ℤ)+1≤(b:ℤ) := by exact_mod_cast step
    have separation : z a+2 ≤ z b := by
      dsimp only [z]
      nlinarith only [mul_le_mul_of_nonneg_left stepZ (by omega : 0≤M),width]
    have gap : (z a:ℝ)+2 ≤ (z b:ℝ) := by exact_mod_cast separation
    have lo := (member a).1
    have hi := (member b).2
    rw [← eqn] at hi
    obtain ⟨l,full,h⟩ := blocks (I a) (fits a)
    linarith only [(G.block_width l full h).2,gap,lo,hi]
  refine ⟨z,I,fun i j same => ?_,?_⟩
  · rcases lt_trichotomy i j with h|h|h
    · exact ((separated h) same).elim
    · exact h
    · exact ((separated h) same.symm).elim
  · intro j
    have start := (point j).1
    have positive : 0 ≤ 2*u*t := mul_nonneg (by linarith only [G.basic.2.2.2.1]) G.tp.le
    dsimp only [base] at start
    have sq := mul_self_lt_mul_self positive (by linarith only [start] : 2*u*t<(z j:ℝ))
    have ctr := congrArg (fun w : ℝ => 4*u*w) G.atCenter
    change 4*u*(u*t^2)=4*u*(v*s^2) at ctr
    have close : (z j:ℝ) ≤ 2*u*t+1+(M:ℝ)*((j:ℕ)+1) := by
      dsimp only [z,base] at *
      push_cast
      nlinarith only [zh]
    refine ⟨?_,by nlinarith only [sq,ctr],fits j,(member j).1,(member j).2,by linarith only [start],close⟩
    rw [Int.modEq_iff_dvd]
    exact ⟨-(h+(j:ℕ)),by dsimp only [z]; ring⟩

/-- The minimum stationary height is expressed directly in terms of the
known product and the selected weights. -/
theorem center_eq {s r u v t L : ℝ} (G : Band s r u v t L) :
    Real.sqrt (u*v*s^2)=u*t := by
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (mul_pos G.basic.2.2.2.1 G.tp)]
  have ctr := congrArg (fun x : ℝ => u*x) G.atCenter
  dsimp only at ctr
  nlinarith only [ctr]

end PrimeFactors.QuotientStripWheelGeometry
