import PrimeFactors.JacobiPrefixMeanSquare
import PrimeFactors.OddPrefixFejerTailMass

/-! # Exact signed-prefix rounding for a population of endpoints

A retained set containing DC has a one-sided Chebyshev certificate from the
exact tail energy. Near the antipodal frequency the reciprocal chord is
small. Each omitted unit still contributes at least a quarter of a unit
of endpoint-summed error. -/

namespace PrimeFactors.JacobiPrefixRoundingFrequency

open Finset JacobiPrefixFourierBudget JacobiPrefixMeanSquare SharpJacobiAbsoluteTail
open private PrimeFactors.SharpJacobiAbsoluteTail.chord_bound from PrimeFactors.SharpJacobiAbsoluteTail
open private PrimeFactors.OddPrefixFejerTailMass.step PrimeFactors.OddPrefixFejerTailMass.cap
  PrimeFactors.OddPrefixFejerTailMass.step_nonneg PrimeFactors.OddPrefixFejerTailMass.telescopes
  PrimeFactors.OddPrefixFejerTailMass.total from PrimeFactors.OddPrefixFejerTailMass
open private PrimeFactors.BoxSmoothedJacobiPrefix.chord PrimeFactors.BoxSmoothedJacobiPrefix.char_reflect
  from PrimeFactors.BoxSmoothedJacobiPrefix
open scoped Classical

variable {N : ℕ} [NeZero N]

noncomputable def uncertain (S P : ZMod N→ℂ) : Finset (ZMod N) :=
  univ.filter (fun t=>(1:ℝ)/2≤‖S t-P t‖)

theorem half_unit_count (S P : ZMod N→ℂ) :
    ((uncertain S P).card:ℝ)≤4*∑x,‖S x-P x‖^2 := by
  let B:=uncertain S P
  calc
    _ = ∑_x∈B,(1:ℝ) := by simp [B]
    _ ≤ ∑x∈B,4*‖S x-P x‖^2 := by
      apply sum_le_sum; intro x hx
      have low : (1:ℝ)/2≤‖S x-P x‖:=(mem_filter.mp hx).2
      have h:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) low 2
      linarith only [h]
    _ ≤ ∑x : ZMod N,4*‖S x-P x‖^2 :=sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
    _ = _ := by rw [mul_sum]

private theorem floor_weight (k : ZMod N) (nz : k≠0) : (1:ℝ)≤4*chordWeight k := by
  have cap:=norm_sub_le (1:ℂ) (ZMod.stdAddChar (-k))
  simp only [norm_one,ZMod.stdAddChar_apply,Circle.norm_coe] at cap
  change ‖1-ZMod.stdAddChar (-k)‖≤1+1 at cap
  have nonzero : 1-ZMod.stdAddChar (-k)≠0 := by
    intro z; apply nz; apply neg_eq_zero.mp; apply ZMod.injective_stdAddChar
    rw [AddChar.map_zero_eq_one]; exact (sub_eq_zero.mp z).symm
  have dp:=sq_pos_of_pos (norm_pos_iff.mpr nonzero)
  rw [chordWeight,←div_eq_mul_inv,le_div_iff₀ dp]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) cap 2]

/-- A certificate that only uses the global mean-square bound to give B
possible endpoints outside rounding tolerance needs room for at least one
endpoint per omitted unit frequency. Actual successes may exceed that
certificate, and no particular endpoint is identified. -/
theorem energy_floor {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [NeZero (p*q)]
    (ne : p≠q) (op : p≠2) (oq : q≠2) (A : Finset (ZMod (p*q))) (dc : 0∈A) :
    let S:=ordinary (p*q)
    ((Aᶜ.filter IsUnit).card:ℝ)≤4*∑x,‖S x-projection S A x‖^2 := by
  dsimp only
  rw [exact_tail ne op oq A dc,mul_sum]
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using sum_le_sum (s:=Aᶜ.filter IsUnit) (fun k hk=>
    floor_weight k (by intro zero; exact (mem_compl.mp (mem_filter.mp hk).1) (zero ▸ dc)))

noncomputable def keepOuter (N : ℕ) [NeZero N] : Finset (ZMod N) :=
  univ.filter (fun k=>8*radius k<3*N)

private theorem antipodal (k : ZMod N) (far : 3*N≤8*radius k) : 9*chordWeight k≤4 := by
  have low:=PrimeFactors.SharpJacobiAbsoluteTail.chord_bound k
  rw [norm_sub_rev] at low
  have dp : 0<(N:ℝ):=by exact_mod_cast NeZero.pos N
  have farR : 3*(N:ℝ)≤8*radius k:=by exact_mod_cast far
  have gap : (3:ℝ)/2≤‖1-ZMod.stdAddChar (-k)‖ := by
    apply (le_div_iff₀ dp).mpr (show (3:ℝ)/2*N≤4*radius k by linarith only [farR]) |>.trans low
  have pos : 0<‖1-ZMod.stdAddChar (-k)‖^2 :=sq_pos_of_pos (lt_of_lt_of_le (by norm_num : (0:ℝ)<3/2) gap)
  rw [chordWeight,←div_eq_mul_inv,div_le_iff₀ pos]
  nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/2) gap 2]

/-- Discard the middle quarter of frequency residues, i.e. those at cyclic
distance at least 3N/8 from zero. The count m only includes discarded units. -/
theorem central_quarter {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [NeZero (p*q)]
    (ne : p≠q) (op : p≠2) (oq : q≠2) :
    let S:=ordinary (p*q)
    let A:=keepOuter (p*q)
    9*(uncertain S (projection S A)).card≤16*(Aᶜ.filter IsUnit).card := by
  let S:=ordinary (p*q)
  let A:=keepOuter (p*q)
  have dc : 0∈A:=mem_filter.mpr ⟨mem_univ _,by simp [radius,Nat.mul_pos (by decide : 0<3) (NeZero.pos (p*q))]⟩
  have cap:=half_unit_count S (projection S A)
  rw [exact_tail ne op oq A dc] at cap
  have low (k : ZMod (p*q)) (hk : k∈Aᶜ.filter IsUnit) : 9*chordWeight k≤4 := by
    apply antipodal
    have out:=mem_compl.mp (mem_filter.mp hk).1
    exact le_of_not_gt (fun h=>out (mem_filter.mpr ⟨mem_univ _,h⟩))
  have total:=sum_le_sum low
  rw [←mul_sum,sum_const,nsmul_eq_mul] at total
  have result : 9*((uncertain S (projection S A)).card:ℝ)≤16*(Aᶜ.filter IsUnit).card := by
    linarith only [cap,total]
  exact_mod_cast result

private theorem inv_radius {J k : ℕ} (jp : 0<J) (late : J<k) :
    ((k:ℝ)^2)⁻¹≤PrimeFactors.OddPrefixFejerTailMass.step J k := by
  have pred : J≤k-1:=by omega
  have pos : (1:ℝ)<k:=by exact_mod_cast (show 1<k by omega)
  simp only [PrimeFactors.OddPrefixFejerTailMass.step, PrimeFactors.OddPrefixFejerTailMass.cap,
    Nat.max_eq_right pred,Nat.add_sub_cancel,Nat.max_eq_right late.le,
    Nat.cast_sub (show 1≤k by omega),Nat.cast_one]
  exact PrimeFactors.OddPrefixFejerTailMass.telescopes pos

private theorem radius_cost {J : ℕ} (jp : 0<J) (k : ZMod N) (late : J<radius k) :
    16*chordWeight k≤(N:ℝ)^2*(PrimeFactors.OddPrefixFejerTailMass.step J k.val+
      PrimeFactors.OddPrefixFejerTailMass.step J (-k).val) := by
  have np : 0<(N:ℝ):=by exact_mod_cast NeZero.pos N
  have rp : 0<(radius k:ℝ):=by exact_mod_cast jp.trans late
  have gap:=PrimeFactors.SharpJacobiAbsoluteTail.chord_bound k
  rw [norm_sub_rev] at gap
  have pos:=lt_of_lt_of_le (div_pos (mul_pos (by norm_num : (0:ℝ)<4) rp) np) gap
  have sqr:=pow_le_pow_left₀ (by positivity : 0≤4*(radius k:ℝ)) ((div_le_iff₀ np).mp gap) 2
  have val : 16*chordWeight k≤(N:ℝ)^2*(((radius k:ℝ)^2)⁻¹) := by
    simp only [chordWeight,←div_eq_mul_inv]
    apply (div_le_div_iff₀ (sq_pos_of_pos pos) (sq_pos_of_pos rp)).mpr
    nlinarith only [sqr]
  apply val.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have size:=inv_radius jp late
  rcases le_total k.val (-k).val with h | h
  · rw [radius,min_eq_left h] at size ⊢
    exact size.trans (le_add_of_nonneg_right (PrimeFactors.OddPrefixFejerTailMass.step_nonneg jp _))
  · rw [radius,min_eq_right h] at size ⊢
    exact size.trans (le_add_of_nonneg_left (PrimeFactors.OddPrefixFejerTailMass.step_nonneg jp _))

/-- If every frequency of cyclic radius at most J is retained, the residual
mean square is at most N/(8J). This also bounds the fraction of endpoints
outside any prescribed absolute tolerance through Chebyshev's inequality. -/
theorem low_frequency_tail {p q J : ℕ} [Fact p.Prime] [Fact q.Prime] [NeZero (p*q)]
    (ne : p≠q) (op : p≠2) (oq : q≠2) (jp : 0<J) (A : Finset (ZMod (p*q)))
    (keep : ∀k,radius k≤J → k∈A) :
    let S:=ordinary (p*q)
    8*(J:ℝ)*(∑x,‖S x-projection S A x‖^2)≤((p*q:ℕ):ℝ)^2 := by
  let T:=Aᶜ.filter IsUnit
  let step:=PrimeFactors.OddPrefixFejerTailMass.step J
  let weight (k : ZMod (p*q)):=((p*q:ℕ):ℝ)^2*(step k.val+step (-k).val)
  have dc : 0∈A:=keep _ (by simp [radius])
  dsimp only
  rw [exact_tail ne op oq A dc]
  have sums : 16*∑k∈T,chordWeight k≤∑k : ZMod (p*q),weight k := by
    rw [mul_sum]
    apply (sum_le_sum (s:=T) (fun k hk=>radius_cost jp k (lt_of_not_ge
      (fun h=>mem_compl.mp (mem_filter.mp hk).1 (keep k h))))).trans
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro k _ _
    exact mul_nonneg (sq_nonneg _) (add_nonneg
      (PrimeFactors.OddPrefixFejerTailMass.step_nonneg jp _) (PrimeFactors.OddPrefixFejerTailMass.step_nonneg jp _))
  have mirror:=Equiv.sum_comp (Equiv.neg (ZMod (p*q))) (fun k : ZMod (p*q)=>step k.val)
  change ∑k : ZMod (p*q),step (-k).val=∑k : ZMod (p*q),step k.val at mirror
  simp only [weight,←mul_sum,sum_add_distrib,mirror] at sums
  have bound:=PrimeFactors.OddPrefixFejerTailMass.total (d:=p*q) jp
  change ∑k : ZMod (p*q),step k.val≤(J:ℝ)⁻¹ at bound
  have jpr : 0<(J:ℝ):=by exact_mod_cast jp
  have clean : (∑k : ZMod (p*q),step k.val)*(J:ℝ)≤1:=by
    rw [←one_div] at bound; exact (le_div_iff₀ jpr).mp bound
  have a:=mul_le_mul_of_nonneg_right sums jpr.le
  have b:=mul_le_mul_of_nonneg_left clean (sq_nonneg (((p*q:ℕ):ℝ)))
  change 8*(J:ℝ)*(∑k∈T,chordWeight k)≤_
  nlinarith only [a,b]

private theorem short_chord (i : ℕ) :
    ‖1-ZMod.stdAddChar (-(i:ZMod N))‖≤2*Real.pi*(i:ℝ)/N := by
  let t:=Real.pi*i/N
  have eq:=ZMod.stdAddChar_coe (N:=N) (i:ℤ)
  rw [Int.cast_natCast] at eq
  have e : ZMod.stdAddChar (i:ZMod N)=Complex.exp ((2*(t:ℂ))*Complex.I) := by
    rw [eq]; push_cast [t]; congr 1; ring
  rw [norm_sub_rev, PrimeFactors.BoxSmoothedJacobiPrefix.char_reflect,e,
    PrimeFactors.BoxSmoothedJacobiPrefix.chord]
  have z : 0≤t:=by dsimp [t]; positivity
  have h:=Real.abs_sin_le_abs (x:=t)
  rw [abs_of_nonneg z] at h
  change _≤2*Real.pi*i/N
  linarith only [show 2*t≤2*Real.pi*i/N by dsimp [t]; ring_nf; exact le_rfl,h]

/-- Conversely, omitting a full block of J positive frequencies J+1…2J
below both primes leaves mean square at least N/(16π²J), even with the
best possible coefficients on the retained support. -/
theorem short_band_floor {p q J : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [NeZero (p*q)]
    (ne : p≠q) (op : p≠2) (oq : q≠2) (jp : 0<J) (bp : 2*J<p) (bq : 2*J<q)
    (A : Finset (ZMod (p*q))) (dc : 0∈A) (omitBand : ∀i∈Ioc J (2*J),(i:ZMod (p*q))∉A) :
    let S:=ordinary (p*q)
    ((p*q:ℕ):ℝ)^2≤16*Real.pi^2*J*(∑x,‖S x-projection S A x‖^2) := by
  let T:=Ioc J (2*J)
  let N:=p*q
  have np : 0<(N:ℝ):=by exact_mod_cast NeZero.pos (p*q)
  have size : T.card=J:=by simp [T]; omega
  have index (i : ℕ) (hi : i∈T) : i<N := by
    exact (mem_Ioc.mp hi).2.trans_lt (bp.trans_le (Nat.le_mul_of_pos_right _ hq.out.pos))
  have inz (i : ℕ) (hi : i∈T) : (i:ZMod N)≠0:=by
    intro z; have vx:=congrArg ZMod.val z
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (index i hi),ZMod.val_zero] at vx
    exact (jp.trans (mem_Ioc.mp hi).1).ne' vx
  have unit (i : ℕ) (hi : i∈T) : IsUnit (i:ZMod N) := by
    rw [ZMod.isUnit_iff_coprime,Nat.coprime_mul_iff_right]
    have pos:=jp.trans (mem_Ioc.mp hi).1
    exact ⟨(hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos ((mem_Ioc.mp hi).2.trans_lt bp))).symm,
      (hq.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos ((mem_Ioc.mp hi).2.trans_lt bq))).symm⟩
  have low (i : ℕ) (hi : i∈T) : (N:ℝ)^2≤(4*Real.pi*J)^2*chordWeight (i:ZMod N) := by
    have d:=short_chord (N:=N) i
    have m : (i:ℝ)≤2*J:=by exact_mod_cast (mem_Ioc.mp hi).2
    have h : ‖1-ZMod.stdAddChar (-(i:ZMod N))‖*N ≤ 4*Real.pi*J := by
      nlinarith only [(le_div_iff₀ np).mp d,mul_le_mul_of_nonneg_left m Real.pi_pos.le]
    have nz : 1-ZMod.stdAddChar (-(i:ZMod N))≠0 := by
      intro z; apply inz i hi; apply neg_eq_zero.mp; apply ZMod.injective_stdAddChar
      rw [AddChar.map_zero_eq_one]; exact (sub_eq_zero.mp z).symm
    rw [chordWeight,←div_eq_mul_inv,le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr nz))]
    nlinarith only [pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) np.le) h 2]
  let cast (i : ℕ):ZMod N:=i
  have inj : (T: Set ℕ).InjOn cast:=by
    intro i hi j hj eq
    have vals:=congrArg ZMod.val eq
    simpa [cast,ZMod.val_natCast,Nat.mod_eq_of_lt (index i hi),Nat.mod_eq_of_lt (index j hj)] using vals
  have sub : T.image cast⊆Aᶜ.filter IsUnit:=by
    intro k hk; obtain ⟨i,hi,rfl⟩:=mem_image.mp hk
    exact mem_filter.mpr ⟨mem_compl.mpr (omitBand i hi),unit i hi⟩
  have sums:=sum_le_sum low
  rw [sum_const,size,nsmul_eq_mul,←mul_sum] at sums
  have mass:=sum_le_sum_of_subset_of_nonneg (f:=chordWeight) sub (by intros; dsimp [chordWeight]; positivity)
  rw [sum_image inj] at mass
  have chain:=sums.trans (mul_le_mul_of_nonneg_left mass (sq_nonneg _))
  dsimp only
  rw [exact_tail ne op oq A dc]
  apply le_of_mul_le_mul_left (a:=(J:ℝ)) _ (by exact_mod_cast jp)
  change (J:ℝ)*(N:ℝ)^2≤_
  nlinarith only [chain]

end PrimeFactors.JacobiPrefixRoundingFrequency
