import PrimeFactors.PairedGridEncoding

/-! # Distinct transcripts of independent integer point measures on two grids

The seven signed binomial differences diagonalize the first seven Newton
polynomials. The two grids may carry independent weights here. -/

namespace PrimeFactors.TwoGridMeasurePopulation

open Finset Polynomial EvenMomentFactorialBounds PairedGridEncoding

noncomputable section

abbrev Index := Fin 7

/-- An arbitrary integer mass at each of the seven nodes. -/
abbrev Measure := Index → ℤ

/-- The t-th power moment of the measure on the grid starting at a. -/
noncomputable def sample (a : ℤ) (w : Measure) (t : ℕ) : ℤ :=
  ∑ i, w i * (a + 16*(i.val:ℤ))^t

/-- The measurement obtained by substituting the monic Newton polynomial for a power. -/
noncomputable def coefficient (a : ℤ) (w : Measure) (r : Index) : ℤ :=
  ∑ i, w i * (grid a 16 r).eval (a + 16*(i.val:ℤ))

private noncomputable def difference (s i : Index) : ℤ :=
  (-1 : ℤ)^(s.val-i.val) * (s.val.choose i.val : ℤ)

private theorem dual (s r : Index) :
    ∑ i : Index, difference s i * (i.val.choose r.val : ℤ) =
      if s=r then 1 else 0 := by
  revert s r
  decide +kernel

/-- Explicit signed point weights with freely prescribed binomial coordinates. -/
noncomputable def weights (x : Index → ℤ) : Measure := fun i => ∑ s, x s * difference s i

theorem diagonal (a : ℤ) (x : Index → ℤ) (r : Index) :
    coefficient a (weights x) r = (x r * 16^r.val) * r.val.factorial := by
  simp only [coefficient,weights,eval_grid,DifferenceLane.basis_on_lane,Ring.choose_natCast,
    sum_mul]
  rw [sum_comm]
  have term (s : Index) :
      (∑ i : Index, x s * difference s i *
        (16^r.val * (r.val.factorial:ℤ) * (i.val.choose r.val:ℤ))) =
      (x s * 16^r.val * r.val.factorial) * (if s=r then 1 else 0) := by
    rw [←dual s r,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  simp_rw [term]
  simp

private theorem entry (a : ℤ) (w : Measure) (r : Index) :
    coefficient a w r = ∑ t ∈ range 7, (grid a 16 r).coeff t * sample a w t := by
  have expansion (y : ℤ) := eval_eq_sum_range' (p:=grid a 16 r) (n:=7)
    (by rw [degree_grid]; exact r.isLt) y
  simp only [coefficient,expansion,sample,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro i _
  ring

private theorem coefficient_congr {k : ℕ} (a : ℤ) {w v : Measure}
    (same : ∀ t : Index, sample a w t ≡ sample a v t [ZMOD (2:ℤ)^k]) (r : Index) :
    coefficient a w r ≡ coefficient a v r [ZMOD (2:ℤ)^k] := by
  rw [entry,entry,Int.modEq_iff_dvd,←sum_sub_distrib]
  apply dvd_sum
  intro t ht
  rw [←mul_sub]
  exact dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp (same ⟨t,mem_range.mp ht⟩)) _

/-- Modular inverses of the odd part of the seven diagonal factors, at the
precision surviving in each row of a 31-bit reading. -/
private noncomputable def unitInverse : Fin 7 → ℤ := ![1,1,1,174763,2731,239,5]

private theorem inverse_diagonal (r : Index) :
    unitInverse r * (16:ℤ)^r.val * r.val.factorial ≡
      (2:ℤ)^(bits 4 r.val) [ZMOD 2^31] := by
  simp only [bits,DifferenceLane.factorial_bits]
  fin_cases r <;>
    norm_num [unitInverse,Nat.digits_of_two_le_of_pos,
      Nat.factorial,Int.ModEq]

/-- Every allowed tuple of coefficient residues occurs, with one common
signed measure for all seven prescribed coordinates. -/
theorem prescribe (a : ℤ) (digits : Index → ℤ) :
    ∃ w : Measure, ∀ r : Index, coefficient a w r ≡
      digits r * (2:ℤ)^(bits 4 r.val) [ZMOD 2^31] := by
  refine ⟨weights (fun r => digits r*unitInverse r),fun r => ?_⟩
  rw [diagonal]
  simpa only [mul_assoc] using (inverse_diagonal r).mul_left (digits r)

/-- Use the surviving bits as integer binomial coordinates of a measure. -/
noncomputable def wordMeasure {k : ℕ} (w : Words k) : Measure := weights (fun r => ((w r).val : ℤ))

/-- The canonical measures have distinct power samples at the stated precision. -/
theorem word_injective {k : ℕ} (a : ℤ) {w v : Words k}
    (same : ∀ t : Index, sample a (wordMeasure w) t ≡ sample a (wordMeasure v) t [ZMOD (2:ℤ)^k]) :
    w=v := by
  funext r
  have diag := Int.modEq_iff_dvd.mp (coefficient_congr a same r)
  simp only [wordMeasure,diagonal] at diag
  rw [←sub_mul,←sub_mul] at diag
  have small := (DifferenceLane.dyadic_diagonal k 4 r.val
    ((v r).val-(w r).val : ℤ)).mp diag
  have congruent := Int.modEq_iff_dvd.mpr small
  have natcong : (w r).val ≡ (v r).val [MOD 2^(k-bits 4 r.val)] := by
    apply Int.natCast_modEq_iff.mp
    simpa [DifferenceLane.precision,bits] using congruent
  exact Fin.ext (natcong.eq_of_lt_of_lt (w r).isLt (v r).isLt)

/-- The two original branch samples obtained from the two independent grids. -/
noncomputable def transcript (u v : Measure) (t : Index) : ZMod (2^32) × ZMod (2^32) :=
  let A := sample 1 u t
  let B := sample 9 v t
  ((2*(A+B) : ℤ), (2*(A-B) : ℤ))

/-- Canonical transcripts indexed by the 114-bit and 121-bit words. -/
noncomputable def realize (w : Word) := transcript (wordMeasure w.1) (wordMeasure w.2)

theorem realize_injective : Function.Injective realize := by
  intro x y same
  have both (t : Index) :
      (2*(sample 1 (wordMeasure x.1) t+sample 9 (wordMeasure x.2) t):ℤ) ≡
        2*(sample 1 (wordMeasure y.1) t+sample 9 (wordMeasure y.2) t) [ZMOD 2^32] ∧
      (2*(sample 1 (wordMeasure x.1) t-sample 9 (wordMeasure x.2) t):ℤ) ≡
        2*(sample 1 (wordMeasure y.1) t-sample 9 (wordMeasure y.2) t) [ZMOD 2^32] := by
    have pair := congrFun same t
    have fst := (ZMod.intCast_eq_intCast_iff ..).mp (congrArg Prod.fst pair)
    have snd := (ZMod.intCast_eq_intCast_iff ..).mp (congrArg Prod.snd pair)
    exact ⟨by simpa only [Nat.cast_pow,Nat.cast_ofNat] using fst,
      by simpa only [Nat.cast_pow,Nat.cast_ofNat] using snd⟩
  have aw : x.1=y.1 := by
    apply word_injective 1
    intro t
    obtain ⟨h,g⟩ := both t
    rw [Int.modEq_iff_dvd] at h g ⊢
    obtain ⟨i,hi⟩ := h
    obtain ⟨j,hj⟩ := g
    exact ⟨i+j,by linarith only [hi,hj]⟩
  apply Prod.ext aw
  apply word_injective 9
  intro t
  have h := (both t).1
  rw [aw,Int.modEq_iff_dvd] at h
  rw [Int.modEq_iff_dvd]
  obtain ⟨i,hi⟩ := h
  exact ⟨i,by linarith only [hi]⟩

/-- Any code distinguishing this family has at least 2^235 possible outputs. -/
theorem lower_bound {C : Type*} [Fintype C] (encode : (Index → ZMod (2^32) × ZMod (2^32)) → C)
    (faithful : ∀ x y : Word, encode (realize x)=encode (realize y) → realize x=realize y) :
    2^235 ≤ Fintype.card C := by
  rw [←word_count.2.2]
  exact Fintype.card_le_of_injective (encode ∘ realize)
    (fun x y eq => realize_injective (faithful x y eq))

open PeriodicMomentCongruence

private theorem row4 (a : ℤ) (w : Measure) (r : Index) :
    row a (fun t => 4*(sample a w t:ℚ)) r ∈ multiples (bits 4 r.val + 2) := by
  have e : row a (fun t => 4*(sample a w t:ℚ)) r = (4*coefficient a w r : ℤ) := by
    change (grid a 16 r).sum (fun t c => (c:ℚ)*(4*(sample a w (0+t):ℚ)))=_
    rw [(grid a 16 r).sum_over_range' (fun _ => by simp) 7 (by rw [degree_grid]; exact r.isLt),
      entry,Int.cast_mul,Int.cast_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro t _
    simp only [Nat.zero_add,Int.cast_mul,Int.cast_ofNat]
    ring
  rw [e]
  apply of_dvd
  have base : (2:ℤ)^(bits 4 r.val) ∣ (16:ℤ)^r.val * r.val.factorial := by
    have h := (DifferenceLane.dyadic_diagonal (bits 4 r.val) 4 r.val 1).mpr
      (by simp [DifferenceLane.precision,bits])
    simpa using h
  have div : (2:ℤ)^(bits 4 r.val) ∣ coefficient a w r := by
    apply dvd_sum
    intro i _
    rw [eval_grid,DifferenceLane.basis_on_lane]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left base _) _
  obtain ⟨z,hz⟩ := div
  exact ⟨z,by rw [hz,pow_add]; ring⟩

private noncomputable def first (u v : Measure) (t : ℕ) := 2*(sample 1 u t+sample 9 v t)
private noncomputable def second (u v : Measure) (t : ℕ) := 2*(sample 1 u t-sample 9 v t)

private theorem word_for (u v : Measure) :
    ∃ w : Word, Represents w (fun t => (first u v t:ℚ)) (fun t => (second u v t:ℚ)) := by
  apply encode
  · have eq : (fun t => (first u v t:ℚ))+(fun t => (second u v t:ℚ)) =
        (fun t => 4*(sample 1 u t:ℚ)) := by
      funext t
      simp [first,second]
      ring
    intro r hr
    rw [eq]; exact row4 1 u ⟨r,hr⟩
  · have eq : (fun t => (first u v t:ℚ))-(fun t => (second u v t:ℚ)) =
        (fun t => 4*(sample 9 v t:ℚ)) := by
      funext t
      simp [first,second]
      ring
    intro r hr
    rw [eq]; exact row4 9 v ⟨r,hr⟩

private theorem same_residue {a b : ℤ} {z : ℚ}
    (ha : (a:ℚ)-z∈multiples 32) (hb : (b:ℚ)-z∈multiples 32) :
    (a:ZMod (2^32))=(b:ZMod (2^32)) := by
  have d : (b:ℚ)-a ∈ multiples 32 := by
    simpa only [sub_sub_sub_cancel_right] using (multiples 32).sub_mem hb ha
  have h : NegativeEightMoments.Delta 32 (b:ℚ) (a:ℚ) := by
    change NegativeEightMoments.Delta 32 ((b:ℚ)-a) 0 at d
    simpa only [NegativeEightMoments.Delta,sub_zero] using d
  apply (ZMod.intCast_eq_intCast_iff ..).mpr
  rw [Int.modEq_iff_dvd]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using NegativeEightSquareReading.delta_int.mp h

/-- Exact number of 32-bit paired transcripts from seven independently
weighted nodes in each of the two grids. -/
theorem transcript_count : Nat.card (Set.range (Function.uncurry transcript)) = 2^235 := by
  classical
  let T := Set.range (Function.uncurry transcript)
  let rep (x : T) := x.property.choose
  have repr (x : T) : transcript (rep x).1 (rep x).2 = x.val := x.property.choose_spec
  let code (x : T) := (word_for (rep x).1 (rep x).2).choose
  have enc (x : T) : Represents (code x) (fun t => (first (rep x).1 (rep x).2 t:ℚ))
      (fun t => (second (rep x).1 (rep x).2 t:ℚ)) := (word_for (rep x).1 (rep x).2).choose_spec
  have inject : Function.Injective code := by
    intro x y eq
    apply Subtype.ext
    rw [←repr x,←repr y]
    funext t
    have one := enc x
    rw [eq] at one
    have left := one t.val t.isLt
    have right := enc y t.val t.isLt
    exact Prod.ext (same_residue left.1 right.1) (same_residue left.2 right.2)
  let pack (w : Word) : T := ⟨realize w,⟨(wordMeasure w.1,wordMeasure w.2),rfl⟩⟩
  have lower : Function.Injective pack := fun x y eq => realize_injective (congrArg Subtype.val eq)
  change Nat.card T = _
  rw [Nat.card_eq_fintype_card,←word_count.2.2]
  exact le_antisymm (Fintype.card_le_of_injective code inject) (Fintype.card_le_of_injective pack lower)

/-- The moment of an arbitrary finitely supported signed measure on the whole progression. -/
noncomputable def gridSample (a : ℤ) (S : Finset ℤ) (w : ℤ → ℤ) (t : ℕ) : ℤ :=
  ∑ y ∈ S, w y*(a+16*y)^t

/-- Seven nodes suffice to represent the first seven integral moments of
any signed measure on the entire progression, including negative nodes. -/
theorem collapse (a : ℤ) (S : Finset ℤ) (w : ℤ → ℤ) :
    ∃ v : Measure, ∀ t : Index, sample a v t=gridSample a S w t := by
  let v := weights (fun r => ∑ y ∈ S, w y*Ring.choose y r.val)
  refine ⟨v,?_⟩
  have agrees (r : Index) : coefficient a v r =
      ∑ y∈S,w y*(grid a 16 r).eval (a+16*y) := by
    simp only [v,diagonal,eval_grid,DifferenceLane.basis_on_lane,sum_mul]
    apply sum_congr rfl
    intro y _
    ring
  have equations (r : Index) :
      ∑ t∈range (r.val+1), (grid a 16 r).coeff t*(sample a v t-gridSample a S w t)=0 := by
    let P := grid a 16 r
    have ex (z : ℤ) : P.eval z=∑ t∈range (r.val+1),P.coeff t*z^t := by
      rw [eval_eq_sum_range,show P.natDegree=r.val from degree_grid ..]
    have expand {ι : Type} (U : Finset ι) (weight node : ι → ℤ) :
        ∑ i∈U,weight i*P.eval (node i)=
          ∑ t∈range (r.val+1),P.coeff t*(∑ i∈U,weight i*(node i)^t) := by
      simp only [ex,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      apply sum_congr rfl
      intro i _
      ring
    simp only [mul_sub,sum_sub_distrib,sub_eq_zero]
    exact (expand univ v (fun i => a+16*(i.val:ℤ))).symm.trans
      ((agrees r).trans (expand S w (fun i => a+16*i)))
  suffices all : ∀ n<7, sample a v n=gridSample a S w n from fun t => all t t.isLt
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    let r : Index := ⟨n,hn⟩
    have eq := equations r
    have zero : (∑ t∈range n,(grid a 16 r).coeff t*(sample a v t-gridSample a S w t))=0 := by
      apply sum_eq_zero
      intro t ht
      have lt := mem_range.mp ht
      rw [ih t lt (lt.trans hn),sub_self,mul_zero]
    have lc : (grid a 16 r).coeff n=1 := by
      simpa only [degree_grid] using (monic_grid a 16 r.val).coeff_natDegree
    change (∑ t ∈ range (n+1), _)=0 at eq
    rw [sum_range_succ,zero,zero_add,lc,one_mul,sub_eq_zero] at eq
    exact eq

end

end PrimeFactors.TwoGridMeasurePopulation
