import PrimeFactors.OddGridPairResonances
import PrimeFactors.OddGridResonantCoefficientSum
import PrimeFactors.OddGridAbsoluteSineMean

/-! A four-column test when every short zero frequency comes from two
separate two-column cancellations. -/
namespace PrimeFactors.OddGridSplitResonances

open Finset OddGridPairResonances OddGridResonantCoefficientSum OddGridRankOneSpectrum
open OddGridPolynomialCertificate OddPrefixSineWave OddPrefixShiftKernel
open scoped Classical

/-- The order of the four slopes is (a,b,c,e); the separate pairs are (a,c)
and (b,e). All short odd modes are included, also if there are no resonances. -/
def Split {d : ℕ} (a b c e : ZMod d) := ∀ i j k m : Mode,
  frequency a c (i,k)+frequency b e (j,m)=0 → frequency a c (i,k)=0

private noncomputable def encode (f : Fin 4→Mode) : Pair×Pair := ((f 0,f 2),(f 1,f 3))

private theorem inj : Function.Injective encode := by
  intro f g h; funext i; fin_cases i
  · exact congrArg (fun z : Pair×Pair => z.1.1) h
  · exact congrArg (fun z : Pair×Pair => z.2.1) h
  · exact congrArg (fun z : Pair×Pair => z.1.2) h
  · exact congrArg (fun z : Pair×Pair => z.2.2) h

private noncomputable def pairs {d : ℕ} (a c : ZMod d) := univ.filter (fun z : Pair => frequency a c z=0)

-- Inspecting binder names here makes the linter reduce the concrete four-mode product.
set_option linter.constructorNameAsVariable false in
private theorem sum_bound {d : ℕ} (a b c e : ZMod d) (split : Split a b c e) :
    (∑ f∈resonances ![a,b,c,e],∏ i,amplitude (f i).2) ≤
    (∑ z∈pairs a c, mass z)*(∑ z∈pairs b e,mass z) := by
  let S:=resonances ![a,b,c,e]
  let W (z : Pair×Pair) := mass z.1*mass z.2
  have sub : S.image encode⊆pairs a c ×ˢ pairs b e := by
    apply image_subset_iff.mpr
    intro f hf
    change f ∈ resonances ![a,b,c,e] at hf
    unfold resonances at hf
    have h := (mem_filter.mp hf).2
    simp only [Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] at h
    have both : frequency a c (f 0,f 2)+frequency b e (f 1,f 3)=0 := by
      dsimp [frequency,first,second]; linear_combination h
    have left := split _ _ _ _ both
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,left⟩,
      mem_filter.mpr ⟨mem_univ _,by rw [left,zero_add] at both; exact both⟩⟩
  calc
    _ = ∑ f∈S,W (encode f) := by
      apply sum_congr rfl; intro f _; simp only [Fin.prod_univ_four,W,encode,mass]; ring
    _ = ∑ z∈S.image encode,W z := (sum_image (f:=W) inj.injOn).symm
    _ ≤ ∑ z∈pairs a c ×ˢ pairs b e,W z := sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
    _ = _ := by simp only [W,sum_product,←mul_sum,←sum_mul]

/-- Bound the entire smoothed correlation using both individual ratio lines. -/
theorem smoothed {d : ℕ} [Fact d.Prime] (large : 1250<d) (a b c e : (ZMod d)ˣ)
    (ac : a.val≠c.val) (ac' : a.val≠ -c.val) (be : b.val≠e.val) (be' : b.val≠ -e.val)
    (split : Split a.val b.val c.val e.val) :
    625*|∑ t : ZMod d,poly (sine (t*a.val))*poly (sine (t*b.val))*
      poly (sine (t*c.val))*poly (sine (t*e.val))|≤49*(d:ℝ) := by
  have left := OddGridPairResonances.bound large a c ac ac'
  have right := OddGridPairResonances.bound large b e be be'
  rw [←sum_filter] at left right
  have both := Nat.mul_le_mul left right
  have cap := Nat.mul_le_mul_left 625 (sum_bound a.val b.val c.val e.val split)
  have capped : 625*(∑ f∈resonances ![a.val,b.val,c.val,e.val],∏ i,amplitude (f i).2) ≤
      49*(16*scale^4) := cap.trans (by dsimp only [pairs]; nlinarith only [both])
  have four := four_bound ![a.val,b.val,c.val,e.val]
  conv_lhs at four =>
    simp only [Fin.prod_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  have rc := (Nat.cast_le (α:=ℝ)).mpr capped
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at rc
  have realCap := mul_le_mul_of_nonneg_left rc (show (0:ℝ)≤d by positivity)
  apply le_of_mul_le_mul_left (a:=16*(scale:ℝ)^4) ?_ (by norm_num [scale])
  linarith only [mul_le_mul_of_nonneg_left four (by norm_num : (0:ℝ)≤625),realCap]

/-- At least 187d/30000 sites distinguish distinct equal-product rows through
the first third when every short relation splits into the same two pairs. -/
theorem many_third {d : ℕ} [Fact d.Prime] (odd : Odd d) (large : 1250<d)
    (a b c e : (ZMod d)ˣ) (prod : a.val*b.val=c.val*e.val)
    (diff : ¬Equivalent a.val b.val c.val e.val) (split : Split a.val b.val c.val e.val) :
    187*d<30000*(OddGridDegreeTwentyFive.sites a b c e ((d+2)/3)).card := by
  have same (h : a.val=c.val) : b.val=e.val := mul_left_cancel₀ c.ne_zero (h ▸ prod)
  have opp (h : a.val= -c.val) : b.val= -e.val := by
    apply mul_left_cancel₀ c.ne_zero
    rw [h] at prod; linear_combination -prod
  have same' (h : b.val=e.val) : a.val=c.val := mul_right_cancel₀ e.ne_zero (h ▸ prod)
  have opp' (h : b.val= -e.val) : a.val= -c.val := by
    apply mul_right_cancel₀ e.ne_zero
    rw [h] at prod; linear_combination -prod
  have smooth := smoothed large a b c e (fun h=>diff (Or.inl ⟨h,same h⟩))
    (fun h=>diff (Or.inr (Or.inr (Or.inl ⟨h,opp h⟩))))
    (fun h=>diff (Or.inl ⟨same' h,h⟩))
    (fun h=>diff (Or.inr (Or.inr (Or.inl ⟨opp' h,h⟩)))) split
  have error := (le_abs_self _).trans (OddGridAbsoluteSineMean.finite_error odd (by omega) a b c e)
  have lower : 1729*(d:ℝ)<10000*(OddGridNearHalf.distance a b c e:ℝ) := by
    linarith only [smooth,error,le_abs_self (∑t : ZMod d,poly (sine (t*a.val))*poly (sine (t*b.val))*
      poly (sine (t*c.val))*poly (sine (t*e.val)))]
  have natLower : 1729*d<10000*OddGridNearHalf.distance a b c e := by exact_mod_cast lower
  have cap := OddGridDegreeTwentyFive.suffix_cap (J:=(d+2)/3) a b c e
  omega

theorem first_third {d : ℕ} [Fact d.Prime] (odd : Odd d) (large : 1250<d)
    (a b c e : (ZMod d)ˣ) (prod : a.val*b.val=c.val*e.val)
    (diff : ¬Equivalent a.val b.val c.val e.val) (split : Split a.val b.val c.val e.val) :
    ∃ j : ℕ, 0<j ∧ j≤(d+2)/3 ∧ column a (j:ZMod d)+column b j≠column c j+column e j := by
  have num := many_third odd large a b c e prod diff split
  obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0<(OddGridDegreeTwentyFive.sites a b c e ((d+2)/3)).card)
  obtain ⟨inside,ne⟩ := mem_filter.mp hj
  exact ⟨j,(mem_Icc.mp inside).1,(mem_Icc.mp inside).2,ne⟩

end PrimeFactors.OddGridSplitResonances
