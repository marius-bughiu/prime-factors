import PrimeFactors.SieveSlopeWindow

/-! What a quadratic-image sieve at seven leaves in the contiguous baby window
of the residue-one control. Further primes or independent constraints can reduce
this single-component count. -/

namespace PrimeFactors.SieveSlopeResidueCount

open Finset SieveSlopeWindow DegenerateSieveSlope QuadraticCollisionRows

abbrev F := ZMod 7

noncomputable def residues (a b c : F) : Finset F :=
  univ.image fun x => a*x^2+b*x+c

noncomputable def kept (A : Finset F) (start stop : ℤ) : Finset ℤ :=
  (Icc start stop).filter fun z => (z:F)∈A

/-- All 6 choices of nonzero leading coefficient and all coefficient pairs
have the same four-element image at this prime. -/
theorem four_residues : ∀ a b c : F, a≠0 → (residues a b c).card=4 := by
  unfold residues
  decide +kernel

/-- Each complete seven-slot block contributes all the selected residues,
including in intervals with negative or unaligned first index. -/
theorem blocks_lower (A : Finset F) (start stop : ℤ) (n : ℕ)
    (room : start+7*(n:ℤ)≤stop+1) : n*A.card≤(kept A start stop).card := by
  let point (x : ℕ × F) : ℤ := start+7*x.1+((x.2-(start:F)).val:ℤ)
  have reduce (x : ℕ × F) : (point x:F)=x.2 := by
    dsimp [point]
    push_cast
    rw [show (7:F)=0 by decide,zero_mul,add_zero,ZMod.natCast_zmod_val]
    abel
  rw [←card_range n,←card_product]
  apply card_le_card_of_injOn point
  · intro x hx
    obtain ⟨step,yes⟩ := mem_product.mp hx
    have low := Nat.zero_le (x.2-(start:F)).val
    have high := (x.2-(start:F)).val_lt
    change (x.2-(start:F)).val<7 at high
    have index := mem_range.mp step
    refine mem_filter.mpr ⟨mem_Icc.mpr ?_,(reduce x).symm ▸ yes⟩
    dsimp [point]
    omega
  · intro x hx y hy same
    have second : x.2=y.2 := (reduce x).symm.trans ((congrArg (fun z : ℤ => (z:F)) same).trans (reduce y))
    apply Prod.ext _ second
    dsimp [point] at same
    rw [second] at same
    omega

theorem whole_blocks (A : Finset F) (start : ℤ) (n : ℕ) :
    (kept A start (start+7*(n:ℤ)-1)).card=n*A.card := by
  let stop := start+7*(n:ℤ)-1
  have room : start+7*(n:ℤ)≤stop+1 := by dsimp [stop]; omega
  have yes := blocks_lower A start stop n room
  have no := blocks_lower Aᶜ start stop n room
  have total : (kept A start stop).card+(kept Aᶜ start stop).card=7*n := by
    simp only [kept,mem_compl]
    rw [filter_card_add_filter_neg_card_eq_card,Int.card_Icc]
    dsimp [stop]
    omega
  have all := A.card_add_card_compl
  rw [show Fintype.card F=7 from ZMod.card 7] at all
  have sum : n*A.card+n*Aᶜ.card=7*n := by rw [←Nat.mul_add,all,Nat.mul_comm]
  change (kept A start stop).card=n*A.card
  omega

theorem at_least_624 {a b c : F} (unit : a≠0) {start stop : ℤ}
    (length : 1094≤stop-start+1) : 624≤(kept (residues a b c) start stop).card := by
  have h := blocks_lower (residues a b c) start stop 156 (by omega)
  simpa only [four_residues a b c unit] using h

/-- This lower bound applies to each usable row in the public lane, for any
intercept and any contiguous enclosure of its endpoint labels. -/
theorem usable_retains {a t : ℤ} (pos : 0<a) (cap : a≤39) (usable : ¬7 ∣ a)
    (row : Row 7 221 6 a t) (b c : F) (lo hi B : ℚ)
    (low : lo≤label 903042877286993 1547 a t B 21249593 ∧ lo≤label 903042877286993 1547 a t B 30050476)
    (high : label 903042877286993 1547 a t B 21249593≤hi ∧ label 903042877286993 1547 a t B 30050476≤hi) :
    624≤(kept (residues a b c) ⌈lo⌉ ⌊hi⌋).card := by
  apply at_least_624 _ (control_enclosure pos cap usable row lo hi B low high)
  exact fun zero => usable ((ZMod.intCast_zmod_eq_zero_iff_dvd a 7).mp zero)

/-- The short row has nonzero linear coefficient at seven, so all eleven
integer slots in its full endpoint envelope survive the same sieve. -/
theorem short_control : residues 7 320 2641348976=univ ∧
    (kept (residues 7 320 2641348976) 176 186).card=11 := by
  have full : residues 7 320 2641348976=univ := by unfold residues; decide +kernel
  exact ⟨full,by simp [full,kept,Int.card_Icc]⟩

theorem control_image : residues 36 825 (-69807080074)={1,2,3,5} := by
  unfold residues
  decide +kernel

theorem control_survivors : (kept (residues 36 825 (-69807080074)) (-2964) (-1871)).card=625 := by
  rw [control_image]
  let A : Finset F := {1,2,3,5}
  have lower := whole_blocks A (-2964) 156
  change (kept A (-2964) (-1873)).card=156*A.card at lower
  have decomp : kept A (-2964) (-1871) = insert (-1871) (kept A (-2964) (-1873)) := by
    ext z
    simp only [kept,mem_filter,mem_Icc,mem_insert]
    have yes : ((-1871:ℤ):F)∈A := by decide +kernel
    have no : ((-1872:ℤ):F)∉A := by decide +kernel
    constructor
    · rintro ⟨⟨l,h⟩,inside⟩
      rcases (show z= -1871 ∨ z= -1872 ∨ z≤-1873 by omega) with eq|eq|other
      · exact Or.inl eq
      · exact False.elim (no (eq ▸ inside))
      · exact Or.inr ⟨⟨l,other⟩,inside⟩
    · rintro (rfl|⟨⟨l,h⟩,inside⟩)
      · exact ⟨by decide,yes⟩
      · exact ⟨⟨l,by omega⟩,inside⟩
  have absent : (-1871:ℤ)∉kept A (-2964) (-1873) := by simp [kept]
  change (kept A (-2964) (-1871)).card=625
  rw [decomp,card_insert_of_not_mem absent,lower,show A.card=4 by decide +kernel]

/-- A gap of five slots separates the shortest usable slope from all the
other usable slopes in this particular lane. -/
theorem unique_narrow {a t : ℤ} (pos : 0<a) (cap : a≤39) (usable : ¬7 ∣ a)
    (row : Row 7 221 6 a t) (B : ℚ)
    (short : |label 903042877286993 1547 a t B 30050476-label 903042877286993 1547 a t B 21249593|<1099) :
    a=36 ∧ t= -185 := by
  rw [spread (by norm_num) (by norm_num)] at short
  norm_num at short
  let R : ℚ := 903042877286993/638560384456268
  have small : |(a:ℚ)-t*R| < 1099*1547/5689 := by
    dsimp [R]
    linarith only [short]
  obtain ⟨l,u⟩ := abs_lt.mp small
  dsimp [R] at l u
  have lo : (-1099:ℤ)*1547*638560384456268 <
      5689*(a*638560384456268-t*903042877286993) := by
    exact_mod_cast (show (-1099:ℚ)*1547*638560384456268 <
      5689*((a:ℚ)*638560384456268-t*903042877286993) by linarith only [l])
  have hi : 5689*(a*638560384456268-t*903042877286993) <
      (1099:ℤ)*1547*638560384456268 := by
    exact_mod_cast (show 5689*((a:ℚ)*638560384456268-t*903042877286993) <
      (1099:ℚ)*1547*638560384456268 by linarith only [u])
  obtain ⟨h,ht,cong⟩ := parameter.mp row
  have minH : -2<h := by
    by_contra! below
    linarith only [lo,hi,ht,pos,cap,below]
  have maxH : h<1 := by
    by_contra! above
    linarith only [lo,hi,ht,pos,cap,above]
  have nonzero : h≠0 := by
    rintro rfl
    exact usable ((show IsCoprime (7:ℤ) 6 from ⟨1,-1,by decide⟩).dvd_of_dvd_mul_right
      (by simpa using cong))
  have which : h= -1 := by omega
  subst h
  omega

private theorem from_encoded {a b c t : ℤ} (row : Encodes 903042877286993 1547 1 a b c t) :
    Row 7 221 6 a t := by
  obtain ⟨k,hk⟩ := (slopes (show IsCoprime (1547:ℤ) 1 from isCoprime_one_right)).mp ⟨b,c,row⟩
  refine ⟨t*((1327*903042877286993-1)/1547)-1327*k,?_⟩
  norm_num at hk ⊢
  linear_combination -1327*hk

/-- Among genuine usable rows the lower bound is exactly 625. For the sole
slope whose enclosure can be shorter than 1,099, changing the row lift
translates the image and the integer index interval by the same amount. -/
theorem minimum_survivors {a b c t : ℤ} (pos : 0<a) (cap : a≤39) (usable : ¬7 ∣ a)
    (enc : Encodes 903042877286993 1547 1 a b c t) (lo hi : ℚ)
    (low : lo≤label 903042877286993 1547 a t (intercept 1547 1 a b) 21249593 ∧
      lo≤label 903042877286993 1547 a t (intercept 1547 1 a b) 30050476)
    (high : label 903042877286993 1547 a t (intercept 1547 1 a b) 21249593≤hi ∧
      label 903042877286993 1547 a t (intercept 1547 1 a b) 30050476≤hi) :
    625≤(kept (residues a b c) ⌈lo⌉ ⌊hi⌋).card := by
  by_cases wide : 1099≤⌊hi⌋-⌈lo⌉+1
  · have h := blocks_lower (residues a b c) ⌈lo⌉ ⌊hi⌋ 157 (by omega)
    rw [four_residues _ _ _ (by
      intro hz
      exact usable ((ZMod.intCast_zmod_eq_zero_iff_dvd a 7).mp hz))] at h
    omega
  have short : |label 903042877286993 1547 a t (intercept 1547 1 a b) 30050476-
      label 903042877286993 1547 a t (intercept 1547 1 a b) 21249593|<1099 := by
    by_contra! longer
    have slots := enclosed_slots low high longer
    norm_num at slots
    omega
  obtain ⟨rfl,rfl⟩ := unique_narrow pos cap usable (from_encoded enc) _ short
  obtain ⟨original,_,_,_,_,left,right⟩ := control_slots
  obtain ⟨z,hb,hc⟩ := (same_slope (by decide : (1547:ℤ)≠0)
    (show IsCoprime (1547:ℤ) 1 from isCoprime_one_right) original).mp enc
  have shifts (p : ℚ) : label 903042877286993 1547 36 (-185) (intercept 1547 1 36 b) p=
      label 903042877286993 1547 36 (-185) 1276203 p+z := by
    unfold label intercept
    rw [hb]
    push_cast
    ring
  have l := Int.ceil_mono low.1
  have h := Int.floor_mono high.2
  simp only [Int.cast_neg,Int.cast_ofNat] at l h ⊢
  rw [shifts,Int.ceil_add_intCast,left] at l
  rw [shifts,Int.floor_add_intCast,right] at h
  have zero : (1547:F)=0 := by decide +kernel
  have bc : (b:F)=825 := by rw [hb]; push_cast; rw [zero,mul_zero,add_zero]
  have cc : (c:F)= -69807080074+(z:F) := by rw [hc]; push_cast; ring
  rw [←control_survivors]
  apply card_le_card_of_injOn (fun i : ℤ => i+z)
  · intro i hi
    obtain ⟨between,inside⟩ := mem_filter.mp hi
    obtain ⟨il,iu⟩ := mem_Icc.mp between
    obtain ⟨x,_,eq⟩ := mem_image.mp inside
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_image.mpr ⟨x,mem_univ _,?_⟩⟩
    rw [bc,cc,Int.cast_add,←eq]
    ring
  · intro x _ y _ same
    exact add_right_cancel same

end PrimeFactors.SieveSlopeResidueCount
