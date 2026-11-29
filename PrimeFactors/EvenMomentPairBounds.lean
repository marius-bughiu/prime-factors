import PrimeFactors.NegativeEightTamePair

/-! # Paired even-power sums with an antisymmetric integer weight

The bounds depend on the gap between the two exponents. They apply to
the finite integer sums before an interpretation as analytic values. -/

namespace PrimeFactors.EvenMomentPairBounds

open Finset NegativeEightTamePair

private theorem base_square {j : ℕ} {k : ℤ} (period : k∣16)
    (base : k∣((j%8:ℕ):ℤ)^2-1) : k∣(j:ℤ)^2-1 := by
  have decomp : (j:ℤ)=(j%8:ℕ)+8*(j/8:ℕ) := by exact_mod_cast (Nat.mod_add_div j 8).symm
  have eq : (j:ℤ)^2-1=16*((j/8:ℕ):ℤ)*(4*(j/8:ℕ)+(j%8:ℕ))+(((j%8:ℕ):ℤ)^2-1) := by
    conv_lhs => rw [decomp]
    ring
  rw [eq]
  exact dvd_add ((period.mul_right _).mul_right _) base

private theorem basic_square {j : ℕ} (odd : Odd j) : (8:ℤ)∣(j:ℤ)^2-1 := by
  apply base_square (by decide)
  have tab : ∀ r : Fin 8,Odd r.val → (8:ℤ)∣(r.val:ℤ)^2-1 := by decide
  exact tab ⟨j%8,Nat.mod_lt _ (by decide)⟩ (Nat.odd_iff.mpr
    ((Nat.mod_mod_of_dvd j (by decide : 2∣8)).trans (Nat.odd_iff.mp odd)))

private theorem better_square {j : ℕ} (cl : j%8=1 ∨ j%8=7) : (16:ℤ)∣(j:ℤ)^2-1 := by
  apply base_square (by decide)
  rcases cl with h|h <;> rw [h] <;> decide

private theorem square_chain {x : ℤ} (odd : Odd x) (b : ℕ)
    (start : (2:ℤ)^b∣x^2-1) (d : ℕ) : (2:ℤ)^(b+d)∣x^(2^(d+1))-1 := by
  induction d with
  | zero => simpa using start
  | succ d ih =>
    obtain ⟨a,eq⟩ := (show Odd (x^(2^(d+1))) from odd.pow)
    have extra : (2:ℤ)∣x^(2^(d+1))+1 := ⟨a+1,by omega⟩
    have both := mul_dvd_mul ih extra
    rw [show b+(d+1)=(b+d)+1 by omega,pow_succ,
      show 2^(d+1+1)=2^(d+1)*2 by ring,pow_mul]
    convert both using 1
    ring

private theorem power_gap {j s u v h b : ℕ} (odd : Odd j) (pos : 0<s)
    (step : u=v+2^s*h) (start : (2:ℤ)^b∣(j:ℤ)^2-1) :
    (2:ℤ)^(b+(s-1))∣(j:ℤ)^u-(j:ℤ)^v := by
  have eo : Odd (j:ℤ) := by exact_mod_cast odd
  have grown := square_chain eo b start (s-1)
  rw [show s-1+1=s by omega] at grown
  have one : 1≡(j:ℤ)^(2^s) [ZMOD (2:ℤ)^(b+(s-1))] := Int.modEq_iff_dvd.mpr grown
  have lifted := ((one.pow h).mul_left ((j:ℤ)^v)).dvd
  simpa only [one_pow,mul_one,←pow_mul,←pow_add,←step] using lifted

/-- The individual eighth-power lifting argument at a general dyadic
spacing between the exponents. -/
theorem odd_power_gap {j s u v h : ℕ} (odd : Odd j) (pos : 0<s) (step : u=v+2^s*h) :
    (2:ℤ)^(s+2)∣(j:ℤ)^u-(j:ℤ)^v := by
  have res := power_gap (b:=3) odd pos step (basic_square odd)
  rwa [show 3+(s-1)=s+2 by omega] at res

theorem signed_unit_power_gap {j s u v h : ℕ} (cl : j%8=1 ∨ j%8=7) (pos : 0<s)
    (step : u=v+2^s*h) : (2:ℤ)^(s+3)∣(j:ℤ)^u-(j:ℤ)^v := by
  have odd : Odd j := Nat.odd_iff.mpr (by omega)
  have res := power_gap (b:=4) odd pos step (better_square cl)
  rwa [show 4+(s-1)=s+3 by omega] at res

noncomputable def menu (U u v : ℕ) (c w : ℕ → ℤ) : ℤ :=
  ∑ j∈range U,c j*w j*((j:ℤ)^u-(j:ℤ)^v)

private theorem reflected_sum (m : ℕ) (f : ℕ → ℤ) (zero : f 0=0) (mid : f m=0) :
    ∑ j∈range (2*m),f j=∑ i∈range m,(f (i+1)+f (2*m-(i+1))) := by
  have slide : ∑ i∈range m,f (i+1)=∑ i∈range m,f i := by
    have h := sum_range_succ' f m
    rw [sum_range_succ,zero,mid] at h
    omega
  rw [two_mul,sum_range_add,sum_add_distrib,slide,add_right_inj]
  conv_lhs => rw [←sum_range_reflect _ m]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  congr 1
  omega

private theorem pair_menu {m u v : ℕ} (pos : 0<m) (mid : Even m) {c w : ℕ → ℤ} {K : ℤ}
    (divisor : K∣((2*m:ℕ):ℤ)) (ue : Even u) (ve : Even v)
    (empty : ∀ j,Even j → c j=0) (anti : ∀ j≤2*m,c (2*m-j)= -c j)
    (weight : ∀ j<2*m, Odd j → w (2*m-j)= -w j)
    (entry : ∀ j,Odd j → K∣2*c j*((j:ℤ)^u-(j:ℤ)^v)) :
    K∣menu (2*m) u v c w := by
  unfold menu
  rw [reflected_sum _ _ (by simp [empty 0 (by decide)]) (by simp [empty m mid])]
  apply dvd_sum
  intro i hi
  let j:=i+1
  have cap := mem_range.mp hi
  have small : j≤m := by dsimp [j]; omega
  rw [anti j (by omega)]
  by_cases jo : Odd j
  · rw [weight j (by omega) jo]
    let U := 2*m
    have same : ((U-j:ℕ):ℤ)≡ -(j:ℤ) [ZMOD (U:ℤ)] := by
      rw [Nat.cast_sub (by dsimp [U]; omega),Int.modEq_iff_dvd]
      exact ⟨-1,by ring⟩
    have x := ((same.pow u).sub (same.pow v)).symm.dvd
    rw [ue.neg_pow,ve.neg_pow] at x
    obtain ⟨a,ha⟩ := divisor.trans x
    obtain ⟨b,hb⟩ := entry j jo
    refine ⟨w j*b+c j*w j*a,?_⟩
    change c j*w j*((j:ℤ)^u-(j:ℤ)^v)+ -c j* -w j*(((U-j:ℕ):ℤ)^u-((U-j:ℕ):ℤ)^v)=_
    linear_combination w j*hb + (c j*w j)*ha
  · have e : Even j := Nat.not_odd_iff_even.mp jo
    simp [empty j e,show c (i+1)=0 from empty j e]

private theorem characters (j : ℕ) :
    (Even j → c4 j=0 ∧ c8 j=0) ∧
    ((j%8=1 ∨ j%8=7) → c4 j=c8 j) ∧
    (¬(j%8=1 ∨ j%8=7) → c4 j+c8 j=0) := by
  simp only [c4,c8,ZMod.χ₄_nat_eq_if_mod_four,ZMod.χ₈'_nat_eq_if_mod_eight,Nat.even_iff]
  split_ifs <;> omega

private theorem mirror_chars {j U : ℕ} (eight : 8∣U) (small : j≤U) :
    c4 (U-j)= -c4 j ∧ c8 (U-j)= -c8 j := by
  have z4 : (U:ZMod 4)=0 := by
    simpa using (ZMod.natCast_eq_natCast_iff U 0 4).mpr (Nat.modEq_zero_iff_dvd.mpr (dvd_trans (by decide : 4∣8) eight))
  have z8 : (U:ZMod 8)=0 := by
    simpa using (ZMod.natCast_eq_natCast_iff U 0 8).mpr (Nat.modEq_zero_iff_dvd.mpr eight)
  have f : ∀ x : ZMod 4,ZMod.χ₄ (-x)= -ZMod.χ₄ x := by decide
  have g : ∀ x : ZMod 8,ZMod.χ₈' (-x)= -ZMod.χ₈' x := by decide
  simp only [c4,c8,Nat.cast_sub small,z4,z8,zero_sub,f,g,and_self]

/-- The common conductor is U=2^(s+5). Every odd antisymmetric integer
weight gives the individual modulus 2^(s+3) and the paired modulus U.
No restriction is imposed on w at even indices. -/
theorem menu_bounds {s u v h : ℕ} (pos : 0<s) (ve : Even v) (step : u=v+2^s*h)
    (w : ℕ → ℤ) (weight : ∀ j<2^(s+5),Odd j → w (2^(s+5)-j)= -w j) :
    let U:=2^(s+5)
    (2:ℤ)^(s+3)∣menu U u v c4 w ∧ (2:ℤ)^(s+3)∣menu U u v c8 w ∧
      (2:ℤ)^(s+5)∣menu U u v c4 w+menu U u v c8 w := by
  let m:=2^(s+4)
  have UM : 2^(s+5)=2*m := by dsimp [m]; ring
  have positive : 0<m := by dsimp [m]; positivity
  have even : Even m := ⟨2^(s+3),by dsimp [m]; ring⟩
  have eight : 8∣2*m := ⟨2^(s+2),by dsimp [m]; ring⟩
  have ue : Even u := by
    obtain ⟨a,va⟩ := ve
    obtain ⟨k,sk⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    exact ⟨a+2^k*h,by rw [step,va,sk,pow_succ]; ring⟩
  have cap : (2:ℤ)^(s+3)∣((2*m:ℕ):ℤ) := ⟨4,by rw [←UM]; push_cast; ring⟩
  have full : (2:ℤ)^(s+5)∣((2*m:ℕ):ℤ) := by rw [←UM]; push_cast; rfl
  have basic (c : ℕ → ℤ) (j : ℕ) (odd : Odd j) :
      (2:ℤ)^(s+3)∣2*c j*((j:ℤ)^u-(j:ℤ)^v) := by
    obtain ⟨a,eq⟩ := odd_power_gap odd pos step
    exact ⟨c j*a,by rw [eq]; ring⟩
  have joint (j : ℕ) (_ : Odd j) :
      (2:ℤ)^(s+5)∣2*(c4 j+c8 j)*((j:ℤ)^u-(j:ℤ)^v) := by
    by_cases classes : j%8=1 ∨ j%8=7
    · obtain ⟨a,eq⟩ := signed_unit_power_gap classes pos step
      exact ⟨c4 j*a,by rw [←(characters j).2.1 classes,eq]; ring⟩
    · rw [(characters j).2.2 classes,mul_zero,zero_mul]; exact dvd_zero _
  dsimp only
  rw [UM] at weight ⊢
  have both := pair_menu (c:=fun j => c4 j+c8 j) positive even full ue ve
    (fun j e => by simp [(characters j).1 e])
    (fun j small => by obtain ⟨a,b⟩ := mirror_chars eight small; dsimp only; rw [a,b]; ring) weight joint
  simp only [menu,add_mul,sum_add_distrib] at both
  exact ⟨pair_menu positive even cap ue ve (fun j e => ((characters j).1 e).1)
      (fun _ small => (mirror_chars eight small).1) weight (basic c4),
    pair_menu positive even cap ue ve (fun j e => ((characters j).1 e).2)
      (fun _ small => (mirror_chars eight small).2) weight (basic c8),both⟩

end PrimeFactors.EvenMomentPairBounds
