import PrimeFactors.FermatPassPopulation
import PrimeFactors.FermatPassSumLanes

/-! Distinct integer arguments can give identical public Fermat powers even
when none of the tested arguments is itself a passing base. -/

namespace PrimeFactors.FermatPowerCollisionMenu

open Finset

/-- One modular exponentiation per integer argument tests the entire
quadratic-size menu of numerator and denominator pairs by repeated outputs. -/
theorem collision_iff {n H : ℕ} :
    (∃ a b : ℕ, 0<b ∧ b<a ∧ a≤H ∧ a^(n-1) ≡ b^(n-1) [MOD n]) ↔
      ((Icc 1 H).image (fun j => j^(n-1)%n)).card < H := by
  let S := Icc 1 H
  let f (j : ℕ) := j^(n-1)%n
  have size : S.card=H := by simp [S,Nat.card_Icc]
  change _ ↔ (S.image f).card < H
  constructor
  · rintro ⟨a,b,bp,ba,au,eq⟩
    by_contra! h
    have inj := injOn_of_card_image_eq (le_antisymm (card_image_le (s:=S) (f:=f)) (size ▸ h))
    exact ba.ne' (inj (mem_Icc.mpr ⟨by omega,au⟩) (mem_Icc.mpr ⟨bp,by omega⟩) eq)
  · intro h
    obtain ⟨a,ha,b,hb,ab,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s:=S) (t:=S.image f) (f:=f) (size.symm ▸ h) (fun j hj => mem_image_of_mem f hj)
    obtain ⟨al,au⟩ := mem_Icc.mp ha
    obtain ⟨bl,bu⟩ := mem_Icc.mp hb
    rcases lt_or_gt_of_ne ab with h|h
    · exact ⟨b,a,al,h,bu,eq.symm⟩
    · exact ⟨a,b,bl,h,au,eq⟩

noncomputable def outputs (n : ℕ) [NeZero n] : Finset (ZMod n)ˣ :=
  univ.image (fun u : (ZMod n)ˣ => u^(n-1))

/-- Every power value has precisely g² preimages in the group of units. -/
theorem image_times_kernel {p q : ℕ} [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime)
    (ne : p ≠ q) :
    (outputs (p*q)).card * ((p-1).gcd (q-1))^2 = (p-1)*(q-1) := by
  classical
  let f := powMonoidHom (α:=(ZMod (p*q))ˣ) (p*q-1)
  let S := outputs (p*q)
  have fiber (u : (ZMod (p*q))ˣ) (hu : u ∈ S) :
      (univ.filter fun a => f a=u).card = ((p-1).gcd (q-1))^2 := by
    obtain ⟨x,_,eq⟩ := mem_image.mp hu
    have same := MonoidHom.card_fiber_eq_of_mem_range f (x:=u) (y:=1) ⟨x,eq⟩ ⟨1,map_one f⟩
    exact same.trans (FermatPassPopulation.pass_count hp hq ne)
  have maps : Set.MapsTo f (univ : Finset (ZMod (p*q))ˣ) S := by
    intro x _
    exact mem_image_of_mem _ (mem_univ x)
  have counts := card_eq_sum_card_fiberwise maps
  rw [card_univ,SingleBaseRepeat.unit_count hp hq ne] at counts
  rw [sum_congr rfl fiber,sum_const,nsmul_eq_mul] at counts
  exact counts.symm

/-- A short interval with more arguments than possible outputs contains a
pair of equal powers. The sufficient size depends on the unknown factors. -/
theorem short_collision {p q H : ℕ} [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime)
    (lt : p<q) (below : H<p)
    (size : (p-1)*(q-1) < H*((p-1).gcd (q-1))^2) :
    ∃ a b : ℕ, 0<b ∧ b<a ∧ a≤H ∧ a^(p*q-1) ≡ b^(p*q-1) [MOD p*q] := by
  classical
  let S := outputs (p*q)
  have room : S.card < H := Nat.lt_of_mul_lt_mul_right
    ((image_times_kernel hp hq lt.ne).trans_lt size)
  have cop {j : ℕ} (hj : j ∈ Icc 1 H) : j.Coprime (p*q) := by
    obtain ⟨jp,ju⟩ := mem_Icc.mp hj
    exact Nat.Coprime.mul_right
      ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt jp (by omega))).symm)
      ((hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt jp (by omega))).symm)
  let pick (j : ℕ) : (ZMod (p*q))ˣ :=
    if h : j ∈ Icc 1 H then ZMod.unitOfCoprime j (cop h) else 1
  obtain ⟨a,ha,b,hb,ab,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s:=Icc 1 H) (t:=S) (f:=fun j => (pick j)^(p*q-1))
    (by simpa [Nat.card_Icc] using room) (fun j _ => mem_image_of_mem _ (mem_univ (pick j)))
  have val := congrArg Units.val eq
  simp only [Units.val_pow_eq_pow_val,pick,dif_pos ha,dif_pos hb,ZMod.coe_unitOfCoprime] at val
  have modEq : a^(p*q-1) ≡ b^(p*q-1) [MOD p*q] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa only [Nat.cast_pow] using val
  obtain ⟨al,au⟩ := mem_Icc.mp ha
  obtain ⟨bl,bu⟩ := mem_Icc.mp hb
  rcases lt_or_gt_of_ne ab with h|h
  · exact ⟨b,a,al,h,bu,modEq.symm⟩
  · exact ⟨a,b,bl,h,au,modEq⟩

/-- The observed unit is 5/3 modulo the selected product. The common output
of 3 and 5 differs from one, as do the other small integer-base outputs. -/
theorem example_powers :
    (3:ZMod 636679)*212228=5 ∧
    (∀ a : Fin 7, (((a.val+2:ℕ):ZMod 636679)^636678)≠1) ∧
    (3:ZMod 636679)^636678=525220 ∧ (5:ZMod 636679)^636678=525220 ∧
    (212228:ZMod 636679)^636678=1 ∧
    (212228:ZMod 636679)^(636678/3)=504125 ∧
    (212228:ZMod 636679)^(636678/7)=288968 ∧
    Nat.gcd (504125-1) 636679=1 ∧ Nat.gcd (288968-1) 636679=1 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · intro a
    fin_cases a <;> reduce_mod_char <;> decide +kernel
  all_goals norm_num1; reduce_mod_char

/-- Knowing that the two factors have ten bits selects the unique sum, using
only the given product and the observed modular powers. -/
theorem example_sum {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (prod : p*q=636679) (low : 1024≤p+q) (high : p+q<2048) : p+q=1640 := by
  have unit : Nat.Coprime 212228 (p*q) := by rw [prod]; decide +kernel
  let u := ZMod.unitOfCoprime 212228 unit
  have same (e : ℕ) : u^e=1 ↔ (212228:ZMod 636679)^e=1 := by
    rw [Units.ext_iff]
    simp only [Units.val_pow_eq_pow_val,Units.val_one,u,ZMod.coe_unitOfCoprime,Nat.cast_ofNat]
    rw [prod]
  obtain ⟨_,_,_,_,pass,three,seven,_,_⟩ := example_powers
  have E : p*q-1=636678 := by rw [prod]
  have ok : u^(p*q-1)=1 := by rw [E,same]; exact pass
  have a := FermatPassSumLanes.sum_lane (r:=3) (k:=2) hp hq ne u (by decide)
    (by rw [E]; decide) ok (by rw [E,ne_eq,same,three]; decide +kernel)
  have b := FermatPassSumLanes.sum_lane (r:=7) (k:=1) hp hq ne u (by decide)
    (by rw [E]; decide) ok (by rw [E,ne_eq,same,seven]; decide +kernel)
  have both := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime ((3^2)^2) ((7^1)^2))).mp ⟨a,b⟩
  rw [prod] at both
  change (p+q)%3969 = 1640 at both
  rwa [Nat.mod_eq_of_lt (by omega)] at both

end PrimeFactors.FermatPowerCollisionMenu
