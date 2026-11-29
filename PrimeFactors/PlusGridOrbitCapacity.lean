import PrimeFactors.DyadicFactorOrbitCount
import PrimeFactors.QuarticLocalConditionalBits

/-! # The exact number of attainable states of a fixed-product residue pair

Unordered labels are the actual sets {a,u/a}. Simultaneous negation exchanges
the two common signs modulo four when u=1 modulo four, so choosing the
positive sign gives exactly one label per signed orbit. -/

namespace PrimeFactors.PlusGridOrbitCapacity

open Finset FactorOrbitGuessRanks
open scoped Classical
open private PrimeFactors.QuarticLocalConditionalBits.flip from PrimeFactors.QuarticLocalConditionalBits
open private PrimeFactors.DyadicFactorOrbitCount.double_card from PrimeFactors.DyadicFactorOrbitCount

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
private theorem partner_neg (u x : (ZMod m)ˣ) : u/(-x)=-(u/x) := by
  symm
  apply (eq_div_iff_mul_eq').mpr
  rw [neg_mul_neg,div_mul_cancel]

/-- Simultaneous negation on unordered fixed-product pairs. -/
noncomputable def negate (u : (ZMod m)ˣ) (a : Label u) : Label u := by
  classical
  refine ⟨a.val.image Neg.neg,?_⟩
  obtain ⟨x,hx⟩:=a.property
  refine ⟨-x,?_⟩
  rw [←hx]
  ext y
  simp [orbit,partner_neg]

omit [NeZero m] in
theorem negate_label (u : (ZMod m)ˣ) (a : (ZMod m)ˣ) :
    negate u (label u a)=label u (-a) := by
  classical
  apply Subtype.ext
  ext y
  simp [negate,label,orbit,partner_neg]

omit [NeZero m] in
theorem negate_negate (u : (ZMod m)ˣ) (a : Label u) : negate u (negate u a)=a := by
  obtain ⟨s,x,hx⟩:=a
  obtain rfl:=hx
  change negate u (negate u (label u x))=label u x
  rw [negate_label,negate_label,neg_neg]

/-- All unordered fixed-product pairs admitting their common orientation
1 modulo four. Every element is realized by its defining pair of units. -/
noncomputable def states (div : 4∣m) (u : (ZMod m)ˣ) : Finset (Label u) := by
  classical
  exact univ.filter (fun a => ∀ x∈a.val, ZMod.castHom div (ZMod 4) x.val=1)

private theorem mem_label (div : 4∣m) (u x : (ZMod m)ˣ) :
    label u x∈states div u ↔ ZMod.castHom div (ZMod 4) x.val=1 ∧
      ZMod.castHom div (ZMod 4) (u/x).val=1 := by
  classical
  simp [states,label,orbit]

/-- Exactly one of the two simultaneous orientations belongs to the state set. -/
theorem opposite (div : 4∣m) (u : (ZMod m)ˣ) (one : ZMod.castHom div (ZMod 4) u.val=1)
    (a : Label u) : negate u a∈states div u ↔ a∉states div u := by
  obtain ⟨s,x,hx⟩:=a
  obtain rfl:=hx
  change negate u (label u x)∈states div u ↔ label u x∉states div u
  rw [negate_label,mem_label,mem_label]
  have prod : x.val*(u/x).val=u.val := by rw [←Units.val_mul,mul_comm,div_mul_cancel]
  simpa only [partner_neg,Units.val_neg] using PrimeFactors.QuarticLocalConditionalBits.flip div one prod

private theorem split_orbits (div : 4∣m) (u : (ZMod m)ˣ) (one : ZMod.castHom div (ZMod 4) u.val=1)
    (T : Finset (Label u)) (stable : ∀ a∈T, negate u a∈T) :
    2*(T.filter (fun x => x∈states div u)).card=T.card := by
  classical
  let keep (x : Label u) := x∈states div u
  have bij : (T.filter keep).card=(T.filter fun x => ¬keep x).card := by
    refine card_bij' (fun x _ => negate u x) (fun x _ => negate u x) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨xt,ok⟩:=mem_filter.mp hx
      exact mem_filter.mpr ⟨stable x xt,fun hit => (opposite div u one x).mp hit ok⟩
    · intro x hx
      obtain ⟨xt,miss⟩:=mem_filter.mp hx
      exact mem_filter.mpr ⟨stable x xt,(opposite div u one x).mpr miss⟩
    · exact fun x _ => negate_negate u x
    · exact fun x _ => negate_negate u x
  have total:=filter_card_add_filter_neg_card_eq_card keep (s:=T)
  rw [←bij] at total
  change 2*(T.filter keep).card=_
  omega

private theorem half (div : 4∣m) (u : (ZMod m)ˣ) (one : ZMod.castHom div (ZMod 4) u.val=1) :
    2*(states div u).card=Fintype.card (Label u) := by
  classical
  have h := split_orbits div u one univ (fun x _ => mem_univ _)
  simpa using h

theorem divides (d : ℕ) : 4∣2^(d+3) := by
  refine ⟨2^(d+1),?_⟩
  simp [pow_succ]; ring

attribute [local irreducible] Fintype.card

set_option maxHeartbeats 600000 in
private theorem fixed_eight (u : (ZMod (2^(0+3)))ˣ) (one : u.val.val%8=1) :
    fixed u=4 := by
  change (ZMod 8)ˣ at u
  have uv : u.val.val<8 := u.val.val_lt
  have eq : u=1 := by
    apply Units.ext
    have cast : (u.val.val:ZMod 8)=1 := by rw [show u.val.val=1 by omega]; rfl
    simpa using cast
  subst u
  have small : ∀ x : (ZMod 8)ˣ, x^2=1 := by decide +kernel
  have uc : Fintype.card (ZMod 8)ˣ=4 := (ZMod.card_units_eq_totient 8).trans (by decide)
  have fixed : fixed (1:(ZMod 8)ˣ)=4 := by
    calc
      _ = (univ : Finset (ZMod 8)ˣ).card := by
        apply congrArg Finset.card
        ext a
        simp [FactorOrbitGuessRanks.fixed,small]
      _ = _ := card_univ.trans uc
  exact fixed

private theorem count_eight (u : (ZMod (2^(0+3)))ˣ) (one : u.val.val%8=1) :
    Fintype.card (Label u)=4 := by
  rw [←Nat.card_eq_fintype_card]
  have h:=PrimeFactors.DyadicFactorOrbitCount.double_card u
  rw [fixed_eight u one,ZMod.card_units_eq_totient] at h
  have uc : ((2:ℕ)^(0+3)).totient=4 := by decide
  exact (show ∀ n:ℕ, 2*n=4+4 → n=4 by omega) (Nat.card (Label u))
    (h.trans (congrArg (fun a : ℕ => a+4) uc))

private theorem reduction {d : ℕ} (u : (ZMod (2^(d+3)))ˣ) (one : u.val.val%8=1) :
    ZMod.castHom (divides d) (ZMod 4) u.val=1 := by
  conv_lhs => rw [←ZMod.natCast_zmod_val u.val,map_natCast]
  apply (ZMod.natCast_eq_natCast_iff u.val.val 1 4).mpr
  change u.val.val%4=1
  omega

/-- There are D+1 attainable sign-and-swap classes at L=8D. Both possible
product residues modulo sixteen that end in 1 modulo eight have this count. -/
theorem capacity (d : ℕ) (u : (ZMod (2^(d+3)))ˣ) (one : u.val.val%8=1) :
    (states (divides d) u).card=2^d+1 := by
  have h:=half (divides d) u (reduction u one)
  cases d with
  | zero => rw [count_eight u one] at h; omega
  | succ d =>
    have full:=DyadicFactorOrbitCount.orbit_count (k:=d+1+3) (by omega) u
    rw [if_pos one,show d+1+3-2=(d+1)+1 by omega,pow_succ _ (d+1)] at full
    rw [full] at h
    omega

attribute [local irreducible] Finset.card Finset.univ Finset.filter FactorOrbitGuessRanks.fixed

/-- Exactly two oriented labels have a repeated coordinate, at every width. -/
theorem diagonals (d : ℕ) (u : (ZMod (2^(d+3)))ˣ) (one : u.val.val%8=1) :
    ((states (divides d) u).filter (fun a => a.val.card=1)).card=2 := by
  classical
  let T:=(univ : Finset (Label u)).filter (fun a => a.val.card=1)
  have stable (x : Label u) (hx : x∈T) : negate u x∈T := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change (x.val.image Neg.neg).card=1
    rw [card_image_of_injective _ neg_injective]
    exact (mem_filter.mp hx).2
  have h:=split_orbits (divides d) u (reduction u one) T stable
  have count : T.card=4 := by
    have sx : T.card=fixed u := by
      apply Eq.trans _ (singleton_count u)
      apply congrArg Finset.card
      ext a
      simp [T]
    apply sx.trans
    cases d with
    | zero => exact fixed_eight u one
    | succ d => rw [DyadicFactorOrbitCount.fixed_count (by omega) u,if_pos one]
  have identify : T.filter (fun a => a∈states (divides d) u)=
      (states (divides d) u).filter (fun a => a.val.card=1) := by
    ext a
    simp [T,and_comm]
  rw [identify,count] at h
  omega

/-- A fixed-length binary encoding exists exactly from d+1 bits onward. -/
theorem encoding (d : ℕ) (u : (ZMod (2^(d+3)))ˣ) (one : u.val.val%8=1) (b : ℕ) :
    Nonempty ((states (divides d) u : Type) ↪ Fin (2^b)) ↔ d<b := by
  rw [Function.Embedding.nonempty_iff_card_le,Fintype.card_coe,Fintype.card_fin,capacity d u one]
  exact Nat.lt_iff_add_one_le.symm.trans (Nat.pow_lt_pow_iff_right (by decide : 1<2))

/-- The oriented square roots at width L≥16 are all in the same lane modulo
eight. The public product's fourth bit selects which lane this is. -/
theorem diagonal_lane {d x n : ℕ} (wide : 0<d) (oriented : x%4=1)
    (square : x^2 ≡ n [MOD 2^(d+3)]) :
    (x%8=1 ↔ n%16=1) ∧ (x%8=5 ↔ n%16=9) := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt wide)
  have sixteen : 16∣2^(k+1+3) := ⟨2^k,by simp [pow_succ]; ring⟩
  have eq := square.of_dvd sixteen
  change (x^2)%16=n%16 at eq
  rw [Nat.pow_mod] at eq
  have b:=Nat.mod_mod_of_dvd x (by decide : 8∣16)
  have f:=Nat.mod_mod_of_dvd x (by decide : 4∣16)
  have l:=Nat.mod_lt x (by decide : 0<16)
  interval_cases h : x%16 <;> norm_num at * <;> omega

open private PrimeFactors.DyadicClueMeanPopulation.sum_units from PrimeFactors.DyadicClueMeanPopulation

private theorem width8 (d : ℕ) : 2^(d+3)=8*2^d := by rw [pow_add]; ring

/-- Each odd residue c<8 supplies D possible first coordinates. -/
theorem first_coordinates (d c : ℕ) (cl : c<8) (odd : Odd c) :
    ((univ : Finset (ZMod (2^(d+3)))ˣ).filter (fun a => a.val.val%8=c)).card=2^d := by
  classical
  let f (j : ℕ) := if j%8=c then 1 else 0
  have h:=PrimeFactors.DyadicClueMeanPopulation.sum_units (d+2) f
  have oc:=Nat.odd_iff.mp odd
  let S:=(range (2^(d+3))).filter (fun j => j%8=c)
  have merge : (DyadicFactorClueGain.products (d+2)).filter (fun j => j%8=c)=S := by
    ext j
    simp only [DyadicFactorClueGain.products,S,mem_filter,mem_range]
    constructor
    · rintro ⟨⟨jl,_⟩,j8⟩; exact ⟨jl,j8⟩
    · rintro ⟨jl,j8⟩; exact ⟨⟨jl,by omega⟩,j8⟩
  simp only [f,sum_boole,Nat.cast_id,merge] at h
  apply h.trans
  calc
    S.card = (range (2^d)).card := by
      refine card_bij' (s:=S) (t:=range (2^d)) (fun j _ => j/8) (fun i _ => c+8*i) ?_ ?_ ?_ ?_
      · intro j hj
        have jl:=mem_range.mp (mem_filter.mp hj).1
        rw [width8] at jl
        exact mem_range.mpr (show j/8<2^d by omega)
      · intro i hi
        have il:=mem_range.mp hi
        exact mem_filter.mpr ⟨mem_range.mpr (show c+8*i<2^(d+3) by rw [width8]; omega),
          by simpa using Nat.mod_eq_of_lt cl⟩
      · intro j hj
        have eq:=(mem_filter.mp hj).2
        change c+8*(j/8)=j
        omega
      · intro i _
        change (c+8*i)/8=i
        omega
    _ = _ := card_range _


private theorem partners_mod {m : ℕ} [NeZero m] (u a : (ZMod m)ˣ) :
    a.val.val*(u/a).val.val ≡ u.val.val [MOD m] := by
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,←Units.val_mul]
  rw [mul_comm,div_mul_cancel]

private theorem same_eight {d : ℕ} (u a : (ZMod (2^(d+3)))ˣ) (one : u.val.val%8=1) :
    (u/a).val.val%8=a.val.val%8 := by
  have prod := (partners_mod u a).of_dvd (show 8∣2^(d+3) from ⟨_,width8 d⟩)
  have table : ∀ x y : Fin 8, (x.val*y.val)%8=1 → y.val=x.val := by decide +kernel
  apply table ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩
  exact (Nat.mul_mod _ _ _).symm.trans (Eq.trans prod one)

/-- The unordered oriented labels whose coordinates are both c modulo 8. -/
noncomputable def lane {d : ℕ} (u : (ZMod (2^(d+3)))ˣ) (c : ℕ) :=
  (univ : Finset (Label u)).filter (fun s => ∀ x∈s.val, x.val.val%8=c)

private theorem lane_label {d : ℕ} (u a : (ZMod (2^(d+3)))ˣ) (one : u.val.val%8=1) (c : ℕ) :
    label u a∈lane u c ↔ a.val.val%8=c := by
  simp [lane,label,orbit,same_eight u a one]

open private PrimeFactors.FactorOrbitGuessRanks.sizes PrimeFactors.FactorOrbitGuessRanks.singleton_iff
  from PrimeFactors.FactorOrbitGuessRanks

set_option maxHeartbeats 800000 in
private theorem lane_mass {d : ℕ} (u : (ZMod (2^(d+3)))ˣ) (one : u.val.val%8=1)
    (c : ℕ) (cl : c<8) (co : Odd c) :
    2*(lane u c).card=2^d+((lane u c).filter (fun a => a.val.card=1)).card := by
  let S:=lane u c
  let f (x : Label u) := if x∈S then 1 else 0
  have h:=FactorOrbitGuessRanks.by_orbit u f
  have left : (∑ a : (ZMod (2^(d+3)))ˣ, f (label u a))=2^d := by
    simp only [f,S,lane_label u _ one,sum_boole,Nat.cast_id]
    exact first_coordinates d c cl co
  have right : (∑ s:Label u,s.val.card*f s)=∑ s∈S,s.val.card := by
    simp only [f,mul_ite,mul_one,mul_zero,←sum_filter]
    simp
  have mass : 2^d=∑ s∈S,s.val.card := by
    apply (left.symm.trans h).trans
    apply Eq.trans _ right
    apply sum_congr _ (fun _ _ => rfl)
    ext
    simp
  have each (a : Label u) : a.val.card+(if a.val.card=1 then 1 else 0)=2 := by
    rcases PrimeFactors.FactorOrbitGuessRanks.sizes u a with h|h <;> simp [h]
  have total:=sum_congr (rfl : S=S) (fun a _ => each a)
  simp only [sum_add_distrib,←mass,sum_boole,sum_const,nsmul_eq_mul,Nat.cast_id] at total
  apply (Nat.mul_comm 2 S.card).trans
  apply total.symm.trans
  apply congrArg (2^d+·)
  apply congrArg Finset.card
  ext a
  simp [S]

private theorem state_label {d : ℕ} (u a : (ZMod (2^(d+3)))ˣ) (one : u.val.val%8=1) :
    label u a∈states (divides d) u ↔ a.val.val%4=1 := by
  have cls (w : (ZMod (2^(d+3)))ˣ) : ZMod.castHom (divides d) (ZMod 4) w.val=1 ↔ w.val.val%4=1 := by
    conv_lhs => rw [←ZMod.natCast_zmod_val w.val,map_natCast]
    exact ZMod.natCast_eq_natCast_iff w.val.val 1 4
  have eq:=same_eight u a one
  rw [mem_label,cls,cls]
  omega

/-- Once L≥16, the lane containing the two diagonals has D/2+1 classes
and the other has D/2. The extra class moves when the public product's
fourth bit changes. -/
theorem lane_count {d : ℕ} (hd : 0<d) (u : (ZMod (2^(d+3)))ˣ) (one : u.val.val%8=1)
    (c : ℕ) (allowed : c=1 ∨ c=5) :
    (lane u c).card=2^d/2+(if u.val.val%16=c^2%16 then 1 else 0) := by
  have filtered : (lane u c).filter (fun s => s.val.card=1) =
      if u.val.val%16=c^2%16 then (states (divides d) u).filter (fun s => s.val.card=1) else ∅ := by
    ext s
    obtain ⟨_,x,hx⟩:=s
    obtain rfl:=hx
    change (label u x)∈_ ↔ (label u x)∈_
    by_cases diag : (label u x).val.card=1
    · have square: x^2=u := (PrimeFactors.FactorOrbitGuessRanks.singleton_iff u x).mp diag
      have sq : x.val.val^2 ≡ u.val.val [MOD 2^(d+3)] := by
        apply (ZMod.natCast_eq_natCast_iff ..).mp
        rw [Nat.cast_pow,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,←Units.val_pow_eq_pow_val,square]
      split_ifs with good
      · simp only [mem_filter,diag,and_true,lane_label u x one,state_label u x one]
        constructor
        · intro hit; rcases allowed with rfl|rfl <;> omega
        · intro oriented
          have h:=diagonal_lane hd oriented sq
          rcases allowed with rfl|rfl
          · exact h.1.mpr good
          · exact h.2.mpr good
      · simp only [mem_filter,diag,and_true,lane_label u x one,not_mem_empty,iff_false]
        intro hit
        have oriented : x.val.val%4=1 := by rcases allowed with rfl|rfl <;> omega
        have h:=diagonal_lane hd oriented sq
        rcases allowed with rfl|rfl
        · exact good (h.1.mp hit)
        · exact good (h.2.mp hit)
    · split_ifs <;> simp [diag]
  have cl : c<8 := by rcases allowed with rfl|rfl <;> decide
  have co : Odd c := by rcases allowed with rfl|rfl <;> decide
  have mass:=lane_mass u one c cl co
  rw [filtered] at mass
  have evenD : 2∣2^d := dvd_pow_self 2 (by omega)
  by_cases matchLane : u.val.val%16=c^2%16
  · rw [if_pos matchLane,diagonals d u one] at mass
    rw [if_pos matchLane]; omega
  · rw [if_neg matchLane,card_empty] at mass
    rw [if_neg matchLane]; omega

end PrimeFactors.PlusGridOrbitCapacity
