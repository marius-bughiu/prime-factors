import PrimeFactors.DedekindBalancedLagAvoidance
import Mathlib.Combinatorics.HalesJewett

/-! An elementary existence proof for constant nonzero quadratic-character
runs, after Brauer. A finite monochromatic line supplies a progression.
The least quadratic nonresidue supplies the other sign. -/
namespace PrimeFactors.BalancedLagCharacterRuns

open Finset Combinatorics

/-- A bounded finite version sufficient here: every two-coloring contains
an entire positive arithmetic progression in a bound depending only on W. -/
private theorem bounded_progression (W : ℕ) :
    ∃ B, ∀ color : ℕ → Bool, ∃ a d, 0 < a ∧ 0 < d ∧ d ≤ B ∧
      ∀ i ≤ W, a+d*i ≤ B ∧ color (a+d*i) = color a := by
  classical
  obtain ⟨ι,fi,lines⟩ := Line.exists_mono_in_high_dimension (Fin (W+1)) Bool
  let bound := 1 + Fintype.card ι * (W+1)
  let value := fun v : ι → Fin (W+1) => 1 + ∑ j, (v j).val
  have cap (v : ι → Fin (W+1)) : value v ≤ bound := by
    apply Nat.add_le_add_left
    have := Finset.sum_le_sum (s:=univ) (fun (j : ι) _ => (v j).isLt.le)
    simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul] using this
  refine ⟨bound,?_⟩
  intro color
  obtain ⟨l,c,mono⟩ := lines (fun v => color (value v))
  let s := univ.filter (fun j => l.idxFun j = none)
  let a := value (l 0)
  have dp : 0 < s.card := card_pos.mpr ⟨l.proper.choose, mem_filter.mpr ⟨mem_univ _,l.proper.choose_spec⟩⟩
  have dl : s.card ≤ Fintype.card ι := (card_le_card (filter_subset _ _)).trans (by simp)
  have room : Fintype.card ι ≤ bound := by
    exact (Nat.le_mul_of_pos_right (Fintype.card ι) (show 0<W+1 by omega)).trans (Nat.le_add_left _ _)
  have eval (i : Fin (W+1)) : value (l i) = a + s.card*i.val := by
    have each (j : ι) : (l i j).val = (l 0 j).val + (if j ∈ s then i.val else 0) := by
      cases h : l.idxFun j with
      | none => simp [s, h, Line.coe_apply]
      | some v => simp [s, h, Line.coe_apply]
    dsimp only [a,value]
    simp_rw [each, sum_add_distrib]
    simp [Finset.sum_ite_mem, Nat.add_assoc]
  refine ⟨a,s.card,by dsimp only [a,value]; omega,dp,dl.trans room,?_⟩
  intro i hi
  let v : Fin (W+1) := ⟨i,by omega⟩
  change a+s.card*v.val ≤ bound ∧ _
  rw [←eval v]
  exact ⟨cap _, (show color (value (l v))=c from mono v).trans (mono 0).symm⟩

private noncomputable abbrev chi {p : ℕ} [Fact p.Prime] := quadraticChar (ZMod p)

private theorem constant_run (W : ℕ) :
    ∃ B, ∀ p > B, ∀ [Fact p.Prime], ∃ t : ZMod p,
      t ≠ 0 ∧ ∀ i ≤ W, chi (t+(i:ZMod p))=chi t := by
  classical
  obtain ⟨B,hB⟩ := bounded_progression W
  refine ⟨B,?_⟩
  intro p big inst
  let color := fun n : ℕ => decide (chi (n:ZMod p) = 1)
  obtain ⟨a,d,ap,dp,dl,run⟩ := hB color
  have nz {n : ℕ} (pos : 0<n) (small : n≤B) : (n:ZMod p)≠0 := fun h =>
    (Nat.not_dvd_of_pos_of_lt pos (small.trans_lt big)) ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h)
  have az := nz ap (by simpa using (run 0 (Nat.zero_le W)).1)
  have dz := nz dp dl
  let t := (a:ZMod p)/d
  have shapes (i : ℕ) : (d:ZMod p)*(t+i)=(a+d*i:ℕ) := by
    dsimp only [t]
    push_cast
    field_simp
    ring
  have tv : (d:ZMod p)*t=a := by simpa using shapes 0
  refine ⟨t,div_ne_zero az dz,?_⟩
  intro i hi
  have mem := run i hi
  have localSign : chi ((a+d*i:ℕ):ZMod p)=chi (a:ZMod p) := by
    have bz := nz (by omega : 0 < a+d*i) mem.1
    have same : (chi ((a+d*i:ℕ):ZMod p)=1) ↔ chi (a:ZMod p)=1 :=
      decide_eq_decide.mp mem.2
    rcases quadraticChar_dichotomy bz with plus|minus
    · exact plus.trans (same.mp plus).symm
    · rcases quadraticChar_dichotomy az with plus|minus'
      · have := same.mpr plus
        omega
      · exact minus.trans minus'.symm
  apply mul_left_cancel₀ (mt quadraticChar_eq_zero_iff.mp dz)
  rw [←map_mul,←map_mul,shapes,tv]
  exact localSign

private theorem both_signs (J : ℕ) :
    ∃ B, ∀ p > B, ∀ [Fact p.Prime], ∀ ε : ℤ, ε=1 ∨ ε = -1 →
      ∃ z : ZMod p, ∀ i < J, chi (z+(i:ZMod p))=ε := by
  classical
  let f := J.factorial
  have fp : 0 < f := Nat.factorial_pos _
  obtain ⟨B,hB⟩ := constant_run (f*J)
  refine ⟨max 2 B,?_⟩
  intro p big inst ε target
  obtain ⟨t,tz,run⟩ := hB p ((le_max_right ..).trans_lt big)
  obtain ⟨n,hn⟩ := quadraticChar_exists_neg_one (F:=ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; have := le_max_left 2 B; omega)
  have ex : ∃ n : ℕ, chi (n:ZMod p) = -1 :=
    ⟨n.val, by simpa only [ZMod.natCast_zmod_val] using hn⟩
  let u := Nat.find ex
  have uneg : chi (u:ZMod p) = -1 := Nat.find_spec ex
  have ul : u < p := (Nat.find_min' ex (show chi (n.val:ZMod p) = -1 by
    simpa only [ZMod.natCast_zmod_val] using hn)).trans_lt n.val_lt
  have uz : (u:ZMod p) ≠ 0 := by intro z; rw [z,quadraticChar_zero] at uneg; omega
  have prior (j : ℕ) (jp : 0 < j) (ju : j < u) : chi (j:ZMod p) = 1 := by
    have jz : (j:ZMod p)≠0 := fun h =>
      (Nat.not_dvd_of_pos_of_lt jp (ju.trans ul)) ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h)
    exact (quadraticChar_dichotomy jz).resolve_right (Nat.find_min ex ju)
  by_cases small : u ≤ f
  · by_cases eq : chi t = ε
    · exact ⟨t, fun i hi => (run i (hi.le.trans (Nat.le_mul_of_pos_left J fp))).trans eq⟩
    refine ⟨t/u,?_⟩
    intro i hi
    have norm : (u:ZMod p)*(t/u+i)=t+(u*i:ℕ) := by push_cast; field_simp; ring
    have same := run (u*i) (Nat.mul_le_mul small hi.le)
    have prod := congrArg chi norm
    rw [map_mul,uneg,same,neg_one_mul] at prod
    have td : chi t=1 ∨ chi t = -1 := quadraticChar_dichotomy tz
    rcases td with pos|neg <;> rcases target with plus|minus <;> omega
  · rcases target with rfl|rfl
    · refine ⟨1,fun i hi => ?_⟩
      have := prior (1+i) (by omega) ((by omega : 1+i≤J).trans_lt
        ((Nat.self_le_factorial J).trans_lt (by omega)))
      simpa only [Nat.cast_add,Nat.cast_one] using this
    refine ⟨1-(f:ZMod p)/u,?_⟩
    intro i hi
    let j := i+1
    have jp : 0 < j := Nat.succ_pos _
    have jJ : j ≤ J := hi
    have div : j ∣ f := Nat.dvd_factorial jp jJ
    have part : 0 < f/j := Nat.div_pos (Nat.le_of_dvd fp div) jp
    have fu : f < u := by omega
    have fit : f/j ≤ u := (Nat.div_le_self ..).trans fu.le
    have jr := prior j jp ((jJ.trans (Nat.self_le_factorial J)).trans_lt fu)
    have rr := prior (u-f/j) (by have := Nat.div_le_self f j;omega) (by omega)
    have cancel : (j:ZMod p)*(f/j:ℕ)=f := by rw [←Nat.cast_mul,Nat.mul_div_cancel' div]
    have norm : (u:ZMod p)*(1-(f:ZMod p)/u+i)=(j:ZMod p)*(u-f/j:ℕ) := by
      rw [Nat.cast_sub fit,mul_sub,cancel]
      dsimp only [j]
      push_cast
      field_simp
      ring
    have prod := congrArg chi norm
    rw [map_mul,map_mul,uneg,jr,rr] at prod
    omega

/-- At every prescribed length, all sufficiently large prime fields contain
a progression with any given nonzero step and any given nonzero quadratic sign. -/
theorem character_runs (J : ℕ) : DedekindBalancedLagAvoidance.CharacterRuns J := by
  classical
  obtain ⟨B,hB⟩ := both_signs J
  refine ⟨B,?_⟩
  intro p big pp step seed sunit yunit
  letI : Fact p.Prime := ⟨pp⟩
  have sz : (step:ZMod p)≠0 := fun h => sunit ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h)
  have yz : (seed:ZMod p)≠0 := fun h => yunit ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h)
  let ε := chi (seed:ZMod p)*chi (step:ZMod p)
  have signs : ε=1 ∨ ε = -1 := by
    rcases quadraticChar_dichotomy sz with s|s <;> rcases quadraticChar_dichotomy yz with y|y <;>
      norm_num [ε,s,y]
  obtain ⟨z,run⟩ := hB p big ε signs
  let a := (step:ZMod p)*z
  refine ⟨a.val,?_⟩
  intro i hi
  rw [←jacobiSym.legendreSym.to_jacobiSym,←jacobiSym.legendreSym.to_jacobiSym]
  change chi (((a.val+step*i:ℕ):ℤ):ZMod p) = chi ((seed:ℤ):ZMod p)
  push_cast
  rw [ZMod.natCast_zmod_val, show a+step*i=(step:ZMod p)*(z+i) by dsimp [a];ring,
    map_mul,run i hi]
  rcases quadraticChar_dichotomy sz with s|s <;> simp [ε,s]

/-- The common-coefficient prime-pair theorem is the sole remaining external
input for equal-width bounded-gap avoidance. -/
theorem balanced_of_prime_pairs {J : ℕ} (jp : 0<J) (cluster : DedekindBalancedLagAvoidance.PrimePairs J)
    (K : ℕ) :
    ∃ D > 0, ∀ T : ℕ, ∃ p q w : ℕ, T < p ∧ p.Prime ∧ q.Prime ∧
      p < q ∧ q-p ≤ D ∧ 2^w ≤ p ∧ q < 2^(w+1) ∧
      ∀ h ∈ Icc 1 (K*p), ∀ a : ZMod (p*q), ¬DedekindLagCounts.mixed (h:ZMod (p*q)) a :=
  DedekindBalancedLagAvoidance.balanced jp (character_runs J) cluster K

end PrimeFactors.BalancedLagCharacterRuns
