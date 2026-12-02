import PrimeFactors.DyadicFactorOrbitCount

/-! # Exact number of signed, unordered factor pairs at a fixed dyadic product

The four possible first endings are a, r/a and their negatives. A short
orbit consists of two endings and occurs precisely at a square root of r
or of −r. Counting these short orbits gives the extra binary query needed
when the public product is 1 or 7 modulo eight. -/

namespace PrimeFactors.DyadicSignedOrbitCount

open Finset
open scoped Classical

abbrev U (e : ℕ) := (ZMod (2^e))ˣ

noncomputable def orbit {e : ℕ} (r a : U e) : Finset (U e) := {a,r/a,-a,-(r/a)}
noncomputable def labels {e : ℕ} (r : U e) := univ.image (orbit r)

private theorem neg_mul_u {e : ℕ} (a b : U e) : (-a)*b = -(a*b) := by
  apply Units.ext
  simp

private theorem div_neg_u {e : ℕ} (a b : U e) : a/(-b) = -(a/b) := by
  apply (div_eq_iff_eq_mul).mpr
  apply Units.ext
  simpa only [Units.val_mul,Units.val_neg,neg_mul_neg] using
    congrArg (Units.val : U e → ZMod _) (div_mul_cancel a b).symm

private theorem no_fix {e : ℕ} (depth : 3≤e) (a : U e) : a ≠ -a := by
  have size := Nat.pow_le_pow_right (by decide : 0<2) depth
  intro eq
  have bad : (1 : U e) = -1 := calc
    1 = a*a⁻¹ := (mul_inv_cancel a).symm
    _ = (-a)*a⁻¹ := congrArg (·*a⁻¹) eq
    _ = -(a*a⁻¹) := neg_mul_u ..
    _ = -1 := by rw [mul_inv_cancel]
  have val := congrArg (Units.val : U e → ZMod _) bad
  change (1:ZMod (2^e)) = -1 at val
  have zero : ((2 : ℕ) : ZMod (2^e))=0 := by
    rw [Nat.cast_ofNat,show (2:ZMod (2^e))=1+1 by ring]
    nth_rw 1 [val]
    exact neg_add_cancel _
  have divides := (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp zero
  have := Nat.le_of_dvd (by decide : 0<2) divides
  omega

private theorem swap {e : ℕ} (r a : U e) : orbit r (r/a)=orbit r a := by
  ext x
  simp only [orbit,div_div_self',mem_insert,mem_singleton]
  tauto

private theorem reflect {e : ℕ} (r a : U e) : orbit r (-a)=orbit r a := by
  ext x
  simp only [orbit,div_neg_u,neg_neg,mem_insert,mem_singleton]
  tauto

theorem same_iff {e : ℕ} (r a x : U e) : orbit r x=orbit r a ↔ x∈orbit r a := by
  constructor
  · intro eq
    rw [←eq]; exact mem_insert_self ..
  · simp only [orbit,mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl|rfl)
    · rfl
    · exact swap ..
    · exact reflect ..
    · exact (reflect ..).trans (swap ..)

private theorem anti_iff {e : ℕ} (r a : U e) : a = -(r/a) ↔ a^2= -r := by
  rw [←neg_eq_iff_eq_neg,eq_div_iff_mul_eq',pow_two,neg_mul_u,neg_eq_iff_eq_neg]

private theorem size_and_weight {e : ℕ} (depth : 3≤e) (r a : U e) :
    let c := (orbit r a).card
    (c=2 ∨ c=4) ∧ (if c=2 then 1 else 0 : ℕ) =
      (if a^2=r then 1 else 0) + (if a^2= -r then 1 else 0) := by
  have fixed : a=r/a ↔ a^2=r := by rw [eq_div_iff_mul_eq',pow_two]
  have na := no_fix depth a
  have nb := no_fix depth (r/a)
  by_cases h : a=r/a
  · have c : (orbit r a).card=2 := by simp [orbit,←h,na]
    have neg : a^2 ≠ -r := by rw [fixed.mp h]; exact no_fix depth _
    simp [c,fixed.mp h,neg,no_fix depth r]
  by_cases h' : a= -(r/a)
  · have inv : r/a = -a := by simpa only [neg_neg] using congrArg Neg.neg h'.symm
    have c : (orbit r a).card=2 := by simp [orbit,inv,na,Ne.symm na,insert_comm]
    simp [c,not_congr fixed |>.mp h,(anti_iff r a).mp h',Ne.symm (no_fix depth r)]
  · have other : r/a ≠ -a := fun eq => h' (by rw [eq,neg_neg])
    have c : (orbit r a).card=4 := by simp [orbit,h,h',na,nb,other]
    simp [c,not_congr fixed |>.mp h,not_congr (anti_iff r a) |>.mp h']

private theorem mass {e : ℕ} (depth : 3≤e) (r : U e) :
    4*(labels r).card = Fintype.card (U e) +
      FactorOrbitGuessRanks.fixed r + FactorOrbitGuessRanks.fixed (-r) := by
  classical
  let cost (s : Finset (U e)) := 1 + (if s.card=2 then 1 else 0 : ℕ)
  have fiber {S : Finset (U e)} (mem : S∈labels r) :
      (univ.filter fun a => orbit r a=S)=S := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp mem
    ext a
    simp only [mem_filter,mem_univ,true_and,same_iff]
  have row {S : Finset (U e)} (mem : S∈labels r) :
      (∑ _a∈univ.filter (fun a => orbit r a=S),cost S) = 4 := by
    simp only [sum_const,nsmul_eq_mul,fiber mem]
    obtain ⟨a,_,rfl⟩ := mem_image.mp mem
    rcases (size_and_weight depth r a).1 with h|h <;> simp [cost,h]
  have grouped := sum_fiberwise_of_maps_to' (s:=univ) (t:=labels r)
    (fun a _ => mem_image.mpr ⟨a,mem_univ a,rfl⟩) cost
  have term (a : U e) : cost (orbit r a)=
      1+(if a^2=r then 1 else 0)+(if a^2= -r then 1 else 0) := by
    dsimp only [cost]
    rw [(size_and_weight depth r a).2]; omega
  rw [sum_congr rfl (fun S h => row h)] at grouped
  have roots (x : U e) : (∑ a : U e, if a^2=x then 1 else 0 : ℕ) =
      FactorOrbitGuessRanks.fixed x := by
    simp only [sum_boole,Nat.cast_id,FactorOrbitGuessRanks.fixed]
    apply congrArg Finset.card
    ext a
    simp only [mem_filter,mem_univ,true_and]
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,term,sum_add_distrib,card_univ,
    mul_one,roots,Nat.mul_comm 4] using grouped

private theorem fixed {e : ℕ} (depth : 3≤e) (r : U e) :
    FactorOrbitGuessRanks.fixed r = if r.val.val%8=1 then 4 else 0 := by
  by_cases large : 4≤e
  · exact DyadicFactorOrbitCount.fixed_count large r
  · obtain rfl : e=3 := by omega
    have squares : ∀ a : U 3, a^2=1 := by decide +kernel
    have low : ∀ x : U 3, x.val.val%8=1 ↔ x=1 := by decide +kernel
    rw [if_congr (low r) rfl rfl,FactorOrbitGuessRanks.fixed]
    by_cases h : r=1
    · simp [h,squares,ZMod.card_units_eq_totient]
      decide
    · simp [squares,Ne.symm h,h]

/-- Every fixed public product class has d/8 possible pairs up to swap
and common sign, with one extra pair precisely for r ≡ ±1 modulo eight. -/
theorem count {e : ℕ} (depth : 3≤e) (r : U e) :
    (labels r).card = 2^(e-3) + (if r.val.val%8=1 ∨ r.val.val%8=7 then 1 else 0) := by
  haveI : Fact (1<2^e) := ⟨by have := Nat.pow_le_pow_right (by decide : 0<2) depth; omega⟩
  haveI : NeZero r.val := ⟨r.ne_zero⟩
  have div : 8∣2^e := pow_dvd_pow 2 depth
  have low := Nat.mod_eq_zero_of_dvd div
  have v := r.val.val_lt
  have neg : (-r).val.val%8=1 ↔ r.val.val%8=7 := by
    rw [Units.val_neg,ZMod.val_neg_of_ne_zero]; omega
  have eq:=mass depth r
  rw [ZMod.card_units_eq_totient,Nat.totient_prime_pow Nat.prime_two (by omega),
    fixed depth r,fixed depth (-r),if_congr neg rfl rfl] at eq
  have power : (2:ℕ)^(e-1)=2^(e-3)*4 := by
    rw [show e-1=e-3+2 by omega,pow_add]; rfl
  simp only [power,Nat.reduceSub,mul_one] at eq
  split_ifs at * <;> omega

end PrimeFactors.DyadicSignedOrbitCount
