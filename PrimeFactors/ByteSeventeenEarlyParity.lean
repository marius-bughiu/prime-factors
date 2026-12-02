import PrimeFactors.FixedDyadicBytePredictionLimit

/-! # Six modular rows witnessing failure of every early coarse-grid singleton

On public byte 17, the even answer occurs with each of the four possible
signed bytes at every individual numerator below 16 on the width-256 grid.
The six rows lift to any fixed finer public product remainder. -/

namespace PrimeFactors.ByteSeventeenEarlyParity

open Finset AdaptiveByteFrequency AdaptiveByteReadings FixedDyadicBytePredictionLimit OneBitBytePrediction
open NinthPrefixRefinement (raw)
open private PrimeFactors.FixedDyadicBytePredictionLimit.raw_reduce
  PrimeFactors.FixedDyadicBytePredictionLimit.orient_reduce from PrimeFactors.FixedDyadicBytePredictionLimit
open private PrimeFactors.AdaptiveByteFrequency.odd from PrimeFactors.AdaptiveByteFrequency
open private PrimeFactors.AdaptiveByteReadings.value_congr from PrimeFactors.AdaptiveByteReadings

/-- The two rows for a label may coincide when one row already suffices. -/
private noncomputable def sample (i : Fin 4) (second : Bool) : ℕ×ℕ :=
  ![(1,17),if second then (107,115) else (19,203),
    if second then (37,125) else (5,157),(23,23)] i

private def label (i : Fin 4) : ℕ := ![18,34,162,210] i

private theorem six_rows : ∀ (j : Fin 16) (i : Fin 4), ∃ second : Bool,
    let z:=sample i second
    Odd z.1 ∧ Odd z.2 ∧ z.1<256 ∧ z.2<256 ∧ z.1*z.2%256=17 ∧
      TripledDyadicPrefix.oriented (z.1+z.2)=label i ∧ raw 256 z.1 z.2 j.val=0 := by
  -- Oddness as a modular check keeps the search finite.
  have t : ∀ (j : Fin 16) (i : Fin 4), ∃ b : Bool, let z:=sample i b
      z.1%2=1 ∧ z.2%2=1 ∧ z.1<256 ∧ z.2<256 ∧ z.1*z.2%256=17 ∧
        TripledDyadicPrefix.oriented (z.1+z.2)=label i ∧ raw 256 z.1 z.2 j.val=0 := by decide +kernel
  intro j i
  obtain ⟨b,h⟩:=t j i
  exact ⟨b,Nat.odd_iff.mpr h.1,Nat.odd_iff.mpr h.2.1,h.2.2⟩

private noncomputable abbrev project {h : ℕ} (depth : 8≤h) := ZMod.unitsMap (pow_dvd_pow 2 depth)

private theorem projected {h : ℕ} (depth : 8≤h) (a : U h) :
    (project depth a).val.val=a.val.val%256 := by
  change ((a.val.cast : ZMod 256)).val=a.val.val%256
  rw [ZMod.cast_eq_val,ZMod.val_natCast]

private theorem lift_row {h x y : ℕ} (depth : 8≤h) (r : U h) (cls : r.val.val%256=17)
    (oddX : Odd x) (oddY : Odd y) (smallX : x<256) (smallY : y<256) (prod : x*y%256=17) :
    ∃ a : U h, a.val.val%256=x ∧ (a⁻¹*r).val.val%256=y := by
  let u : U 8:=ZMod.unitOfCoprime x (oddX.coprime_two_right.pow_right 8)
  let v : U 8:=ZMod.unitOfCoprime y (oddY.coprime_two_right.pow_right 8)
  have valX : u.val.val=x := by
    simp only [u,ZMod.coe_unitOfCoprime,ZMod.val_natCast]
    exact Nat.mod_eq_of_lt smallX
  have valY : v.val.val=y := by
    simp only [v,ZMod.coe_unitOfCoprime,ZMod.val_natCast]
    exact Nat.mod_eq_of_lt smallY
  obtain ⟨a,ha⟩:=ZMod.unitsMap_surjective (pow_dvd_pow 2 depth) u
  change project depth a=u at ha
  have product : project depth r=u*v := by
    apply Units.ext
    apply ZMod.val_injective 256
    rw [projected,cls]
    simpa only [Units.val_mul,u,v,ZMod.coe_unitOfCoprime,←Nat.cast_mul,ZMod.val_natCast] using prod.symm
  refine ⟨a,by rw [←projected depth,ha,valX],?_⟩
  rw [←projected depth,map_mul,map_inv,ha,product,inv_mul_cancel_left,valY]

/-- At every width-256 numerator below 16, an even answer is compatible
with all four candidate bytes. This persists at any fixed finer product. -/
theorem even_compatible {h : ℕ} (depth : 8≤h) (r : U h) (cls : r.val.val%256=17)
    (j : Fin 16) {s : ℕ} (hs : s∈answers r.val.val) :
    ∃ a : U h, output r a=s ∧ bit r 256 j.val a=false := by
  have cong : r.val.val≡17 [MOD 256] := cls
  obtain ⟨i,hi,eq⟩:=mem_image.mp hs
  have one : s∈answers 17 := mem_image.mpr ⟨i,hi,(PrimeFactors.AdaptiveByteReadings.value_congr cong i).symm.trans eq⟩
  have table : ∀ y∈answers 17,∃ l : Fin 4,label l=y := by decide +kernel
  obtain ⟨l,rfl⟩:=table s one
  obtain ⟨b,xo,yo,sx,sy,prod,answer,reading⟩:=six_rows j l
  obtain ⟨a,first,second⟩:=lift_row depth r cls xo yo sx sy prod
  have reduced:=PrimeFactors.FixedDyadicBytePredictionLimit.raw_reduce (d:=8) (h:=8) (by decide) (by decide)
    (PrimeFactors.AdaptiveByteFrequency.odd (by omega : 5≤h) a)
    (PrimeFactors.AdaptiveByteFrequency.odd (by omega : 5≤h) (a⁻¹*r)) j.val
  change raw 256 (a.val.val%256) ((a⁻¹*r).val.val%256) j.val=raw 256 _ _ j.val at reduced
  rw [first,second,reading] at reduced
  refine ⟨a,?_,by unfold bit; rw [←reduced]; decide⟩
  apply Eq.trans _ answer
  apply PrimeFactors.FixedDyadicBytePredictionLimit.orient_reduce
  exact ((Nat.mod_modEq a.val.val 256).symm.add (Nat.mod_modEq (a⁻¹*r).val.val 256).symm).trans
    (show (a.val.val%256+(a⁻¹*r).val.val%256)≡(sample l b).1+(sample l b).2 [MOD 256] by rw [first,second])

/-- Even a site chosen after the public remainder cannot attain 50% on this
panel when its dyadic denominator divides 256 and its fraction is below 1/16. -/
theorem small_site_loss {h d j : ℕ} (depth : 8≤h) (r : U h) (cls : r.val.val%256=17)
    (small : d≤8) (early : 16*j<2^d) (g : Bool→ℕ) :
    score r (bit r (2^d) j) g<2*2^(h-3) := by
  let c:=2^(8-d)
  have scale : c*2^d=256 := by rw [←pow_add]; simp [Nat.sub_add_cancel small]
  have cp : 0<c := by dsimp [c]; positivity
  have bound:=Nat.mul_lt_mul_of_pos_left early cp
  rw [scale] at bound
  let k : Fin 16:=⟨c*j,by nlinarith only [bound]⟩
  have same (a : U h) : bit r (2^d) j a=bit r 256 k.val a := by
    unfold bit
    change decide (raw (2^d) _ _ j=1)=decide (raw 256 _ _ (c*j)=1)
    rw [←scale,NinthPrefixRefinement.scale _ _ _ _ _ cp]
  exact common_bit_loss depth r (by omega) _ false (fun s hs=>by
    obtain ⟨a,answer,even⟩:=even_compatible depth r cls k hs
    exact ⟨a,answer,(same a).trans even⟩) g

end PrimeFactors.ByteSeventeenEarlyParity
