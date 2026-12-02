import PrimeFactors.DyadicPredictionOrbit

/-! # Every product class obstructs a single fine-grid numerator

At a reduced denominator of at least 512, three of the four possible
signed bytes occur with both return values of the prefix parity. -/

namespace PrimeFactors.LargeDyadicBytePredictionLimit

open Finset AdaptiveByteFrequency AdaptiveByteReadings OneBitBytePrediction FixedDyadicBytePredictionLimit
open NinthPrefixRefinement (raw)
open private PrimeFactors.AdaptiveByteFrequency.odd PrimeFactors.AdaptiveByteFrequency.same_product
  from PrimeFactors.AdaptiveByteFrequency
open private PrimeFactors.AdaptiveByteReadings.next_congr from PrimeFactors.AdaptiveByteReadings
open private PrimeFactors.FixedDyadicBytePredictionLimit.orient_reduce from PrimeFactors.FixedDyadicBytePredictionLimit

/-- Only one transcript may have factor slope 1 modulo 32. -/
noncomputable def exceptional (n : ℕ) : Fin 4 :=
  if n%32=1 then 0 else if n%32=9 then 2 else if n%32=17 then 1 else 3

private theorem sloped {n p q : ℕ} (one : n%8=1) (prod : p*q≡n [MOD 32])
    (other : transcript p q≠(exceptional n).val) :
    ∃ c : ℕ,(c=9 ∨ c=17 ∨ c=25) ∧ q≡c*p [MOD 32] := by
  have tab : ∀ a b : Fin 32,(a.val*b.val)%8=1 →
      transcript a.val b.val≠(exceptional (a.val*b.val)).val →
      ∃ c∈([9,17,25] : List ℕ), b.val≡c*a.val [MOD 32] := by decide +kernel
  have gate : (p*q)%8=1 := Eq.trans (prod.of_dvd (by decide : 8∣32)) one
  have od:=Nat.odd_mul.mp (Nat.odd_iff.mpr (show (p*q)%2=1 by omega))
  have col (j : ℕ) : raw 32 p q j=raw 32 (p%32) (q%32) j :=
    DyadicParityLaneCollapse.reduce_factors (by decide) (by decide) od.1 od.2 j
  have pr : p*q≡(p%32)*(q%32) [MOD 32] := Nat.mul_mod p q 32
  have tr : transcript p q=transcript (p%32) (q%32) := by
    simp only [transcript,col,PrimeFactors.AdaptiveByteReadings.next_congr pr]
  have exc : exceptional n=exceptional ((p%32)*(q%32)) := by
    unfold exceptional; rw [show n%32=(p%32*(q%32))%32 from prod.symm.trans pr]
  rw [tr,exc] at other
  obtain ⟨c,cs,ok⟩:=tab ⟨_,Nat.mod_lt p (by decide)⟩ ⟨_,Nat.mod_lt q (by decide)⟩
    (Eq.trans (pr.of_dvd (by decide : 8∣32)).symm gate) other
  exact ⟨c,by simpa only [List.mem_cons,List.not_mem_nil,or_false] using cs,
    (Nat.mod_modEq q 32).symm.trans (ok.trans ((Nat.mod_modEq p 32).mul_left c))⟩

private theorem raw_classes {d p q x y : ℕ} (dp : 0<d) (po : Odd p) (qo : Odd q)
    (xo : Odd x) (yo : Odd y) (px : p≡x [MOD 2^d]) (qy : q≡y [MOD 2^d]) (j : ℕ) :
    raw (2^d) p q j=raw (2^d) x y j := by
  have pos : 0<2^d := by positivity
  have evenW : 2∣2^d:=dvd_pow_self 2 dp.ne'
  have a:=DyadicParityLaneCollapse.reduce_factors pos evenW po qo j
  have b:=DyadicParityLaneCollapse.reduce_factors pos evenW xo yo j
  rw [show p%2^d=x%2^d from px,show q%2^d=y%2^d from qy] at a
  exact a.trans b.symm

/-- For any supplied product class, any of its three nonexceptional
transcripts has examples returning either parity, at every odd numerator. -/
theorem both_bits {d h j : ℕ} (large : 9≤d) (dh : d≤h) (jo : Odd j) (r a : U h)
    (gate : r.val.val%8=1) (other : code r a≠(exceptional r.val.val).val) (b : Fin 2) :
    ∃ A : U h,output r A=output r a ∧ raw (2^d) A.val.val (A⁻¹*r).val.val j=b.val := by
  let L:=2^(d-4)
  have wp : 2^d=16*L := by
    change 2^d=2^4*2^(d-4)
    rw [←pow_add,show 4+(d-4)=d by omega]
  have ll : 32∣L:=pow_dvd_pow 2 (show 5≤d-4 by omega)
  let p:=a.val.val
  let q:=(a⁻¹*r).val.val
  have old := PrimeFactors.AdaptiveByteFrequency.same_product r a
  have c32 : 32∣2^h := pow_dvd_pow 2 (show 5≤h by omega)
  obtain ⟨c,cs,ratio⟩:=sloped (p:=p) (q:=q) gate (old.of_dvd c32) other
  have unitOdd (u : U h) : Odd u.val.val := PrimeFactors.AdaptiveByteFrequency.odd (by omega) _
  obtain ⟨x,y,xo,yo,prod,sum,parity⟩:=DyadicPredictionOrbit.vary (L:=L) (by dsimp [L]; positivity)
    ll (unitOdd a) (unitOdd (a⁻¹*r)) jo cs ratio b
  rw [←wp] at prod parity
  let A:=ZMod.unitOfCoprime x (show x.Coprime (2^h) from xo.coprime_two_right.pow_right h)
  have div : 2^d∣2^h:=pow_dvd_pow 2 dh
  have ax : A.val.val≡x [MOD 2^d] := by
    change (((x:ZMod (2^h)).val))≡x [MOD 2^d]
    rw [ZMod.val_natCast]; exact (Nat.mod_modEq _ _).of_dvd div
  have prod' : x*y≡r.val.val [MOD 2^d] :=
    (prod.of_dvd (dvd_mul_left _ _)).trans (old.of_dvd div)
  have actual:= (PrimeFactors.AdaptiveByteFrequency.same_product r A).of_dvd div
  have ay : (A⁻¹*r).val.val≡y [MOD 2^d] :=
    Nat.ModEq.cancel_left_of_coprime (xo.coprime_two_right.pow_right d).symm
      (((ax.symm.mul_right _).trans actual).trans prod'.symm)
  have small : 256∣2^d:=pow_dvd_pow 2 (show 8≤d by omega)
  refine ⟨A,?_,(raw_classes (by omega) (unitOdd A) (unitOdd (A⁻¹*r)) xo yo ax ay j).trans parity⟩
  apply PrimeFactors.FixedDyadicBytePredictionLimit.orient_reduce
  exact ((ax.add ay).of_dvd small).trans sum

/-- Even a site chosen from the supplied product class falls strictly
below half, if the chosen reduced denominator is at least 512. -/
theorem large_site_loss {d h j : ℕ} (large : 9≤d) (dh : d≤h) (jo : Odd j)
    (r : U h) (gate : r.val.val%8=1) (g : Bool → ℕ) :
    score r (bit r (2^d) j) g<2*2^(h-3) := by
  let e:=exceptional r.val.val
  have cnt:=transcript_count (by omega : 5≤h) r gate e
  have pos:=card_pos.mp (show 0<(univ.filter (fun a : U h=>code r a=e.val)).card by rw [cnt]; positivity)
  obtain ⟨base,hb⟩:=pos
  have be:code r base=e.val := (mem_filter.mp hb).2
  let target:=bit r (2^d) j base
  apply common_bit_loss (by omega) r gate _ target _ g
  intro s hs
  have cnt':=(output_count (by omega : 8≤h) r gate s)
  rw [if_pos hs] at cnt'
  have has:=card_pos.mp (show 0<(univ.filter fun a : U h=>output r a=s).card by rw [cnt']; positivity)
  obtain ⟨a,ha⟩:=has
  have label : output r a=s := (mem_filter.mp ha).2
  by_cases same : code r a=e.val
  · refine ⟨base,?_,rfl⟩
    rw [←label,decode_output (by omega) r base gate,decode_output (by omega) r a gate,be,same]
  · let b : Fin 2:=if target then 1 else 0
    obtain ⟨A,o,v⟩:=both_bits large dh jo r a gate same b
    refine ⟨A,o.trans label,?_⟩
    unfold bit
    rw [v]
    dsimp [b]
    cases target <;> decide

end PrimeFactors.LargeDyadicBytePredictionLimit
