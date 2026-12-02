import PrimeFactors.FixedDyadicBytePredictionLimit

/-! # Varying one prefix bit at a fixed signed sum byte

Translate the first factor by a multiple of L and the second one in
the opposite direction with slope c modulo 32. For W=16L and 32∣L
this preserves the product modulo 2W. -/

namespace PrimeFactors.DyadicPredictionOrbit

open NinthPrefixRefinement (raw)
open private PrimeFactors.FixedDyadicBytePredictionLimit.floor_congr from PrimeFactors.FixedDyadicBytePredictionLimit

private def neg32 (x : ℕ) := 32-x%32

private theorem neg_cast (x : ℕ) : ((neg32 x : ℕ) : ZMod 32)=-(x:ZMod 32) := by
  apply eq_neg_iff_add_eq_zero.mpr
  rw [←Nat.cast_add,ZMod.natCast_zmod_eq_zero_iff_dvd]
  apply Nat.dvd_of_mod_eq_zero
  dsimp [neg32]; omega

private theorem floor16 {x y : ℕ} (h : x≡y [MOD 32]) : x/16≡y/16 [MOD 2] :=
  PrimeFactors.FixedDyadicBytePredictionLimit.floor_congr h

private theorem mixed (j A B c : ℕ) (jo : Odd j) (slope : c=9 ∨ c=17 ∨ c=25) (e : Fin 2) :
    ∃ t : ℕ, ((A+j*t)/16+(B+j*neg32 (c*t))/16)%2=e.val := by
  have tab : ∀ a b : Fin 32, ∀ c∈([9,17,25] : List ℕ),∀ e : Fin 2,∃ k : Fin 6,
      ((a.val+k.val)/16+(b.val+neg32 (c*k.val))/16)%2=e.val := by decide +kernel
  obtain ⟨k,hit⟩:=tab ⟨A%32,Nat.mod_lt _ (by decide)⟩ ⟨B%32,Nat.mod_lt _ (by decide)⟩ c
    (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using slope) e
  let inv:=((j : ZMod 32)⁻¹).val
  have one : j*inv≡1 [MOD 32] := (ZMod.natCast_eq_natCast_iff ..).mp (by
    simp only [Nat.cast_mul,Nat.cast_one]
    exact ZMod.mul_val_inv (show j.Coprime (2^5) from jo.coprime_two_right.pow_right 5))
  let t:=inv*k.val
  have jt : j*t≡k.val [MOD 32] := by simpa only [t,Nat.mul_assoc,one_mul] using one.mul_right k.val
  have q : j*neg32 (c*t)≡neg32 (c*k.val) [MOD 32] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    have g: (j:ZMod 32)*(t:ZMod 32)=k.val := by
      simpa only [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff ..).mpr jt
    simp only [Nat.cast_mul,neg_cast]
    rw [←g]; ring
  exact ⟨t,Eq.trans ((floor16 ((Nat.mod_modEq A 32).symm.add jt)).add
    (floor16 ((Nat.mod_modEq B 32).symm.add q))) hit⟩

private theorem shift_prod {L p q c t : ℕ} (ll : 32∣L) (slope : q≡c*p [MOD 32]) :
    (p+L*t)*(q+L*neg32 (c*t))≡p*q [MOD 32*L] := by
  let u:=neg32 (c*t)
  have delta : t*q+p*u+L*(t*u)≡0 [MOD 32] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    have eq: (q:ZMod 32)=(c:ZMod 32)*p := by
      simpa only [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff ..).mpr slope
    simp only [u,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,neg_cast,eq,
      (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr ll,zero_mul,add_zero]
    ring
  have got:=(delta.mul_left' L).add_left (p*q)
  rw [Nat.mul_comm L 32,Nat.mul_zero,Nat.add_zero] at got
  convert got using 1; dsimp only [u]; ring

private theorem shift_sum {L p q c t : ℕ} (ll : 32∣L) (slope : c=9 ∨ c=17 ∨ c=25) :
    p+L*t+(q+L*neg32 (c*t))≡p+q [MOD 256] := by
  have align : 8∣t+neg32 (c*t) := by
    apply Nat.dvd_of_mod_eq_zero
    dsimp only [neg32]
    rcases slope with rfl|rfl|rfl <;> omega
  have d : 256∣L*(t+neg32 (c*t)):=Nat.mul_dvd_mul ll align
  have congr : L*(t+neg32 (c*t))≡0 [MOD 256] := Nat.modEq_zero_iff_dvd.mpr d
  convert congr.add_left (p+q) using 1; ring

/-- At each of the three slopes every requested parity occurs without
changing the product modulo 2W or the sum modulo 256. -/
theorem vary {L p q c j : ℕ} (lp : 0<L) (ll : 32∣L) (po : Odd p) (qo : Odd q)
    (jo : Odd j) (slope : c=9 ∨ c=17 ∨ c=25) (ratio : q≡c*p [MOD 32]) (b : Fin 2) :
    ∃ x y : ℕ, Odd x ∧ Odd y ∧ x*y≡p*q [MOD 2*(16*L)] ∧
      x+y≡p+q [MOD 256] ∧ raw (16*L) x y j=b.val := by
  let P:=j*(p*q)/(16*L)
  obtain ⟨t,hit⟩:=mixed j (j*p/L) (j*q/L) c jo slope ⟨(P+b.val)%2,Nat.mod_lt _ (by decide)⟩
  let u:=neg32 (c*t)
  let x:=p+L*t
  let y:=q+L*u
  have mod : x*y≡p*q [MOD 2*(16*L)] := by
    simpa only [←Nat.mul_assoc] using shift_prod (p:=p) (t:=t) ll ratio
  have evenL:Even L:=even_iff_two_dvd.mpr ((by decide : 2∣32).trans ll)
  refine ⟨x,y,po.add_even (evenL.mul_right t),qo.add_even (evenL.mul_right u),mod,shift_sum ll slope,?_⟩
  have quot (a k : ℕ) : j*(a+L*k)/(16*L)=(j*a/L+j*k)/16 := by
    rw [Nat.mul_comm 16 L,←Nat.div_div_eq_div_mul,show j*(a+L*k)=j*a+L*(j*k) by ring,
      Nat.add_mul_div_left _ _ lp]
  have pc:=PrimeFactors.FixedDyadicBytePredictionLimit.floor_congr (mod.mul_left j)
  change j*(x*y)/(16*L)%2=P%2 at pc
  change (j*(x*y)/(16*L)+j*(p+L*t)/(16*L)+j*(q+L*u)/(16*L))%2=b.val
  rw [quot,quot,Nat.add_assoc]
  change ((j*p/L+j*t)/16+(j*q/L+j*u)/16)%2=(P+b.val)%2 at hit
  have small:=b.isLt
  omega

end PrimeFactors.DyadicPredictionOrbit
