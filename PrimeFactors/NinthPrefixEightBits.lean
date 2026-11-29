import PrimeFactors.NinthPrefixSevenBits

/-! # One extra short prefix for the oriented sum modulo 256

Once seven bits are supplied, four floor parities at denominator 128
select the last bit of the difference between the oriented sum and the
product. Three of the four already occur in the first-ninth menu. -/

namespace PrimeFactors.NinthPrefixEightBits

open NinthPrefixRefinement JacobiEighthParity
open private PrimeFactors.TripledDyadicPrefix.signed PrimeFactors.TripledDyadicPrefix.residual from PrimeFactors.TripledDyadicPrefix
open private PrimeFactors.NinthPrefixRefinement.narrow from PrimeFactors.NinthPrefixRefinement

private def signed (s : ℕ) : ℤ := PrimeFactors.TripledDyadicPrefix.signed s
private def difference (p q : ℕ) : ℕ := ((signed (p+q)-(p*q:ℕ))%256).toNat

def four (p q : ℕ) : ℕ := raw 128 p q 1+2*raw 128 p q 2+4*raw 128 p q 5+8*raw 128 p q 10

/-- Bit `w` in each mask denotes an attained four-reading word whose high
residual bit is one. A kernel-checked table below verifies every row. -/
private def mask : ℕ → ℕ → ℕ
  | 1, 81 => 12424
  | 9, 1 => 1092
  | 9, 113 => 32801
  | 17, 17 => 4672
  | 17, 65 => 8624
  | 25, 1 => 112
  | 25, 113 => 43392
  | 33, 81 => 154
  | 41, 1 => 22016
  | 41, 49 => 43264
  | 49, 17 => 8451
  | 49, 65 => 39552
  | 57, 1 => 786
  | 57, 49 => 904
  | 65, 81 => 8716
  | 73, 1 => 18624
  | 73, 113 => 52256
  | 81, 17 => 8324
  | 81, 65 => 8298
  | 89, 1 => 106
  | 89, 113 => 53320
  | 97, 81 => 14
  | 105, 1 => 3584
  | 105, 49 => 3584
  | 113, 17 => 8226
  | 113, 65 => 57476
  | 121, 1 => 8736
  | 121, 49 => 8896
  | _, _ => 0

private def liftValue (n z w : ℕ) := z+128*(mask n z/2^w%2)

private theorem table : ∀ a : Fin 128,∀ i : Fin 16,
    let b:=a.val%8+8*i.val
    let n:=a.val*b
    n%8=1 → difference a.val b=liftValue (n%128) (difference a.val b%128) (four a.val b) := by decide +kernel

private theorem certificate {p q : ℕ} (one : (p*q)%8=1) :
    difference p q=liftValue ((p*q)%128) (difference p q%128) (four p q) := by
  let a : Fin 128 := ⟨p%128,Nat.mod_lt _ (by decide)⟩
  let b:=q%128
  let i : Fin 16 := ⟨b/8,by dsimp [b]; omega⟩
  have low_table : ∀ x y : Fin 8, (x.val*y.val)%8=1 → x.val=y.val := by decide +kernel
  have same:=low_table ⟨_,Nat.mod_lt p (by decide)⟩ ⟨_,Nat.mod_lt q (by decide)⟩ ((Nat.mul_mod ..).symm.trans one)
  have rev : a.val%8+8*i.val=b := by dsimp [a,b,i]; dsimp only at same; omega
  have prod : (p*q)%128=(a.val*b)%128 := Nat.mul_mod ..
  have ok : (a.val*b)%8=1 := by omega
  have res:=PrimeFactors.TripledDyadicPrefix.residual p q one
  have loc:=PrimeFactors.TripledDyadicPrefix.residual a.val b ok
  dsimp only [a,b] at loc
  simp only [Nat.mod_mod_of_dvd _ (by decide : 64∣128)] at loc
  have delta : difference p q=difference a.val b := congrArg Int.toNat (res.trans loc.symm)
  obtain ⟨po,qo⟩:=Nat.odd_mul.mp (Nat.odd_iff.mpr (show (p*q)%2=1 by omega))
  have term (j : ℕ) : raw 128 p q j=raw 128 a.val b j :=
    DyadicParityLaneCollapse.reduce_factors (by decide) (by decide) po qo j
  have data : four p q=four a.val b := by simp only [four,term]
  have h:=table a i
  dsimp only at h
  rw [rev] at h
  rw [delta,prod,data]
  exact h ok

private theorem lower (s : ℕ) : (signed s%128).toNat=DyadicPrefixSignedSum.oriented s := by
  simp only [signed,PrimeFactors.TripledDyadicPrefix.signed,DyadicPrefixSignedSum.oriented]
  split_ifs <;> omega

/-- The seven-bit signed sum, eight public product bits and four prefix
parities determine the eighth signed-sum bit on all eligible modular pairs. -/
theorem from_seven {p q a b : ℕ} (one : (p*q)%8=1) (prod : p*q≡a*b [MOD 256])
    (seven : DyadicPrefixSignedSum.oriented (p+q)=DyadicPrefixSignedSum.oriented (a+b))
    (data : four p q=four a b) : TripledDyadicPrefix.oriented (p+q)=TripledDyadicPrefix.oriented (a+b) := by
  have one' : (a*b)%8=1 := Eq.trans (prod.of_dvd (by decide : 8∣256)).symm one
  have n128 : (p*q)%128=(a*b)%128 := prod.of_dvd (by decide : 128∣256)
  have sig : signed (p+q)≡signed (a+b) [ZMOD 128] := by
    rw [←lower,←lower] at seven
    change signed (p+q)%128=signed (a+b)%128
    omega
  have nz:=Int.natCast_modEq_iff.mpr prod
  have red:=sig.sub (nz.of_dvd (by decide : (128:ℤ)∣256))
  change (signed (p+q)-(p*q:ℕ))%128=(signed (a+b)-(a*b:ℕ))%128 at red
  have d128 : difference p q%128=difference a b%128 := by dsimp only [difference]; omega
  have del : difference p q=difference a b :=
    (certificate one).trans (by rw [n128,d128,data,←certificate one'])
  have eq : signed (p+q)-(p*q:ℕ)≡signed (a+b)-(a*b:ℕ) [ZMOD 256] := by
    dsimp only [difference] at del
    change (signed (p+q)-(p*q:ℕ))%256=(signed (a+b)-(a*b:ℕ))%256
    omega
  have finish:=eq.add nz
  rw [sub_add_cancel,sub_add_cancel] at finish
  exact congrArg Int.toNat finish

private theorem at128 (k p q a b : ℕ) (same : ∀ j∈lowMenu (k+1),
    raw (width (k+1)) p q j=raw (width (k+1)) a b j) :
    ∀ j∈lowMenu 1,raw 128 p q j=raw 128 a b j := by
  induction k with
  | zero => exact same
  | succ k ih => exact ih (PrimeFactors.NinthPrefixRefinement.narrow same)

/-- At every width at least 128, only the parity through `floor(5N/128)`
is needed in addition to the seven-bit sparse menu. The extra fraction lies
strictly below one ninth. -/
theorem measured {k p q a b : ℕ} (pp : p.Prime) (qp : q.Prime) (pq : p≠q)
    (ap : a.Prime) (bp : b.Prime) (ab : a≠b) (one : (p*q)%8=1)
    (prod : p*q≡a*b [MOD Nat.lcm 256 (width (k+1))])
    (same : ∀ j∈menu (k+1),(characterSum (p*q) (j*(p*q)/width (k+1)):ZMod 2)=
      (characterSum (a*b) (j*(a*b)/width (k+1)):ZMod 2))
    (extra : (characterSum (p*q) (5*(p*q)/128):ZMod 2)=(characterSum (a*b) (5*(a*b)/128):ZMod 2)) :
    TripledDyadicPrefix.oriented (p+q)=TripledDyadicPrefix.oriented (a+b) := by
  have full:=prod.of_dvd (Nat.dvd_lcm_left ..)
  have lowerN := (by decide : 128∣256).trans (Nat.dvd_lcm_left 256 (width (k+1)))
  have seven:=NinthPrefixSevenBits.measured128 pp qp pq ap bp ab one
    (prod.of_dvd (Nat.lcm_dvd lowerN (Nat.dvd_lcm_right ..))) same
  have term {j m : ℕ} (limit : j<m) (eq : (characterSum (p*q) (j*(p*q)/m):ZMod 2)=
      (characterSum (a*b) (j*(a*b)/m):ZMod 2)) : raw m p q j=raw m a b j := by
    rw [TripledDyadicPrefix.actual pp qp pq limit,TripledDyadicPrefix.actual ap bp ab limit] at eq
    have res:=(ZMod.natCast_eq_natCast_iff ..).mp eq
    change raw m p q j%2=raw m a b j%2 at res
    simpa only [raw,TripledDyadicPrefix.raw,Nat.mod_mod] using res
  have projected:=at128 k p q a b (fun j hit=>term (by
    have small:=low_bound (k+1) hit; omega) (same j (Finset.mem_insert_of_mem hit)))
  apply from_seven one full seven
  simp only [four,projected 1 (by decide),projected 2 (by decide),projected 10 (by decide),term (by decide : 5<128) extra]

/-- The extra numerator expressed at the same denominator as all the others. -/
noncomputable def eighthMenu (k : ℕ) := insert (5*2^k) (menu (k+1))

theorem menu_cost (k : ℕ) : (eighthMenu k).card≤7+2*(k+1) ∧
    ∀ j∈eighthMenu k,j≤width (k+1)/9+1 := by
  constructor
  · have h:=Finset.card_insert_le (5*2^k) (menu (k+1))
    have old:=menu_size (k+1)
    dsimp only [eighthMenu]; omega
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|old
    · have eq : width (k+1)=128*2^k := by dsimp [width]; rw [pow_succ]; ring
      rw [eq]; omega
    · exact menu_bound _ old

/-- Every entry in the enlarged sparse menu is an actual inclusive prefix
parity of the given product. -/
theorem menu_measured {k p q a b : ℕ} (pp : p.Prime) (qp : q.Prime) (pq : p≠q)
    (ap : a.Prime) (bp : b.Prime) (ab : a≠b) (one : (p*q)%8=1)
    (prod : p*q≡a*b [MOD Nat.lcm 256 (width (k+1))])
    (same : ∀ j∈eighthMenu k,(characterSum (p*q) (j*(p*q)/width (k+1)):ZMod 2)=
      (characterSum (a*b) (j*(a*b)/width (k+1)):ZMod 2)) :
    TripledDyadicPrefix.oriented (p+q)=TripledDyadicPrefix.oriented (a+b) := by
  apply measured pp qp pq ap bp ab one prod (fun j hj=>same j (Finset.mem_insert_of_mem hj))
  have col (n : ℕ) : (5*2^k)*n/width (k+1)=5*n/128 := by
    rw [show (5*2^k)*n=2^k*(5*n) by ring,show width (k+1)=2^k*128 by dsimp [width]; rw [pow_succ]; ring,
      Nat.mul_div_mul_left _ _ (by positivity)]
  simpa only [col] using same (5*2^k) (Finset.mem_insert_self ..)

private theorem sample {H j : ℕ} (proper : j<H) :
    ((characterSum (5*61) (j*(5*61)/H):ZMod 2)=(characterSum (19*43) (j*(19*43)/H):ZMod 2)) ↔
      raw H 5 61 j=raw H 19 43 j := by
  rw [TripledDyadicPrefix.actual (p:=5) (q:=61) (by norm_num) (by norm_num) (by decide) proper,
    TripledDyadicPrefix.actual (p:=19) (q:=43) (by norm_num) (by norm_num) (by decide) proper]
  rw [ZMod.natCast_eq_natCast_iff]
  simp only [Nat.ModEq,raw,TripledDyadicPrefix.raw,Nat.mod_mod]

/-- The old width-128 menu and all earlier coarse grid entries can agree
on genuine small primes with distinct high sum bits. -/
theorem control : (5*61)%256=(19*43)%256 ∧ TripledDyadicPrefix.oriented (5+61)=66 ∧
    TripledDyadicPrefix.oriented (19+43)=194 ∧
    (∀ j∈menu 1,(characterSum (5*61) (j*(5*61)/128):ZMod 2)=(characterSum (19*43) (j*(19*43)/128):ZMod 2)) ∧
    (characterSum (5*61) (5*(5*61)/128):ZMod 2)≠(characterSum (19*43) (5*(19*43)/128):ZMod 2) ∧
    (∀ j<5,(characterSum (5*61) (j*(5*61)/32):ZMod 2)=(characterSum (19*43) (j*(19*43)/32):ZMod 2)) ∧
    (∀ j<10,(characterSum (5*61) (j*(5*61)/64):ZMod 2)=(characterSum (19*43) (j*(19*43)/64):ZMod 2)) ∧
    (characterSum (5*61) (5*(5*61)/32):ZMod 2)≠(characterSum (19*43) (5*(19*43)/32):ZMod 2) := by
  have tab : ∀ i : Fin 16, (i.val∈menu 1 → raw 128 5 61 i=raw 128 19 43 i) ∧
      (i.val<5 → raw 32 5 61 i=raw 32 19 43 i) ∧ (i.val<10 → raw 64 5 61 i=raw 64 19 43 i) := by decide +kernel
  refine ⟨by decide,by decide,by decide,?_,fun eq=>(by decide : raw 128 5 61 5≠raw 128 19 43 5) ((sample (by decide)).mp eq),?_,?_,
    fun eq=>(by decide : raw 32 5 61 5≠raw 32 19 43 5) ((sample (by decide)).mp eq)⟩
  · intro j mem
    have small:=menu_bound 1 mem
    change j≤15 at small
    exact (sample (by omega)).mpr ((tab ⟨j,by omega⟩).1 mem)
  · intro j small
    exact (sample (by omega)).mpr ((tab ⟨j,by omega⟩).2.1 small)
  · intro j small
    exact (sample (by omega)).mpr ((tab ⟨j,by omega⟩).2.2 small)

end PrimeFactors.NinthPrefixEightBits
