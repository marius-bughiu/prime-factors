import PrimeFactors.SumResiduePrimePairs
import PrimeFactors.PrimePowerSingleRepresentatives

/-! # Equal-residue prime pairs over a fixed product residue modulo M²

For the certified prime M=1813·2^500+1, each fixed residue yields at most
four possible ordinary midpoints in the upper-prime sample. A midpoint
describes a binary Goldbach sum with offsets that are multiples of M. -/

namespace PrimeFactors.PrimeGapMidpointFibers

open Finset MixedPrefixSample SumResiduePrimePairs
open private PrimeFactors.SumResiduePrimePairs.member from PrimeFactors.SumResiduePrimePairs
open private PrimeFactors.FirstSumMenuPopulation.upper_data from PrimeFactors.FirstSumMenuPopulation
open scoped Classical
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

local instance : Fact (Nat.Prime modulus) := ⟨modulus_prime⟩
local instance : NeZero (modulus^2) := ⟨pow_ne_zero _ modulus_prime.ne_zero⟩

private def low : ℕ := (283*X+199)/200

private theorem interval {p : ℕ} (hp : p∈upperPrimes) : low≤p ∧ p<2*X := by
  obtain ⟨_,_,high,_,_,bound⟩ := PrimeFactors.FirstSumMenuPopulation.upper_data hp
  exact ⟨by dsimp [low]; omega,high⟩

private theorem odd_prime {p : ℕ} (hp : p∈upperPrimes) : Odd p := by
  obtain ⟨_,lo,_,prime,_,_⟩ := PrimeFactors.FirstSumMenuPopulation.upper_data hp
  exact prime.odd_of_ne_two (by have := (by decide +kernel : 2<X).trans_le lo; omega)

private theorem prime_unit {p : ℕ} (hp : p∈upperPrimes) : IsUnit (p:ZMod (modulus^2)) := by
  obtain ⟨_,lo,_,prime,_,_⟩ := PrimeFactors.FirstSumMenuPopulation.upper_data hp
  apply (ZMod.isUnit_iff_coprime ..).mpr
  exact (prime.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt modulus_prime.pos ((by decide +kernel : modulus<X).trans_le lo))).pow_right 2

/-- Product residues are canonical elements of Z/M²Z. -/
noncomputable def residue (z : ℕ×ℕ) : ZMod (modulus^2) := (z.1:ZMod (modulus^2))*z.2

noncomputable def fiber (A : ZMod (modulus^2)) := (hits upperPrimes modulus).filter fun z => residue z=A

noncomputable def centers (A : ZMod (modulus^2)) : Finset ℕ := (Ico low (2*X)).filter fun H : ℕ =>
  IsUnit (H:ZMod (modulus^2)) ∧ (H:ZMod (modulus^2))^2=A

private theorem fiber_mem {A : ZMod (modulus^2)} {p q : ℕ} : (p,q)∈fiber A ↔
    (p,q)∈hits upperPrimes modulus ∧ (p:ZMod (modulus^2))*q=A := mem_filter

private theorem center_mem {A : ZMod (modulus^2)} {H : ℕ} : H∈centers A ↔
    (low≤H ∧ H<2*X) ∧ IsUnit (H:ZMod (modulus^2)) ∧ (H:ZMod (modulus^2))^2=A := by
  simp only [centers,mem_filter,mem_Ico]

attribute [local irreducible] fiber centers upperPrimes primes

private theorem modular_identity {H k p q : ℕ} (id : H^2=p*q+(modulus^2)*k^2) :
    (H:ZMod (modulus^2))^2=(p:ZMod (modulus^2))*q := by
  rw [←Nat.cast_pow,id,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero]

private theorem square_identity {H k p q : ℕ} (left : p+modulus*k=H) (right : q=H+modulus*k) :
    H^2=p*q+(modulus^2)*k^2 := by rw [right,←left]; ring

/-- Exactly the prime pairs in the fixed residue fiber. The left equation
uses addition so truncated subtraction cannot introduce an extraneous pair. -/
theorem representations {A : ZMod (modulus^2)} {p q : ℕ} :
    (p,q)∈fiber A ↔ p∈upperPrimes ∧ q∈upperPrimes ∧
      ∃ H∈centers A, ∃ k : ℕ, 0<k ∧ p+modulus*k=H ∧ q=H+modulus*k := by
  constructor
  · intro h
    obtain ⟨hit,prod⟩ := fiber_mem.mp h
    obtain ⟨pm,qm,lt,same⟩ := PrimeFactors.SumResiduePrimePairs.member.mp hit
    have d := (Nat.modEq_iff_dvd' lt.le).mp same
    obtain ⟨u,hu⟩ := odd_prime pm
    obtain ⟨v,hv⟩ := odd_prime qm
    let e := (q-p)/2
    have gap : q-p=e*2 := by dsimp [e]; omega
    have cop := (Nat.coprime_primes modulus_prime Nat.prime_two).mpr (by decide +kernel)
    obtain ⟨k,eq⟩ := cop.dvd_of_dvd_mul_right (gap ▸ d)
    let H := p+modulus*k
    have right : q=H+modulus*k := by dsimp only [H]; omega
    have pos : 0<k := by by_contra! zero; rw [Nat.eq_zero_of_le_zero zero,mul_zero,add_zero] at right; dsimp [H] at right; omega
    have mid := modular_identity (square_identity (H:=H) (k:=k) rfl right)
    have unit : IsUnit (H:ZMod (modulus^2)) := by
      have both : IsUnit ((H:ZMod (modulus^2))*(H:ZMod (modulus^2))) := by
        rw [←sq,mid]; exact (prime_unit pm).mul (prime_unit qm)
      exact ((Commute.all _ _).isUnit_mul_iff.mp both).1
    refine ⟨pm,qm,H,center_mem.mpr ⟨⟨(interval pm).1.trans (Nat.le_add_right ..),
      by have := (interval qm).2; omega⟩,unit,mid.trans prod⟩,k,pos,rfl,right⟩
  · rintro ⟨pm,qm,H,center,k,kp,left,right⟩
    have pos := Nat.mul_pos modulus_prime.pos kp
    have eq : q=p+modulus*(2*k) := by rw [right,←left]; ring
    have same : p ≡ q [MOD modulus] := (Nat.modEq_iff_dvd' (by omega)).mpr
      ⟨2*k,by rw [eq,Nat.add_sub_cancel_left]⟩
    exact fiber_mem.mpr ⟨PrimeFactors.SumResiduePrimePairs.member.mpr ⟨pm,qm,by omega,same⟩,
      (modular_identity (square_identity left right)).symm.trans (center_mem.mp center).2.2⟩

/-- Each unit root modulo M² and its negative cover all the possible centers. -/
theorem signed {A : ZMod (modulus^2)} {H J : ℕ} (h : H∈centers A) (j : J∈centers A) :
    (H:ZMod (modulus^2))=(J:ZMod (modulus^2)) ∨ (H:ZMod (modulus^2))= -(J:ZMod (modulus^2)) :=
  PrimePowerSingleRepresentatives.signed_roots (p:=modulus) (by decide +kernel) 1
    (center_mem.mp j).2.1 ((center_mem.mp h).2.2.trans (center_mem.mp j).2.2.symm)

private theorem slot {A : ZMod (modulus^2)} {H : ℕ} (h : H∈centers A) : (H-low)/(modulus^2)<2 := by
  have high := (center_mem.mp h).1.2
  apply (Nat.div_lt_iff_lt_mul (pow_pos modulus_prime.pos 2)).mpr
  have enough : 2*X≤low+2*(modulus^2) := by decide +kernel
  have pos := pow_pos modulus_prime.pos 2
  omega

/-- Two lifts for each signed residue suffice because the interval is shorter
than twice M². Shifting by the lower endpoint handles both partial periods. -/
theorem four_centers (A : ZMod (modulus^2)) : (centers A).card≤4 := by
  rcases (centers A).eq_empty_or_nonempty with empty|⟨J,hJ⟩
  · simp [empty]
  let R : Finset (ZMod (modulus^2)) := {(J:ZMod (modulus^2)),-(J:ZMod (modulus^2))}
  let code (H : ℕ) : ZMod (modulus^2) × ℕ := (H,(H-low)/(modulus^2))
  have inside : Set.MapsTo code (centers A) (↑(R ×ˢ range 2) : Set _) := by
    intro H h
    exact mem_product.mpr ⟨by simpa only [R,mem_insert,mem_singleton] using signed h hJ,
      mem_range.mpr (slot h)⟩
  have inj : Set.InjOn code (centers A) := by
    intro H h J j eq
    have red : (H:ZMod (modulus^2))=(J:ZMod (modulus^2)) := congrArg Prod.fst eq
    have bucket : (H-low)/(modulus^2)=(J-low)/(modulus^2) := congrArg Prod.snd eq
    have lowH := (center_mem.mp h).1.1
    have lowJ := (center_mem.mp j).1.1
    have red' := (ZMod.natCast_eq_natCast_iff H J (modulus^2)).mp red
    have shifted : H-low ≡ J-low [MOD (modulus^2)] := Nat.ModEq.add_left_cancel' low
      (by simpa only [Nat.add_sub_of_le lowH,Nat.add_sub_of_le lowJ] using red')
    have a := Nat.mod_add_div (H-low) (modulus^2)
    have b := Nat.mod_add_div (J-low) (modulus^2)
    change (H-low)%(modulus^2)=(J-low)%(modulus^2) at shifted
    rw [shifted,bucket] at a
    omega
  have bound := card_le_card_of_injOn code inside inj
  rw [card_product,card_range] at bound
  have rs : R.card≤2 := card_le_two
  omega

private theorem parity {p H k : ℕ} (odd : Odd p) (eq : p+modulus*k=H) :
    H%2=(k+1)%2 := by
  obtain ⟨u,hu⟩ := odd
  have mOdd : modulus=2*(modulus/2)+1 := by decide +kernel
  have id : H=2*(u+(modulus/2)*k)+k+1 := by rw [←eq,hu]; nth_rw 1 [mOdd]; ring
  omega

private theorem coordinates {A : ZMod (modulus^2)} {z : ℕ×ℕ} (hit : z∈fiber A) :
    let H := (z.1+z.2)/2
    let k := ((z.2-z.1)/2)/modulus
    H∈centers A ∧ z.1+modulus*k=H ∧ z.2=H+modulus*k ∧ k<3*2^509 ∧ H%2=(k+1)%2 := by
  rcases z with ⟨p,q⟩
  obtain ⟨pm,qm,H,h,k,kp,left,right⟩ := representations.mp hit
  have hEq : (p+q)/2=H := by omega
  have gap : (q-p)/2=modulus*k := by omega
  dsimp only
  rw [hEq,gap,Nat.mul_div_cancel_left _ modulus_prime.pos]
  have small : k<3*2^509 := by
    apply Nat.lt_of_not_ge
    intro tooBig
    have comp := Nat.mul_le_mul_left (2*modulus) tooBig
    have enough : 2*X≤low+2*modulus*(3*2^509) := by decide +kernel
    have lo := (interval pm).1
    have hi := (interval qm).2
    nlinarith only [lo,hi,enough,comp,left,right]
  exact ⟨h,left,right,small,parity (odd_prime pm) left⟩

private def code (m : ℕ) (z : ℕ×ℕ) := ((z.1+z.2)/2,((z.2-z.1)/2/m)/2)

private theorem code_mem {A : ZMod (modulus^2)} {z : ℕ×ℕ} (hit : z∈fiber A) :
    code modulus z∈centers A ×ˢ range (3*2^508) := by
  obtain ⟨h,_,_,small,_⟩ := coordinates hit
  refine mem_product.mpr ⟨h,mem_range.mpr ((Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr ?_)⟩
  exact small.trans_eq (by decide +kernel)

private theorem reconstruct {m p q r s H J k j : ℕ} (pl : p+m*k=H) (qr : q=H+m*k)
    (rl : r+m*j=J) (sr : s=J+m*j)
    (par : H%2=(k+1)%2) (par' : J%2=(j+1)%2) (hEq : H=J) (coarse : k/2=j/2) :
    (p,q)=(r,s) := by
  have key : k=j := by omega
  subst j
  subst J
  exact Prod.ext (Nat.add_right_cancel (pl.trans rl.symm)) (qr.trans sr.symm)

private theorem general_injection (m : ℕ) (S : Finset (ℕ×ℕ))
    (spec : ∀ z∈S, let H := (z.1+z.2)/2
                    let k := (z.2-z.1)/2/m
                    z.1+m*k=H ∧ z.2=H+m*k ∧ H%2=(k+1)%2) :
    Set.InjOn (code m) S := by
  intro a ha b hb eq
  obtain ⟨l,r,par⟩ := spec a ha
  obtain ⟨l',r',par'⟩ := spec b hb
  exact reconstruct l r l' r' par par' (congrArg Prod.fst eq) (congrArg Prod.snd eq)

private theorem code_injective (A : ZMod (modulus^2)) : Set.InjOn (code modulus) (fiber A) := by
  apply general_injection
  intro z h
  have t := coordinates h
  exact ⟨t.2.1,t.2.2.1,t.2.2.2.2⟩

/-- A fixed center prescribes the parity of k. The pair is determined by its
center and floor(k/2), so four centers cost at most 3·2^510 pairs in total. -/
theorem fiber_bound (A : ZMod (modulus^2)) : (fiber A).card ≤ 3*2^510 := by
  have b := card_le_card_of_injOn (s:=fiber A) (t:=centers A ×ˢ range (3*2^508))
    (code modulus) (fun _ hz => code_mem hz) (code_injective A)
  rw [card_product,card_range] at b
  have pay := Nat.mul_le_mul_right (3*2^508) (four_centers A)
  rw [show (4:ℕ)*(3*2^508)=3*2^510 by decide +kernel] at pay
  exact b.trans pay

/-- More than 2^998 public residues modulo M² actually occur among equal-residue
pairs of different primes in the full-width upper interval. -/
theorem many_residues : 2^998<((hits upperPrimes modulus).image residue).card := by
  let S := hits upperPrimes modulus
  let R := S.image residue
  have masses : S.card≤R.card*(3*2^510) := by
    rw [Nat.mul_comm]
    apply card_le_mul_card_image_of_maps_to (fun z (hz : z∈S) => mem_image_of_mem residue hz)
    intro A _
    simpa only [fiber,S] using fiber_bound A
  have positive := SumResiduePrimePairs.large_prime.2.2.1
  change 2^998<R.card
  apply Nat.lt_of_not_ge
  intro small
  have tooSmall := masses.trans (Nat.mul_le_mul_right _ small)
  have cap : 2^998*(3*2^510)≤2^1510 := by decide +kernel
  exact (Nat.not_le_of_gt positive) (tooSmall.trans cap)

/-- With the actual product in hand, consider only the first lift after
its ceiling square root in each of the two signed residue classes. -/
noncomputable def tests (N : ℕ) :=
  (centers (N:ZMod (modulus^2))).filter fun H => ceilSqrt N≤H ∧ H<ceilSqrt N+(modulus^2)

private theorem test_mem {N H : ℕ} : H∈tests N ↔ H∈centers (N:ZMod (modulus^2)) ∧
    ceilSqrt N≤H ∧ H<ceilSqrt N+(modulus^2) := mem_filter

attribute [local irreducible] tests

theorem two_tests (N : ℕ) : (tests N).card≤2 := by
  rcases (tests N).eq_empty_or_nonempty with empty|⟨J,hJ⟩
  · simp [empty]
  let R : Finset (ZMod (modulus^2)) := {(J:ZMod (modulus^2)),-(J:ZMod (modulus^2))}
  let f (H : ℕ) := (H:ZMod (modulus^2))
  have inside : Set.MapsTo f (tests N) R := by
    intro H h
    change (H:ZMod (modulus^2))∈R
    simpa only [R,mem_insert,mem_singleton] using signed (test_mem.mp h).1 (test_mem.mp hJ).1
  have inj : Set.InjOn f (tests N) := by
    intro H h J j eq
    obtain ⟨_,lo,hi⟩ := test_mem.mp h
    obtain ⟨_,lo',hi'⟩ := test_mem.mp j
    have red := (ZMod.natCast_eq_natCast_iff H J (modulus^2)).mp eq
    have shifted : H-ceilSqrt N ≡ J-ceilSqrt N [MOD (modulus^2)] := Nat.ModEq.add_left_cancel' (ceilSqrt N)
      (by simpa only [Nat.add_sub_of_le lo,Nat.add_sub_of_le lo'] using red)
    change (H-ceilSqrt N)%(modulus^2)=(J-ceilSqrt N)%(modulus^2) at shifted
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at shifted
    omega
  exact (card_le_card_of_injOn f inside inj).trans card_le_two

/-- Exact recognition for one supplied integer. The filter at each of the
at most two centers obtains d by taking the integer square root of H²−N.
The two sample membership tests retain the promised prime interval. -/
theorem product_test (N : ℕ) :
    (∃ p q : ℕ, p*q=N ∧ (p,q)∈fiber (N:ZMod (modulus^2))) ↔
    ∃ H∈tests N, let d := (H^2-N).sqrt
      0<d ∧ d<H ∧ modulus∣d ∧ H^2=N+d^2 ∧ H-d∈upperPrimes ∧ H+d∈upperPrimes := by
  constructor
  · rintro ⟨p,q,rfl,h⟩
    obtain ⟨pm,qm,H,center,k,kp,left,right⟩ := representations.mp h
    have pos := Nat.mul_pos modulus_prime.pos kp
    have exactSquare := square_identity left right
    rw [←mul_pow] at exactSquare
    have root : (H^2-p*q).sqrt=modulus*k := by rw [exactSquare,Nat.add_sub_cancel_left,Nat.sqrt_eq']
    have ppos := (PrimeFactors.FirstSumMenuPopulation.upper_data pm).2.2.2.1.pos
    have pp : p≤q := by omega
    have sr : p≤ceilSqrt (p*q) := by
      apply Nat.le_of_not_gt
      intro bad
      have sq := Nat.pow_lt_pow_left bad (by decide : 2≠0)
      have l := Nat.mul_le_mul_left p pp
      have r := ceilSqrt_le_iff.mp (le_refl (ceilSqrt (p*q)))
      nlinarith only [sq,l,r]
    have lo := (interval pm).1
    have hi := (interval qm).2
    have room : 2*X≤low+2*(modulus^2) := by decide +kernel
    have test := test_mem.mpr ⟨center,ceilSqrt_le_iff.mpr (by omega),by omega⟩
    refine ⟨H,test,?_⟩
    dsimp only
    rw [root]
    exact ⟨pos,by omega,dvd_mul_right ..,exactSquare,by rwa [←left,Nat.add_sub_cancel],by rwa [←right]⟩
  · rintro ⟨H,test,h⟩
    let d := (H^2-N).sqrt
    obtain ⟨dp,dh,⟨k,dk⟩,sq,pm,qm⟩ := h
    change _ = N+d^2 at sq
    change H-d∈upperPrimes at pm
    change H+d∈upperPrimes at qm
    change d=modulus*k at dk
    change d>0 at dp
    change d<H at dh
    refine ⟨H-d,H+d,(fermat_split dh.le sq).symm,representations.mpr ⟨pm,qm,H,(test_mem.mp test).1,
      k,?_,?_,?_⟩⟩
    · apply Nat.pos_of_ne_zero
      intro zero
      rw [zero,mul_zero] at dk
      omega
    · rw [←dk,Nat.sub_add_cancel dh.le]
    · rw [←dk]

end PrimeFactors.PrimeGapMidpointFibers
