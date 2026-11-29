import PrimeFactors.AdaptiveByteReadings

/-! # An oriented sum byte in a plain midpoint scan

The public product byte is restricted to one modulo eight. We count ordinary
integer midpoints in a half-open block of length 128, with arbitrary start.
The residue classes describe possibilities across prime products sharing the
public information. -/

namespace PrimeFactors.SignedByteMidpointBlocks

open Finset AdaptiveByteReadings TripledDyadicPrefix
open private PrimeFactors.TripledDyadicPrefix.signed PrimeFactors.TripledDyadicPrefix.equal_low
  from PrimeFactors.TripledDyadicPrefix
open private PrimeFactors.ShortPrefixFifthBit.realize from PrimeFactors.ShortPrefixFifthBit

/-- Positive and negative representatives of half the oriented byte. -/
noncomputable def lanes (s : ℕ) : Finset ℕ := {s/2,128-s/2}

/-- Midpoint remainders admitted by a public product byte. -/
noncomputable def publicLanes (n : ℕ) := (answers n).biUnion lanes

/-- Positions admitted in one complete block. -/
noncomputable def block (start : ℕ) (R : Finset ℕ) :=
  (Ico start (start+128)).filter fun m => m%128∈R

private theorem low {p q : ℕ} (one : (p*q)%8=1) :
    p%2=1 ∧ q%2=1 ∧ ((p+q)%8=2 ∨ (p+q)%8=6) := by
  have eq:=PrimeFactors.TripledDyadicPrefix.equal_low p q one
  have odd:=Nat.odd_mul.mp (Nat.odd_iff.mpr (show (p*q)%2=1 by omega))
  have a:=Nat.odd_iff.mp odd.1
  have b:=Nat.odd_iff.mp odd.2
  omega

private theorem midpoint {p q : ℕ} (one : (p*q)%8=1) :
    let s:=oriented (p+q)
    s<256 ∧ s%8=2 ∧ ((p+q)/2)%128∈lanes s := by
  obtain ⟨_,_,left|right⟩:=low one
  all_goals simp only [oriented,PrimeFactors.TripledDyadicPrefix.signed,lanes,mem_insert,mem_singleton]
  · rw [if_pos left]; omega
  · rw [if_neg (by omega)]; omega

private theorem byte_shape {n s : ℕ} (one : n%8=1) (hs : s∈answers n) :
    s<256 ∧ s%8=2 := by
  obtain ⟨p,q,_,_,_,_,prod,rfl⟩:=(attainable one s 0).mp hs
  have h:=midpoint (Eq.trans (prod.of_dvd (by decide : 8∣256)) one)
  exact ⟨h.1,h.2.1⟩

theorem disjoint_lanes {n s t : ℕ} (one : n%8=1) (hs : s∈answers n)
    (ht : t∈answers n) (ne : s≠t) : Disjoint (lanes s) (lanes t) := by
  obtain ⟨_,_⟩:=byte_shape one hs
  obtain ⟨_,_⟩:=byte_shape one ht
  rw [disjoint_left]
  intro m h k
  simp only [lanes,mem_insert,mem_singleton] at h k
  omega

theorem two_lanes {n s : ℕ} (one : n%8=1) (hs : s∈answers n) : (lanes s).card=2 := by
  obtain ⟨_,_⟩:=byte_shape one hs
  simp [lanes,show s/2≠128-s/2 by omega]

theorem eight_lanes {n : ℕ} (one : n%8=1) : (publicLanes n).card=8 := by
  rw [publicLanes,card_biUnion (fun _ hs _ ht ne => disjoint_lanes one hs ht ne),
    sum_congr rfl (fun s hs=>two_lanes one hs)]
  simp [card_answers one]

private theorem below {n s m : ℕ} (one : n%8=1) (hs : s∈answers n) (hm : m∈lanes s) :
    m<128 := by
  obtain ⟨_,_⟩:=byte_shape one hs
  simp only [lanes,mem_insert,mem_singleton] at hm
  omega

/-- Any 128 consecutive integers visit each residue exactly once. -/
theorem block_card (start : ℕ) {R : Finset ℕ} (bound : ∀ r∈R,r<128) :
    (block start R).card=R.card := by
  apply card_bij (fun i _ => i%128)
  · intro _ hi; exact (mem_filter.mp hi).2
  · intro i hi j hj eq
    obtain ⟨il,iu⟩:=mem_Ico.mp (mem_filter.mp hi).1
    obtain ⟨jl,ju⟩:=mem_Ico.mp (mem_filter.mp hj).1
    omega
  · intro z hz
    have lt:=bound z hz
    by_cases before : z<start%128
    · let x:=128*(start/128)+128+z
      have rem : x%128=z := by dsimp [x]; omega
      exact ⟨x,mem_filter.mpr ⟨mem_Ico.mpr (by dsimp [x]; omega),rem ▸ hz⟩,rem⟩
    · let x:=128*(start/128)+z
      have rem : x%128=z := by dsimp [x]; omega
      exact ⟨x,mem_filter.mpr ⟨mem_Ico.mpr (by dsimp [x]; omega),rem ▸ hz⟩,rem⟩

/-- From the product byte alone there are eight candidates per block; after
the oriented byte is supplied, two remain. -/
theorem block_counts {n s : ℕ} (one : n%8=1) (hs : s∈answers n) (start : ℕ) :
    (block start (publicLanes n)).card=8 ∧ (block start (lanes s)).card=2 := by
  constructor
  · rw [block_card, eight_lanes one]
    intro r hr
    obtain ⟨t,ht,hr⟩:=mem_biUnion.mp hr
    exact below one ht hr
  · rw [block_card, two_lanes one hs]
    exact fun _ h=>below one hs h

/-- An actual midpoint passes the filter for the supplied oriented byte. -/
theorem actual {p q : ℕ} (one : (p*q)%8=1) :
    ((p+q)/2)%128∈lanes (oriented (p+q)) := (midpoint one).2.2

/-- Both signs of each admitted byte occur for arbitrarily large prime
products in the specified public product class. -/
theorem realizable {n s m : ℕ} (one : n%8=1) (hs : s∈answers n) (hm : m∈lanes s)
    (B : ℕ) : ∃ u v : ℕ, B<u ∧ u<v ∧ u.Prime ∧ v.Prime ∧ u*v≡n [MOD 256] ∧
      oriented (u+v)=s ∧ (u+v)/2%128=m := by
  obtain ⟨p,q,big,lt,pp,qp,prod,rfl⟩:=(attainable one s B).mp hs
  have source : (p*q)%8=1 := Eq.trans (prod.of_dvd (by decide : 8∣256)) one
  by_cases same : (p+q)/2%128=m
  · exact ⟨p,q,big,lt,pp,qp,prod,rfl,same⟩
  have ⟨po,qo,ends⟩:=low source
  have unit {x : ℕ} (odd : x%2=1) : (255*x).Coprime 256 := by
    rw [show 256=2^8 by decide,Nat.coprime_pow_right_iff (by decide),Nat.coprime_two_right,
      Nat.odd_iff]
    omega
  obtain ⟨u,v,large,lt',up,vp,uc,vc⟩:=
    PrimeFactors.ShortPrefixFifthBit.realize (T:=256) (255*p) (255*q) B (unit po) (unit qo)
  have prod' : u*v≡n [MOD 256] := by
    apply (uc.mul vc).trans
    rw [show 255*p*(255*q)=(255*255)*(p*q) by ring]
    apply Nat.ModEq.trans _ prod
    have factor : 255*255≡1 [MOD 256] := by decide
    simpa only [one_mul] using factor.mul_right (p*q)
  have addition:=uc.add vc
  rw [←Nat.mul_add] at addition
  change (u+v)%256=(255*(p+q))%256 at addition
  have flip : (u+v)%256=(256-(p+q)%256)%256 := by omega
  refine ⟨u,v,large,lt',up,vp,prod',?_,?_⟩
  · simp only [oriented,PrimeFactors.TripledDyadicPrefix.signed]
    rcases ends with h|h
    · rw [if_neg (by omega),if_pos h]; omega
    · rw [if_pos (by omega),if_neg (by omega)]; omega
  · simp only [oriented,PrimeFactors.TripledDyadicPrefix.signed,lanes,mem_insert,mem_singleton] at hm
    rcases ends with h|h
    · rw [if_pos h] at hm; omega
    · rw [if_neg (by omega)] at hm; omega

/-- The public menu is exact as a set of remainders attained by prime pairs
in the same product class, at any prescribed lower bound on the primes. -/
theorem public_iff {n : ℕ} (one : n%8=1) (m B : ℕ) : m∈publicLanes n ↔
    ∃ p q : ℕ, B<p ∧ p<q ∧ p.Prime ∧ q.Prime ∧ p*q≡n [MOD 256] ∧ (p+q)/2%128=m := by
  constructor
  · intro h
    obtain ⟨s,hs,hm⟩:=mem_biUnion.mp h
    obtain ⟨p,q,a,b,c,d,e,_,f⟩:=realizable one hs hm B
    exact ⟨p,q,a,b,c,d,e,f⟩
  · rintro ⟨p,q,a,b,c,d,e,rfl⟩
    apply mem_biUnion.mpr
    refine ⟨oriented (p+q), (attainable one _ B).mpr ⟨p,q,a,b,c,d,e,rfl⟩,?_⟩
    exact actual (Eq.trans (e.of_dvd (by decide : 8∣256)) one)

/-- The inclusive 526-position interval in the 30-bit worked example leaves
33 public-byte candidates and nine signed-byte candidates. -/
theorem example_623493121 :
    (block 24970 (publicLanes 623493121)).card=8 ∧
    (Icc 24970 25495).card=526 ∧ oriented (20347+30643)=210 ∧
    ((Icc 24970 25495).filter fun m => m%128∈publicLanes 623493121).card=33 ∧
    ((Icc 24970 25495).filter fun m => m%128∈lanes 210).card=9 ∧
    lanes 210={105,23} := by decide +kernel

end PrimeFactors.SignedByteMidpointBlocks
