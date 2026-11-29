import PrimeFactors.ThreeDyadicPrefixMenus
import PrimeFactors.EleventhPrefixObstruction
import PrimeFactors.NinthPrefixEightBits

/-! # A signed sum byte with no width-384 observation past numerator 35

First compose the prior five-, seven- and eight-bit results. An independent
eight-site table attains the same cutoff. In both cases the public
product class is modulo 768. -/

namespace PrimeFactors.ThreeDyadicSignedByte

open JacobiEighthParity NinthPrefixRefinement
open private PrimeFactors.ThreeDyadicPrefixMenus.pack_congr from PrimeFactors.ThreeDyadicPrefixMenus
open private PrimeFactors.TripledDyadicPrefix.signed PrimeFactors.TripledDyadicPrefix.residual
  PrimeFactors.TripledDyadicPrefix.equal_low from PrimeFactors.TripledDyadicPrefix

noncomputable def observation (N j : ℕ) : ZMod 2 := characterSum N (j*N/384)

def original := ThreeDyadicPrefixMenus.sites true
def composed : List ℕ := [3,4,6,8,15,17,20,24,30,35]
def sites : List ℕ := [4,8,17,20,23,24,29,35]

private theorem five {p q a b : ℕ} (pp : p.Prime) (qp : q.Prime) (pq : p≠q)
    (ap : a.Prime) (bp : b.Prime) (ab : a≠b) (one : (p*q)%8=1) (prod : p*q≡a*b [MOD 384])
    (same : ∀ j∈original, observation (p*q) j=observation (a*b) j) :
    oriented (p+q)=oriented (a+b) := by
  have low : (p*q)%3=(a*b)%3 := prod.of_dvd (by decide : 3∣384)
  have one' : (a*b)%8=1 := Eq.trans (prod.of_dvd (by decide : 8∣384)).symm one
  by_cases hit : (p*q)%3=0
  · rw [ThreeDyadicPrefixMenus.divisible_by_three true pp qp hit,
      ThreeDyadicPrefixMenus.divisible_by_three true ap bp (low.symm.trans hit)]
    exact congrArg (fun x=>oriented (3+x/3)) prod
  · have e : ThreeDyadicPrefixMenus.measured true (p*q)=ThreeDyadicPrefixMenus.measured true (a*b) := by
      apply PrimeFactors.ThreeDyadicPrefixMenus.pack_congr
      intro j hj
      exact congrArg ZMod.val (same j hj)
    rw [ThreeDyadicPrefixMenus.recover true pp qp pq one hit,
      ThreeDyadicPrefixMenus.recover true ap bp ab one' (fun h=>hit (low.trans h)),e]
    exact congrArg (fun x=>ThreeDyadicPrefixMenus.decode true x _) prod

/-- All seven original sites, with no extra observation or public product bit,
already distinguish seven oriented sum bits. -/
theorem seven {p q a b : ℕ} (pp : p.Prime) (qp : q.Prime) (pq : p≠q)
    (ap : a.Prime) (bp : b.Prime) (ab : a≠b) (one : (p*q)%8=1) (prod : p*q≡a*b [MOD 384])
    (same : ∀ j∈original, observation (p*q) j=observation (a*b) j) :
    DyadicPrefixSignedSum.oriented (p+q)=DyadicPrefixSignedSum.oriented (a+b) := by
  have bits:=prod.of_dvd (by decide : 128∣384)
  have low : (p*q)%32=(a*b)%32 := prod.of_dvd (by decide : 32∣384)
  have fourth : DyadicPrefixSignedSum.digit (p*q) 4=DyadicPrefixSignedSum.digit (a*b) 4 :=
    (ZMod.natCast_eq_natCast_iff ..).mpr (show (p*q)/16%2=(a*b)/16%2 by omega)
  have read (N : ℕ) : observation N 24=DyadicPrefixSignedSum.reading N 4 := by
    unfold observation DyadicPrefixSignedSum.reading
    rw [show 24*N/384=N/16 by omega]; rfl
  have extra := same 24 (by decide)
  rw [read,read] at extra
  have one' : (a*b)%8=1 := Eq.trans (prod.of_dvd (by decide : 8∣384)).symm one
  rw [NinthPrefixSevenBits.upgrade pp qp pq one,NinthPrefixSevenBits.upgrade ap bp ab one',
    five pp qp pq ap bp ab one prod same,extra]
  simp only [NinthPrefixSevenBits.substitute,low,fourth,DyadicPrefixSignedSum.rootSum,
    show (p*q)%128=(a*b)%128 from bits]

/-- Scaling the four dyadic sites to width 384 gives 3, 6, 15, 30,
of which 15 is already in the seven-site menu. -/
theorem compose {p q a b : ℕ} (pp : p.Prime) (qp : q.Prime) (pq : p≠q)
    (ap : a.Prime) (bp : b.Prime) (ab : a≠b) (one : (p*q)%8=1) (prod : p*q≡a*b [MOD 768])
    (same : ∀ j∈composed, observation (p*q) j=observation (a*b) j) :
    TripledDyadicPrefix.oriented (p+q)=TripledDyadicPrefix.oriented (a+b) := by
  have subset : ∀ j∈original,j∈composed := by decide
  apply NinthPrefixEightBits.from_seven one (prod.of_dvd (by decide : 256∣768))
    (seven pp qp pq ap bp ab one (prod.of_dvd (by decide : 384∣768)) (fun j hj=>same j (subset j hj)))
  have term {j : ℕ} (hit : 3*j∈composed) (limit : 3*j<384) : raw 128 p q j=raw 128 a b j := by
    have h:=same (3*j) hit
    unfold observation at h
    rw [TripledDyadicPrefix.actual pp qp pq limit,TripledDyadicPrefix.actual ap bp ab limit] at h
    have t:=(ZMod.natCast_eq_natCast_iff ..).mp h
    change raw 384 p q (3*j)%2=raw 384 a b (3*j)%2 at t
    rw [scale 128 3 p q j (by decide),scale 128 3 a b j (by decide)] at t
    simpa only [raw,TripledDyadicPrefix.raw,Nat.mod_mod] using t
  simp only [NinthPrefixEightBits.four,term (j:=1) (by decide) (by decide),term (j:=2) (by decide) (by decide),
    term (j:=5) (by decide) (by decide),term (j:=10) (by decide) (by decide)]

private def pack (f : ℕ→ℕ) := sites.foldr (fun j w=>f j+2*w) 0

private theorem pack_eq {f g : ℕ→ℕ} (eq : ∀ j∈sites,f j=g j) : pack f=pack g := by
  exact PrimeFactors.ThreeDyadicPrefixMenus.pack_congr sites eq

private def word (p q : ℕ) := pack (raw 384 p q)

/-- Two bits per attained word encode its index among the four possible
signed-sum offsets for a public product remainder. -/
private def row : ℕ → ℕ
  | 1 => 0x4000000000100000023c0020200c0000000000000000000000300000000c000040001040001000200000000002000000000000400010000002003020000c00
  | 17 => 0xc0000000000000080000000000800000c0c0000000c0400001000008008000000000000000004040010040000001000000c0000000000800008000000000
  | 25 => 0x80000080000000000000003000c004008000000180003030c000000000c004810000008100000000000000000000040001000000000
  | 41 => 0x30000000000002000010000000003000300030003000020810100a0000000000000000000000000010000000000030000000000000000800000000000010
  | 49 => 0xc000000000c0000000000000000000000000303000c00000040840200008002000000000c0000030080820200004400000000000000000000004000004004040
  | 65 => 0x4000000000000010300c0000888000000000001040000000003000008000000000400000000010000c000000080000000000000040001000003c000088300000
  | 73 => 0x2000008000001000000000000003008000000c2c20000010000000001000008c0300000c200010000000001000000000030300000
  | 89 => 0x2004000000030c00000f0f000000000001000400000000000000000020002400210024000000000000000000010000000000200
  | 97 => 0x40001010400000000000000000002008000010100000000003002020003000080000000040400000033020000030080800000000000000000033000000000000
  | 113 => 0xc0000000000004000040000000000000c0c0000000c00480004080000002000000000000000000800200800400400000c000000000000004000000004000
  | 121 => 0x4040001000000000838c0000000000000000000000000c000000000300001000000010000000000080000080000010004000000000400083030c8080000
  | 137 => 0x10000002003000000000000000000000000000000030020a3030000010001010101000000030000a303000000000100000000008000000000030
  | 145 => 0xc00030c000300000088080080000000000003000c000000400808004000010c000000000000030040000000008101000000000000000000000000000000000
  | 161 => 0x40100000080000000c00000000000000000000cc000000c02800000000000040401010cc000000002800004000000000001000c000000000200000
  | 169 => 0x3000003000000001010000800000200000003000300000000100840000042000000030003030000000048401000000200000000000000000000000000000000
  | 185 => 0x5000000010000032c0c00202020200000000000000400000c00000020000000000000000400030000000000000020000100000000000003000c000000000
  | 193 => 0x2200000000010104000001020000c0c200000000000001040000000020000300002003000000000000000000000003000000c00
  | 209 => 0xc00000000000000080080000000000c0c00000000040400100400000010000c000000000004000010000088080000000c0000000000000000000088000
  | 217 => 0x400800100000080000000c0c03000000480000000040080000030c0000000c00000810180000000803000000000300000000000000000000
  | 233 => 0x300000000000000200000000001000000000003030300002081000000000000000000030000030000a10000000100000000000000000300800100000000000
  | 241 => 0xc0000000000030040800000808404000003000c00000000400206000002000c0c00030000030000000000000000000
  | 257 => 0xb000000000000000000000003c300000000c0000000010004040100008800000008800000000000000000000080000000c000000
  | 265 => 0x1010000000000c008003008c0000000000000000000000200000000080001000000000001000000000000000000010001010000003000c20200000200
  | 281 => 0xc0001200000000000000000030000000f00200020000000200000000c000003030100240420010000000000000000000c00000000200000040
  | 289 => 0x3003000000000000000000100000001003002000000320200000000040400000303008000000080040000010400000100000000800002000
  | 305 => 0xc0000000000000000000000000000000c0000000c00000000000800002000000c0000000000400404004000000000000c0000000c00000000000000000
  | 313 => 0x1000000000100000000000808c03000000000040001000408003000000038080001000400000400c808000800c0000000000000000000000000000000000000
  | 329 => 0x10001000000000020a00000a000000000000001000000008000000000000000000000000000010020000000000000000101010001000000000003000003030
  | 337 => 0x8000008008000c0c00000000000300400001000080010c000300000c00000040480000000001000003000000030000000000000000000
  | 353 => 0x10004000000000e000000000000000000000000000000c000000c0cc000000001000400000100820000020080000400000000000100000080000000c0000
  | 361 => 0x1010020000000008000000030000030010000240000002400003000003030000000040080010084000000300000300000000000000000000
  | 377 => 0x400000000000000000003200000000000010000000003200c0000030c2000000505000000000020202020000000000004000000000000000c00000000200
  | _ => 0

private def offset (n w : ℕ) : ℕ :=
  let choices : List ℕ := if n%32=1 then [1,65,81,209] else if n%32=17 then [1,17,145,193]
    else if n%64<32 then [1,49,129,241] else [1,113,129,177]
  choices.getD ((row n >>> (2*w))%4) 0

/-- The signed byte from the product class and eight actual parity bits. -/
noncomputable def decode (panelValue : ℕ) (f : ℕ → ℕ) : ℕ :=
  if panelValue%3=0 then TripledDyadicPrefix.oriented (3+panelValue/3)
  else (((panelValue:ℤ)+offset (panelValue%384) (pack f))%256).toNat

set_option maxRecDepth 8192 in
private theorem table : ∀ i : Fin 192, ∀ v : Fin 48,
    let p:=2*i.val+1
    let q:=p%8+8*v.val
    p*q%3≠0 → (PrimeFactors.TripledDyadicPrefix.signed (p+q)-(p*q:ℕ))%256=offset ((p*q)%384) (word p q) := by
  decide +kernel

/-- The alternative eight-site panel reads the same oriented sum byte,
including a zero-reading public branch at products divisible by three. -/
theorem recover {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (pq : p≠q) (one : (p*q)%8=1) :
    TripledDyadicPrefix.oriented (p+q)=decode ((p*q)%768) (fun j=>(observation (p*q) j).val) := by
  by_cases hit : (p*q)%3=0
  · have three : Nat.Prime 3 := by decide
    rw [decode,if_pos (by simpa only [Nat.mod_mod_of_dvd _ (by decide : 3∣768)] using hit)]
    rcases three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hit) with hp|hq
    · have eq:=(Nat.prime_dvd_prime_iff_eq three pp).mp hp
      subst p
      simp only [TripledDyadicPrefix.oriented,PrimeFactors.TripledDyadicPrefix.signed]
      split <;> split <;> omega
    · have eq:=(Nat.prime_dvd_prime_iff_eq three qp).mp hq
      subst q
      simp only [TripledDyadicPrefix.oriented,PrimeFactors.TripledDyadicPrefix.signed]
      split <;> split <;> omega
  · let i : Fin 192 := ⟨p%384/2,by have:=Nat.mod_lt p (by decide : 0<384); omega⟩
    let v : Fin 48 := ⟨q%384/8,by have:=Nat.mod_lt q (by decide : 0<384); omega⟩
    obtain ⟨po,qo⟩:=Nat.odd_mul.mp (Nat.odd_iff.mpr (show (p*q)%2=1 by omega))
    have same:=PrimeFactors.TripledDyadicPrefix.equal_low p q one
    have a : 2*i.val+1=p%384 := by dsimp [i]; have:=Nat.odd_iff.mp po; omega
    have b : (p%384)%8+8*v.val=q%384 := by dsimp [v]; omega
    have prod:=((Nat.mod_modEq p 384).mul (Nat.mod_modEq q 384))
    have mod3 : (p%384*(q%384))%3=(p*q)%3 := prod.of_dvd (by decide : 3∣384)
    have cert:=table i v
    dsimp only at cert
    rw [a,b] at cert
    have t:=cert (by rwa [mod3])
    have reduced:=PrimeFactors.TripledDyadicPrefix.residual p q one
    have small:=PrimeFactors.TripledDyadicPrefix.residual (p%384) (q%384)
      (Eq.trans (prod.of_dvd (by decide : 8∣384)) one)
    simp only [Nat.mod_mod_of_dvd _ (by decide : 64∣384)] at small
    have d:=reduced.trans small.symm
    change (PrimeFactors.TripledDyadicPrefix.signed (p+q)-(p*q:ℕ))%256=
      (PrimeFactors.TripledDyadicPrefix.signed (p%384+q%384)-(p%384*(q%384):ℕ))%256 at d
    have bound {j : ℕ} (h : j∈sites) : j<384 := by simp [sites] at h; omega
    have measured : pack (fun j=>(observation (p*q) j).val)=word (p%384) (q%384) := by
      apply pack_eq
      intro j hj
      rw [observation,TripledDyadicPrefix.actual pp qp pq (bound hj),ZMod.val_natCast]
      change ((j*(p*q)/384+j*p/384+j*q/384)%2)%2=_
      rw [Nat.mod_mod]
      exact DyadicParityLaneCollapse.reduce_factors (by decide) (by decide) po qo j
    have delta:=(Int.mod_modEq (PrimeFactors.TripledDyadicPrefix.signed (p+q)-(p*q:ℕ)) 256).symm
    rw [d,t] at delta
    have n256:=Int.natCast_modEq_iff.mpr ((Nat.mod_modEq (p*q) 768).symm.of_dvd (by decide : 256∣768))
    have out:=n256.add delta
    rw [add_sub_cancel] at out
    rw [decode,if_neg (by simpa only [Nat.mod_mod_of_dvd _ (by decide : 3∣768)] using hit),
      Nat.mod_mod_of_dvd _ (by decide : 384∣768),measured,←prod]
    exact congrArg Int.toNat out

/-- Before numerator 35, arbitrarily large prime products can agree at the
full modulus 768 and at every reading, while their sum bytes differ. -/
theorem sharp (B : ℕ) : ∃ p q a b : ℕ, B<p ∧ p<q ∧ B<a ∧ a<b ∧
    p.Prime ∧ q.Prime ∧ a.Prime ∧ b.Prime ∧ p*q≡a*b [MOD 768] ∧
    (p*q)%8=1 ∧ TripledDyadicPrefix.oriented (p+q)≠TripledDyadicPrefix.oriented (a+b) ∧
    ∀ j<35,observation (p*q) j=observation (a*b) j := by
  obtain ⟨p,q,a,b,pg,pq,ag,ab,pp,qp,ap,bp,prod,n,x,y,read⟩:=
    EleventhPrefixObstruction.short (T:=768) (by decide) (by decide) (by decide) B
  have low (s : ℕ) : TripledDyadicPrefix.oriented s%32=oriented s := by
    simp only [TripledDyadicPrefix.oriented,PrimeFactors.TripledDyadicPrefix.signed,oriented]
    split <;> omega
  refine ⟨p,q,a,b,(le_max_left B 3).trans_lt pg,pq,(le_max_left B 3).trans_lt ag,ab,pp,qp,ap,bp,prod,by omega,?_,?_⟩
  · intro same
    have e:=congrArg (·%32) same
    change TripledDyadicPrefix.oriented (p+q)%32=TripledDyadicPrefix.oriented (a+b)%32 at e
    rw [low,low,x,y] at e
    omega
  · intro j small
    obtain ⟨left,right⟩:=read 384 j (by decide) (by omega)
    exact left.trans right.symm

/-- One public bit beyond the grid modulus can be essential even when every
proper numerator is measured. These prime products differ by 128 in sum. -/
theorem public_bit : (13*5)%384=(13*389)%384 ∧ (13*5)%768≠(13*389)%768 ∧
    TripledDyadicPrefix.oriented (13+5)=18 ∧ TripledDyadicPrefix.oriented (13+389)=146 ∧
    ∀ j<384,observation (13*5) j=observation (13*389) j := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  intro j small
  have eq : raw 384 13 389 j=raw 384 13 5 j :=
    DyadicParityLaneCollapse.reduce_factors (by decide : 0<384) (by decide) (by decide : Odd 13) (by decide : Odd 389) j
  unfold observation
  rw [TripledDyadicPrefix.actual (p:=13) (q:=5) (by norm_num) (by norm_num) (by decide) small,
    TripledDyadicPrefix.actual (p:=13) (q:=389) (by norm_num) (by norm_num) (by decide) small]
  exact congrArg (fun x : ℕ => (x:ZMod 2)) eq.symm

end PrimeFactors.ThreeDyadicSignedByte
