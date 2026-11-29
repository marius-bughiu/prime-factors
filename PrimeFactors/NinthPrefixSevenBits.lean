import PrimeFactors.NinthPrefixRecovery
import PrimeFactors.ShortPrefixFifthBit
import PrimeFactors.DyadicPrefixSignedSum

/-! # The same observation window suffices for seven oriented sum bits

The signed sum modulo 32 identifies the odd midpoint's square modulo 32.
This substitutes for the parity at the first eighth in the 128-residue
formula. The remaining parity at the first sixteenth belongs to every
sparse menu of the first-ninth refinement. -/

namespace PrimeFactors.NinthPrefixSevenBits

open NinthPrefixRefinement JacobiEighthParity
open DyadicPrefixSignedSum (reading digit correction rootSum)

private theorem square_fifth (s : ℕ) (even : s%2=0) :
    (s/2)^2%32=(oriented s/2)^2%32 := by
  let r:=s%32
  let u:=s/32
  have split : s/2=r/2+16*u := by dsimp [r,u]; omega
  have sq : (s/2)^2%32=(r/2)^2%32 := by
    rw [split,show (r/2+16*u)^2=(r/2)^2+32*((r/2)*u+8*u^2) by ring,Nat.add_mul_mod_self_left]
  have val : oriented s=oriented r := by
    dsimp [r,oriented]
    simp only [Nat.mod_mod,Nat.mod_mod_of_dvd _ (by decide : 8∣32)]
  have tab : ∀ x : Fin 32,x.val%2=0 → (x.val/2)^2%32=(oriented x.val/2)^2%32 := by decide +kernel
  rw [sq,val]
  exact tab ⟨r,Nat.mod_lt _ (by decide)⟩ (by dsimp [r]; omega)

/-- The midpoint-square correction from the supplied fifth-bit result and
the one-sixteenth parity. -/
noncomputable def substitute (n s : ℕ) (f : ZMod 2) : ℕ :=
  if (s/2)^2%32≠n%32 then 16 else if f≠digit n 4 then 64 else 0

private theorem corrected {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (one : (p*q)%8=1) :
    correction (p*q) (reading (p*q) 3) (reading (p*q) 4)=
      substitute (p*q) (oriented (p+q)) (reading (p*q) 4) := by
  let n:=p*q
  have odd:=Nat.odd_mul.mp (Nat.odd_iff.mpr (show (p*q)%2=1 by omega))
  have ev : (p+q)%2=0 := by have hp:=Nat.odd_iff.mp odd.1; have hq:=Nat.odd_iff.mp odd.2; omega
  have square:=square_fifth (p+q) ev
  have full:=DyadicPrefixSignedSum.recover pp qp ne one
  have shrunk := (show ((p+q)/2)^2≡n+correction n (reading n 3) (reading n 4) [MOD 128] from full.1).of_dvd
    (by decide : 32∣128)
  change ((p+q)/2)^2%32=(n+correction n (reading n 3) (reading n 4))%32 at shrunk
  change correction n (reading n 3) (reading n 4)=substitute n (oriented (p+q)) (reading n 4)
  rw [square] at shrunk
  dsimp only [correction,substitute] at shrunk ⊢
  split_ifs at * <;> omega

/-- The actual 128-residue decoder requires only the oriented sum modulo 32,
the low product bits and the parity through `floor(N/16)`. -/
theorem upgrade {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (one : (p*q)%8=1) :
    DyadicPrefixSignedSum.oriented (p+q)=rootSum (p*q) (substitute (p*q) (oriented (p+q)) (reading (p*q) 4)) := by
  rw [←corrected pp qp ne one]
  exact (DyadicPrefixSignedSum.recover pp qp ne one).2

private theorem root64 {n m c d : ℕ} (nm : n≡m [MOD 64]) (cd : c≡d [MOD 64]) :
    rootSum n c≡rootSum m d [MOD 64] := by
  have sub : 64∣128 := by decide
  have rem:=(((Nat.mod_modEq n 128).of_dvd sub).trans (nm.trans ((Nat.mod_modEq m 128).of_dvd sub).symm)).add cd
  let t:=(n%128+c)/8
  let u:=(m%128+d)/8
  have eq : t≡u [MOD 8] := by
    have h:=congrArg (·/8) (show (n%128+c)%(8*8)=(m%128+d)%(8*8) from rem)
    simpa only [Nat.mod_mul_right_div_self] using h
  have qd : 112*t^2≡112*u^2 [MOD 64] := by
    simpa only [←Nat.mul_assoc,Nat.reduceMul] using ((eq.pow 2).mul_left' 8).mul_left 14
  have ans:=((eq.mul_left' 8).add_left 2).add qd
  change ((2+8*t+112*t^2)%128)%64=((2+8*u+112*u^2)%128)%64
  simpa only [Nat.mod_mod_of_dvd _ sub] using ans

/-- An explicit six-bit decoder has no prefix reading beyond the fifth-bit
answer. The even-gap corrections zero and 64 coincide at this precision. -/
theorem upgrade64 {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (pq : p≠q) (one : (p*q)%8=1) :
    DyadicPrefixSignedSum.oriented (p+q) ≡ rootSum ((p*q)%64)
      (if (oriented (p+q)/2)^2%32≠(p*q)%32 then 16 else 0) [MOD 64] := by
  rw [upgrade pp qp pq one]
  apply root64 (Nat.mod_modEq _ _).symm
  dsimp only [substitute]
  split_ifs <;> decide

/-- Modulo 64, the fifth-bit answer and six product bits suffice without
another measured parity. -/
theorem six_from_five {p q a b : ℕ} (pp : p.Prime) (qp : q.Prime) (pq : p≠q)
    (ap : a.Prime) (bp : b.Prime) (ab : a≠b) (one : (p*q)%8=1) (prod : p*q≡a*b [MOD 64])
    (same : oriented (p+q)=oriented (a+b)) :
    DyadicPrefixSignedSum.oriented (p+q)≡DyadicPrefixSignedSum.oriented (a+b) [MOD 64] := by
  have one' : (a*b)%8=1 := Eq.trans (prod.of_dvd (by decide : 8∣64)).symm one
  have n32 : (p*q)%32=(a*b)%32 := prod.of_dvd (by decide : 32∣64)
  rw [upgrade pp qp pq one,upgrade ap bp ab one',same]
  apply root64 prod
  simp only [substitute,n32]
  split_ifs <;> decide

/-- The numerator representing 1/16 is present at every depth. -/
theorem sixteenth_mem (k : ℕ) : 4*2^k∈menu k := by
  apply Finset.mem_insert_of_mem
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 4*2^(k+1)=2*(4*2^k) by rw [pow_succ]; ring]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,ih,rfl⟩))

private theorem sixteenth (k N : ℕ) : (characterSum N ((4*2^k)*N/width k):ZMod 2)=reading N 4 := by
  change (characterSum N ((4*2^k)*N/width k):ZMod 2)=(characterSum N (N/16):ZMod 2)
  rw [show width k=(4*2^k)*16 by dsimp [width]; ring,Nat.mul_div_mul_left _ _ (by positivity)]

/-- The existing menu identifies six signed-sum bits with public `N mod W`. -/
theorem measured64 {k p q a b : ℕ} (pp : p.Prime) (qp : q.Prime) (pq : p≠q)
    (ap : a.Prime) (bp : b.Prime) (ab : a≠b) (one : (p*q)%8=1) (prod : p*q≡a*b [MOD width k])
    (same : ∀ j∈menu k,(characterSum (p*q) (j*(p*q)/width k):ZMod 2)=
      (characterSum (a*b) (j*(a*b)/width k):ZMod 2)) :
    DyadicPrefixSignedSum.oriented (p+q)≡DyadicPrefixSignedSum.oriented (a+b) [MOD 64] :=
  six_from_five pp qp pq ap bp ab one (prod.of_dvd (dvd_mul_right ..))
    (NinthPrefixRecovery.measured pp qp pq ap bp ab one prod same)

/-- The same measured menu identifies seven signed-sum bits. Public bits
must cover modulus 128 and the chosen grid width. -/
theorem measured128 {k p q a b : ℕ} (pp : p.Prime) (qp : q.Prime) (pq : p≠q)
    (ap : a.Prime) (bp : b.Prime) (ab : a≠b) (one : (p*q)%8=1)
    (prod : p*q≡a*b [MOD Nat.lcm 128 (width k)])
    (same : ∀ j∈menu k,(characterSum (p*q) (j*(p*q)/width k):ZMod 2)=
      (characterSum (a*b) (j*(a*b)/width k):ZMod 2)) :
    DyadicPrefixSignedSum.oriented (p+q)=DyadicPrefixSignedSum.oriented (a+b) := by
  have grid:=prod.of_dvd (Nat.dvd_lcm_right ..)
  have bits:=prod.of_dvd (Nat.dvd_lcm_left ..)
  have n32 : (p*q)%32=(a*b)%32 := bits.of_dvd (by decide : 32∣128)
  have d4 : digit (p*q) 4=digit (a*b) 4 := (ZMod.natCast_eq_natCast_iff ..).mpr
    (show (p*q)/16%2=(a*b)/16%2 by omega)
  have first:=NinthPrefixRecovery.measured pp qp pq ap bp ab one grid same
  have other:=same _ (sixteenth_mem k)
  rw [sixteenth,sixteenth] at other
  have one' : (a*b)%8=1 := Eq.trans (bits.of_dvd (by decide : 8∣128)).symm one
  rw [upgrade pp qp pq one,upgrade ap bp ab one',first,other]
  simp only [substitute,n32,d4,rootSum,show (p*q)%128=(a*b)%128 from bits]

/-- At the last grid point below one ninth every observation can agree,
even with the larger public modulus used for seven bits. The discrepancy
already occurs in the low five bits of the canonically oriented sums. -/
theorem sharp (k B : ℕ) :
    ∃ p q a b : ℕ, B<p ∧ p<q ∧ B<a ∧ a<b ∧ p.Prime ∧ q.Prime ∧ a.Prime ∧ b.Prime ∧
      p*q≡9 [MOD Nat.lcm 128 (width k)] ∧ a*b≡9 [MOD Nat.lcm 128 (width k)] ∧
      DyadicPrefixSignedSum.oriented (p+q)%32=10 ∧ DyadicPrefixSignedSum.oriented (a+b)%32=26 ∧
      ∀ j≤width k/9,(characterSum (p*q) (j*(p*q)/width k):ZMod 2)=
        (characterSum (a*b) (j*(a*b)/width k):ZMod 2) := by
  have pow : width k=2^(k+6) := by dsimp [width]; rw [pow_add]; ring
  have co : Nat.Coprime 3 (width k) := pow ▸ (by decide : Nat.Coprime 3 2).pow_right _
  obtain ⟨p,q,a,b,pg,pq,ag,ab,pp,qp,ap,bp,pc,ac,ss,tt,read⟩:=
    ShortPrefixFifthBit.short {width k} (fun d hd=>by simpa only [Finset.mem_singleton.mp hd] using co) (k+2) B
  have toPublic : Nat.lcm 128 (width k) ∣ 2^(k+2+5) := Nat.lcm_dvd
    (pow_dvd_pow 2 (by omega : 7≤k+2+5)) (by rw [pow]; exact pow_dvd_pow 2 (by omega))
  have nondiv : ¬9∣width k := by
    intro h
    have e : 3∣width k := (by decide : 3∣9).trans h
    exact (by decide : ¬3∣1) (by simpa using co.dvd_of_dvd_mul_left (by simpa using e : 3∣width k*1))
  have rem : width k%9≠0 := fun h=>nondiv (Nat.dvd_of_mod_eq_zero h)
  refine ⟨p,q,a,b,pg,pq,ag,ab,pp,qp,ap,bp,pc.of_dvd toPublic,ac.of_dvd toPublic,?_,?_,?_⟩
  · simp only [DyadicPrefixSignedSum.oriented,show (p+q)%8=2 by omega,if_true]; omega
  · simp only [DyadicPrefixSignedSum.oriented,show (a+b)%8≠2 by omega,if_false]; omega
  · intro j small
    obtain ⟨x,y⟩:=read (width k) (Finset.mem_singleton_self _) j (by omega)
    exact x.trans y.symm

/-- At the initial width, the seventh public bit matters. These two small
prime products have identical proper prefix parities on the entire grid. -/
theorem missing_product_bit : (17*41)%64=(17*233)%64 ∧ (17*41)%128≠(17*233)%128 ∧
    DyadicPrefixSignedSum.oriented (17+41)=58 ∧ DyadicPrefixSignedSum.oriented (17+233)=122 ∧
    ∀ j<64,(characterSum (17*41) (j*(17*41)/64):ZMod 2)=(characterSum (17*233) (j*(17*233)/64):ZMod 2) := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  intro j bound
  have eq : TripledDyadicPrefix.raw j 64 17 233=TripledDyadicPrefix.raw j 64 17 41 :=
    DyadicParityLaneCollapse.reduce_factors (by decide) (by decide) (by decide : Odd 17) (by decide : Odd 233) j
  rw [TripledDyadicPrefix.actual (p:=17) (q:=41) (by decide) (by decide) (by decide) bound,
    TripledDyadicPrefix.actual (p:=17) (q:=233) (by norm_num) (by norm_num) (by decide) bound,eq]

end PrimeFactors.NinthPrefixSevenBits
