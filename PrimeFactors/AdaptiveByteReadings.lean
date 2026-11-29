import PrimeFactors.ThirtySecondSumMenu
import PrimeFactors.ShortPrefixFifthBit

/-! # Two adaptive prefix parities for the signed low byte

The first query is always the fourth point on the width-32 grid. The public
remainder and its answer choose one further numerator, at most five. -/

namespace PrimeFactors.AdaptiveByteReadings

open Finset JacobiEighthParity
open NinthPrefixRefinement (raw)
open private PrimeFactors.TripledDyadicPrefix.signed PrimeFactors.TripledDyadicPrefix.residual
  PrimeFactors.TripledDyadicPrefix.raw_reduce PrimeFactors.TripledDyadicPrefix.equal_low from PrimeFactors.TripledDyadicPrefix
open private PrimeFactors.ShortPrefixFifthBit.realize from PrimeFactors.ShortPrefixFifthBit

/-- The second numerator as a function of the public product and first bit. -/
def next (n first : ℕ) :=
  if n%32=1 then (if first=0 then 2 else 1)
  else if n%32=9 then (if first=0 then 1 else 2)
  else if n%32=17 then (if first=0 then 2 else 5)
  else (if first=0 then 3 else 2)

theorem next_le (n first : ℕ) : next n first≤5 := by
  unfold next; split_ifs <;> decide

/-- The first answer has weight two, and the selected second answer weight one. -/
def transcript (p q : ℕ) :=
  let first:=raw 32 p q 4
  2*first + raw 32 p q (next (p*q) first)

private def pick (a b c d k : ℕ) := match k with | 0=>a | 1=>b | 2=>c | _=>d

/-- Offset of the oriented sum from the public product modulo 256. -/
def offset (n code : ℕ) :=
  if n%64=1 then pick 1 65 209 81 code
  else if n%64=9 then pick 1 129 241 49 code
  else if n%64=17 then pick 1 193 145 17 code
  else if n%64=25 then pick 1 129 49 241 code
  else if n%64=33 then pick 1 65 81 209 code
  else if n%64=41 then pick 1 129 113 177 code
  else if n%64=49 then pick 1 193 17 145 code
  else pick 1 129 177 113 code

def value (n code : ℕ) := (n%256+offset n code)%256

private theorem table : ∀ (a : Fin 64) (v : Fin 8),
    let b:=a.val%8+8*v.val
    let n:=a.val*b
    n%8=1 → PrimeFactors.TripledDyadicPrefix.signed (a.val+b)-(n:ℤ)≡(offset n (transcript a.val b):ℕ) [ZMOD 256] := by decide +kernel

private theorem next_congr {p q : ℕ} (h : p≡q [MOD 32]) (first : ℕ) : next p first=next q first := by
  unfold next; rw [show p%32=q%32 from h]

private theorem transcript_congr {p q a b : ℕ} (pa : p≡a [MOD 64]) (qb : q≡b [MOD 64]) :
    transcript p q=transcript a b := by
  have col (j : ℕ) : raw 32 p q j=raw 32 a b j := by
    dsimp only [raw]
    rw [PrimeFactors.TripledDyadicPrefix.raw_reduce (by decide : 32*2∣64) j p q,
      show p%64=a%64 from pa,show q%64=b%64 from qb]
    exact (PrimeFactors.TripledDyadicPrefix.raw_reduce (by decide : 32*2∣64) j a b).symm
  simp only [transcript,col,next_congr ((pa.mul qb).of_dvd (by decide : 32∣64))]

/-- The two answers determine the signed sum for all eligible integer pairs. -/
theorem decode {p q : ℕ} (one : (p*q)%8=1) : TripledDyadicPrefix.oriented (p+q)=value (p*q) (transcript p q) := by
  let a : Fin 64 := ⟨p%64,Nat.mod_lt _ (by decide)⟩
  let b:=q%64
  let v : Fin 8 := ⟨b/8,by dsimp [b]; omega⟩
  have same:=PrimeFactors.TripledDyadicPrefix.equal_low p q one
  have eq : a.val%8+8*v.val=b := by dsimp [a,b,v]; omega
  have t:=table a v
  dsimp only at t
  rw [eq] at t
  have prod : (p*q)%64=(a.val*b)%64 := Nat.mul_mod ..
  have data : transcript p q=transcript a.val b :=
    transcript_congr (Nat.mod_modEq p 64).symm (Nat.mod_modEq q 64).symm
  have hz:=(PrimeFactors.TripledDyadicPrefix.residual p q one).trans (t (by omega))
  have full:=Int.natCast_modEq_iff.mpr (Nat.mod_modEq (p*q) 256)
  have result:=hz.add full.symm
  rw [sub_add_cancel,add_comm (offset _ _ : ℤ)] at result
  change (PrimeFactors.TripledDyadicPrefix.signed (p+q)%256).toNat=_
  have off : offset (a.val*b) (transcript a.val b)=offset (p*q) (transcript p q) := by
    unfold offset; rw [prod,data]
  unfold value
  rw [off] at result
  change PrimeFactors.TripledDyadicPrefix.signed (p+q)%256=(_+_:ℤ)%256 at result
  omega

/-- Inclusive Jacobi prefix parity at a width-32 numerator. -/
noncomputable def reading (n j : ℕ) : ℕ := (characterSum n (j*n/32):ZMod 2).val

private theorem actual {p q j : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (proper : j<32) :
    reading (p*q) j=raw 32 p q j := by
  rw [reading,TripledDyadicPrefix.actual pp qp ne proper,ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

def choice (n : ℕ) (read : ℕ → ℕ) := 2*read 4+read (next n (read 4))

/-- The low byte from the public remainder and two actual inclusive readings.
The second numerator may precede the first when scanning the prefixes in order. -/
theorem measured {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (one : (p*q)%8=1) :
    TripledDyadicPrefix.oriented (p+q)=value ((p*q)%256) (choice ((p*q)%256) (reading (p*q))) := by
  rw [decode one]
  have lo : (p*q)%256≡p*q [MOD 32] := (Nat.mod_modEq ..).of_dvd (by decide)
  simp only [choice,transcript,actual pp qp ne (by decide : 4<32),next_congr lo]
  rw [actual pp qp ne (by have h:=next_le (p*q) (raw 32 p q 4); omega)]
  simp only [value,offset,Nat.mod_mod,Nat.mod_mod_of_dvd _ (by decide : 64∣256)]

/-- All putative answers for a public product class, one per transcript. -/
noncomputable def answers (n : ℕ) : Finset ℕ := (range 4).image (value n)

private theorem value_congr {n m : ℕ} (h : n≡m [MOD 256]) (k : ℕ) : value n k=value m k := by
  unfold value offset
  rw [show n%256=m%256 from h,show n%64=m%64 from h.of_dvd (by decide)]

private theorem catalog {n : ℕ} (one : n%8=1) : ∃ z : Fin 32,n%256=8*z.val+1 := by
  refine ⟨⟨n%256/8,by omega⟩,?_⟩; dsimp only; omega

/-- Exactly four distinct signed sums occur in each of the 32 admitted classes. -/
theorem card_answers {n : ℕ} (one : n%8=1) : (answers n).card=4 := by
  obtain ⟨z,h⟩:=catalog one
  have tab : ∀ i : Fin 32,(answers (8*i.val+1)).card=4 := by decide +kernel
  have hv : value n=value (8*z.val+1) := by
    rw [←h]; exact funext (value_congr (Nat.mod_modEq n 256).symm)
  simpa only [answers,hv] using tab z

private def x (a : Fin 8) := 4*a.val+1
private def inv (a : Fin 8) := match a.val with
  | 0=>1 | 1=>205 | 2=>57 | 3=>197 | 4=>241 | 5=>61 | 6=>41 | _=>53
private def y (n : ℕ) (a : Fin 8) := (n%256*inv a)%256
private def label (n : ℕ) (a : Fin 8) := transcript (x a) (y n a)
private def lane (n j : ℕ) (a : Fin 8) := raw 32 (x a) (y n a) j

private theorem row_spec {n : ℕ} (one : n%8=1) (a : Fin 8) :
    (x a).Coprime 256 ∧ (y n a).Coprime 256 ∧ x a*y n a≡n [MOD 256] := by
  have tab : ∀ z : Fin 32,∀ i : Fin 8,
      let r:=8*z.val+1
      (x i).Coprime 256 ∧ (y r i).Coprime 256 ∧ (x i*y r i)%256=r := by decide +kernel
  obtain ⟨z,h⟩:=catalog one
  have hr : (8*z.val+1)%256=8*z.val+1 := Nat.mod_eq_of_lt (by omega)
  have yy : y n a=y (8*z.val+1) a := by dsimp only [y]; rw [h,hr]
  change _ ∧ _ ∧ _%256=n%256
  rw [yy,h]; exact tab z a

private theorem label_surjects {n : ℕ} (one : n%8=1) (i : Fin 4) : ∃ a : Fin 8,label n a=i.val := by
  have tab : ∀ z : Fin 32,∀ k : Fin 4,∃ a : Fin 8,label (8*z.val+1) a=k.val := by decide +kernel
  obtain ⟨z,h⟩:=catalog one
  have hr : (8*z.val+1)%256=8*z.val+1 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨a,got⟩:=tab z i
  refine ⟨a,?_⟩; simpa only [label,y,h,hr] using got

private theorem prime_row {n : ℕ} (one : n%8=1) (a : Fin 8) (B : ℕ) :
    ∃ p q : ℕ,B<p ∧ p<q ∧ p.Prime ∧ q.Prime ∧ p*q≡n [MOD 256] ∧
      transcript p q=label n a ∧ ∀ j<32,reading (p*q) j=lane n j a := by
  obtain ⟨cx,cy,prod⟩:=row_spec one a
  obtain ⟨p,q,big,lt,pp,qp,pc,qc⟩:=PrimeFactors.ShortPrefixFifthBit.realize (T:=256) (x a) (y n a) B cx cy
  have px:=pc.of_dvd (by decide : 64∣256)
  have qy:=qc.of_dvd (by decide : 64∣256)
  refine ⟨p,q,big,lt,pp,qp,(pc.mul qc).trans prod,transcript_congr px qy,?_⟩
  intro j proper
  rw [actual pp qp lt.ne proper]
  dsimp only [raw,lane]
  rw [PrimeFactors.TripledDyadicPrefix.raw_reduce (by decide : 32*2∣64) j p q,
    show p%64=(x a)%64 from px,show q%64=(y n a)%64 from qy]
  exact (PrimeFactors.TripledDyadicPrefix.raw_reduce (by decide : 32*2∣64) j (x a) (y n a)).symm

/-- Every one of the four possibilities occurs on arbitrarily large distinct
primes, and every eligible prime product gives one of the four. -/
theorem attainable {n : ℕ} (one : n%8=1) (s B : ℕ) : s∈answers n ↔
    ∃ p q : ℕ,B<p ∧ p<q ∧ p.Prime ∧ q.Prime ∧ p*q≡n [MOD 256] ∧ TripledDyadicPrefix.oriented (p+q)=s := by
  constructor
  · intro hs
    obtain ⟨k,small,rfl⟩:=mem_image.mp hs
    obtain ⟨a,ha⟩:=label_surjects one ⟨k,mem_range.mp small⟩
    obtain ⟨p,q,big,lt,pp,qp,prod,hk,_⟩:=prime_row one a B
    refine ⟨p,q,big,lt,pp,qp,prod,?_⟩
    rw [decode (Eq.trans (prod.of_dvd (by decide : 8∣256)) one),hk,ha,value_congr prod]
  · rintro ⟨p,q,_,_,_,_,prod,rfl⟩
    rw [decode (Eq.trans (prod.of_dvd (by decide : 8∣256)) one),value_congr prod]
    apply mem_image_of_mem
    have bit (j : ℕ) : raw 32 p q j<2 := Nat.mod_lt _ (by decide)
    apply mem_range.mpr
    dsimp only [transcript]; have a:=bit 4; have b:=bit (next (p*q) (raw 32 p q 4)); omega

/-- Possible sums on one branch, among a set of genuinely attainable rows. -/
noncomputable def branch (n j bit : ℕ) : Finset ℕ :=
  ((univ : Finset (Fin 8)).filter (fun a=>lane n j a=bit)).image (fun a=>value n (label n a))

private theorem splits : ∀ z : Fin 32,∀ j : Fin 32,
    let n:=8*z.val+1
    ((branch n j 0).card≤2 ∧ (branch n j 1).card≤2 ↔ j.val%8=4) ∧
      (j.val%8=4 → ∀ a : Fin 8,lane n j a=lane n 4 a) := by decide +kernel

private theorem split_cases {n : ℕ} (one : n%8=1) (j : Fin 32) :
    ((branch n j 0).card≤2 ∧ (branch n j 1).card≤2 ↔ j.val%8=4) ∧
    (j.val%8=4 → ∀ a : Fin 8,lane n j a=lane n 4 a) := by
  obtain ⟨z,h⟩:=catalog one
  have hr : (8*z.val+1)%256=8*z.val+1 := Nat.mod_eq_of_lt (by omega)
  have lo : n%64=(8*z.val+1)%64 := by omega
  simpa only [branch,lane,label,y,value,offset,h,hr,lo] using splits z j

/-- Every first numerator outside this residue class leaves at least three
attainable outputs on one branch, beyond the capacity of one further bit. -/
theorem only_first {n : ℕ} (one : n%8=1) (j : Fin 32) :
    ((branch n j 0).card≤2 ∧ (branch n j 1).card≤2) ↔ j.val%8=4 := (split_cases one j).1

private theorem capacity {n : ℕ} (j k : Fin 32) (g : ℕ → ℕ → ℕ)
    (works : ∀ a,value n (label n a)=g (lane n j a) (lane n k a)) (bit : ℕ) :
    (branch n j bit).card≤2 := by
  apply (card_le_card (t:={g bit 0,g bit 1}) ?_).trans card_le_two
  intro s h
  obtain ⟨a,mem,rfl⟩:=mem_image.mp h
  have r:=(mem_filter.mp mem).2
  have bound : lane n k a<2 := Nat.mod_lt _ (by decide)
  rw [works a,r]
  rcases (by omega : lane n k a=0 ∨ lane n k a=1) with ha|ha <;> simp [ha]

/-- No two preselected proper width-32 sites work, even in a single known
public class. The obstruction persists beyond any bound on the smaller prime. -/
theorem no_fixed_two {n : ℕ} (one : n%8=1) (j k : Fin 32) (B : ℕ) (guess : ℕ → ℕ → ℕ) :
    ¬∀ p q : ℕ,B<p → p<q → p.Prime → q.Prime → p*q≡n [MOD 256] →
      TripledDyadicPrefix.oriented (p+q)=guess (reading (p*q) j) (reading (p*q) k) := by
  intro fixed
  have works (a : Fin 8) : value n (label n a)=guess (lane n j a) (lane n k a) := by
    obtain ⟨p,q,big,lt,pp,qp,prod,tag,cols⟩:=prime_row one a B
    have result:=fixed p q big lt pp qp prod
    simpa only [decode (Eq.trans (prod.of_dvd (by decide : 8∣256)) one),value_congr prod,tag,cols j j.isLt,cols k k.isLt] using result
  have first:=(split_cases one j).1.mp ⟨capacity j k guess works 0,capacity j k guess works 1⟩
  have swap (a : Fin 8) : value n (label n a)=(fun v w=>guess w v) (lane n k a) (lane n j a) := works a
  have second:=(split_cases one k).1.mp ⟨capacity k j (fun v w=>guess w v) swap 0,capacity k j (fun v w=>guess w v) swap 1⟩
  have bound : (answers n).card≤2 := by
    apply (card_le_card (t:={guess 0 0,guess 1 1}) ?_).trans card_le_two
    intro s hs
    obtain ⟨i,mem,rfl⟩:=mem_image.mp hs
    obtain ⟨a,e⟩:=label_surjects one ⟨i,mem_range.mp mem⟩
    change label n a=i at e
    rw [←e,works a,(split_cases one j).2 first a,(split_cases one k).2 second a]
    have small : lane n 4 a<2 := Nat.mod_lt _ (by decide)
    rcases (by omega : lane n 4 a=0 ∨ lane n 4 a=1) with h|h <;> simp [h]
  rw [card_answers one] at bound; omega

/-- Minimum last numerator when the number of queries is unrestricted. -/
def endpoint (n : ℕ) := if n%32=1 ∨ n%32=25 then 3 else if n%32=17 then 5 else 4

theorem endpoint_bounds (n : ℕ) : 3≤endpoint n ∧ endpoint n≤5 := by
  unfold endpoint; split <;> first | decide | (split <;> decide)

/-- In the two classes allowing a stop at 3, three earlier bits replace the
query at 4. A three-bit word is indexed in increasing numerator order. -/
def shortChoice (n : ℕ) (read : ℕ → ℕ) :=
  let word:=read 1+2*read 2+4*read 3
  if n%32=1 then (if word=1 then 3 else if word=4 then 2 else if word=7 then 1 else 0)
  else if n%32=25 then (if word=1 then 2 else if word=2 ∨ word=7 then 3 else if word=4 then 1 else 0)
  else choice n read

/-- Later points cannot change the three- or two-reading decoder. -/
theorem short_cost (n : ℕ) {f g : ℕ → ℕ} (same : ∀ j≤endpoint n,f j=g j) : shortChoice n f=shortChoice n g := by
  have lo:=(endpoint_bounds n).1
  have firsts : f 1+2*f 2+4*f 3=g 1+2*g 2+4*g 3 := by rw [same 1 (by omega),same 2 (by omega),same 3 lo]
  simp only [shortChoice,firsts]
  split <;> first | rfl | skip
  split <;> first | rfl | skip
  rename_i h25
  have four : 4≤endpoint n := by unfold endpoint; split <;> first | omega | (split <;> decide)
  have bound : next n (g 4)≤endpoint n := by
    by_cases h : n%32=17
    · have he : endpoint n=5 := by simp [endpoint,h]
      rw [he]; exact next_le ..
    · apply (show next n (g 4)≤4 from ?_).trans four
      unfold next; split_ifs <;> omega
  simp only [choice,same 4 four,same _ bound]

private theorem early_raw {p q : ℕ} (one : (p*q)%8=1) : shortChoice (p*q) (raw 32 p q)=transcript p q := by
  have tab : ∀ a : Fin 64,∀ v : Fin 8,
      let b:=a.val%8+8*v.val
      (a.val*b)%8=1 → shortChoice (a.val*b) (raw 32 a.val b)=transcript a.val b := by decide +kernel
  let a : Fin 64 := ⟨p%64,Nat.mod_lt _ (by decide)⟩
  let b:=q%64
  let v : Fin 8 := ⟨b/8,by dsimp [b]; omega⟩
  have eq : a.val%8+8*v.val=b := by have := PrimeFactors.TripledDyadicPrefix.equal_low p q one; dsimp [a,b,v]; omega
  have h:=tab a v
  dsimp only at h; rw [eq] at h
  have pc : p≡a.val [MOD 64] := (Nat.mod_modEq ..).symm
  have qc : q≡b [MOD 64] := (Nat.mod_modEq ..).symm
  have prod : (p*q)%32=(a.val*b)%32 := (pc.mul qc).of_dvd (by decide)
  have col : raw 32 p q=raw 32 a.val b := by
    funext j; exact PrimeFactors.TripledDyadicPrefix.raw_reduce (by decide : 32*2∣64) j p q
  rw [col]
  simpa only [shortChoice,choice,prod,next_congr (show p*q≡a.val*b [MOD 32] from prod),transcript_congr pc qc] using h (by omega)

/-- The signed byte from a decoder reaching only the stated endpoint. -/
theorem early_measured {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (one : (p*q)%8=1) :
    TripledDyadicPrefix.oriented (p+q)=value (p*q) (shortChoice (p*q) (reading (p*q))) := by
  rw [decode one,←early_raw one,short_cost (p*q) (f:=reading (p*q)) (g:=raw 32 p q) (fun j hj=>actual pp qp ne (by have h:=(endpoint_bounds (p*q)).2; omega))]

/-- Before the class-specific endpoint, even all available readings can agree
for two genuine products in the same public class with unequal signed bytes. -/
theorem endpoint_needed {n : ℕ} (one : n%8=1) (B : ℕ) : ∃ p q u v : ℕ,
    B<p ∧ p<q ∧ B<u ∧ u<v ∧ p.Prime ∧ q.Prime ∧ u.Prime ∧ v.Prime ∧ p*q≡n [MOD 256] ∧ u*v≡n [MOD 256] ∧
    TripledDyadicPrefix.oriented (p+q)≠TripledDyadicPrefix.oriented (u+v) ∧
    ∀ j<endpoint n,reading (p*q) j=reading (u*v) j := by
  have tab : ∀ z : Fin 32, ∃ a b : Fin 8,
      let r:=8*z.val+1
      value r (label r a)≠value r (label r b) ∧ ∀ j : Fin 5,j.val<endpoint r → lane r j a=lane r j b := by decide +kernel
  obtain ⟨z,h⟩:=catalog one
  have hr : (8*z.val+1)%256=8*z.val+1 := Nat.mod_eq_of_lt (by omega)
  have h64 : n%64=(8*z.val+1)%64 := by omega
  have h32 : n%32=(8*z.val+1)%32 := by omega
  obtain ⟨a,b,hne,cols⟩:=tab z
  have bad : value n (label n a)≠value n (label n b) := by simpa only [label,value,offset,y,h,hr,h64] using hne
  obtain ⟨p,q,big,lt,pp,qp,pc,pt,pr⟩:=prime_row one a B
  obtain ⟨u,v,big',lt',up,vp,uc,ut,ur⟩:=prime_row one b B
  refine ⟨p,q,u,v,big,lt,big',lt',pp,qp,up,vp,pc,uc,?_,?_⟩
  · rwa [decode (Eq.trans (pc.of_dvd (by decide : 8∣256)) one),decode (Eq.trans (uc.of_dvd (by decide : 8∣256)) one),value_congr pc,value_congr uc,pt,ut]
  · intro j hj
    have small : j<5 := hj.trans_le (endpoint_bounds n).2
    rw [pr j (by omega),ur j (by omega)]
    have he : endpoint n=endpoint (8*z.val+1) := by unfold endpoint; rw [h32]
    simpa only [lane,y,h,hr] using cols ⟨j,small⟩ (he ▸ hj)

end PrimeFactors.AdaptiveByteReadings
