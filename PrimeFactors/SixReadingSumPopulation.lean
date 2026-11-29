import PrimeFactors.PrimeGridSignatureClasses

/-! # Exact size of the modular sum menu before and after six measurements

The free choices here are arbitrary odd residues. Each listed representative
has an explicit partner at the fixed product residue modulo 512. -/

namespace PrimeFactors.SixReadingSumPopulation

open Finset PrimeGridSignatureClasses
open private PrimeFactors.PrimeGridSignatureClasses.sum_relation PrimeFactors.PrimeGridSignatureClasses.lookup
  from PrimeFactors.PrimeGridSignatureClasses

noncomputable section

/-- A permitted public product modulo 512. -/
noncomputable def product (n : Fin 64) := 1+8*n.val
private noncomputable def publicClass (n : Fin 64) : Fin 8 := ⟨n.val%8,Nat.mod_lt _ (by decide)⟩
noncomputable def slot (p : ℕ) : Fin 32 := ⟨p%64/2,by have := Nat.mod_lt p (by decide : 0<64); omega⟩
private noncomputable def labelAt (n : Fin 64) (i : Fin 32) := residueLabel (publicClass n) i

/-- Sum corresponding to one small odd representative, at the full modulus. -/
noncomputable def sumAt (n : Fin 64) (i : Fin 32) : ℕ :=
  let r:=representative i
  (r^127*(r^2+product n))%512

/-- The sums arising from the selected lower factor residues. -/
noncomputable def choices (n : Fin 64) (I : Finset (Fin 32)) : Finset ℕ := I.image (sumAt n)

noncomputable def byLabel (n : Fin 64) (l : Fin 8) := univ.filter fun i => labelAt n i=l
noncomputable def signedLabel (n : Fin 64) (l : Fin 8) (high : Bool) :=
  (byLabel n l).filter fun i => representative i%4=(if high then 3 else 1)

private theorem small (i : Fin 32) : representative i<64 := by
  have := i.isLt
  dsimp [representative]
  omega

private theorem slot_rep (i : Fin 32) : slot (representative i)=i := by
  apply Fin.ext
  simp only [slot,Nat.mod_eq_of_lt (small i),representative]
  omega

private theorem units : ∀ i : Fin 32, (representative i)^128≡1 [MOD 512] := by decide +kernel

private theorem same8 {p q : ℕ} (one : p*q%8=1) : p%8=q%8 := by
  have table : ∀ a b : Fin 8,(a.val*b.val)%8=1 → a.val=b.val := by decide
  exact table ⟨_,Nat.mod_lt p (by decide)⟩ ⟨_,Nat.mod_lt q (by decide)⟩
    ((Nat.mul_mod p q 8).symm.trans one)

private theorem choose_sum {p q : ℕ} (n : Fin 64) (prod : p*q≡product n [MOD 512]) :
    (p+q)%512=sumAt n (slot p) := by
  have one : p*q%8=1 := by
    have h := prod.of_dvd (by decide : 8∣512)
    change p*q%8=(1+8*n.val)%8 at h
    omega
  have o : p%2=1 := Nat.odd_iff.mp (Nat.odd_mul.mp (Nat.odd_iff.mpr
    ((Nat.mod_mod_of_dvd _ (by decide : 2∣8)).symm.trans (by rw [one])))).1
  have same := same8 one
  let r:=representative (slot p)
  have r_eq : r=p%64 := by
    have e := (Nat.mod_mod_of_dvd p (by decide : 2∣64)).trans o
    simp only [r,slot,representative]
    omega
  have near : Near p q r := by
    left
    rw [r_eq]
    exact ⟨(Nat.mod_modEq ..).symm, same.symm.trans (Nat.mod_mod_of_dvd _ (by decide : 8∣64)).symm⟩
  exact (PrimeFactors.PrimeGridSignatureClasses.sum_relation near (units (slot p))).trans
    ((prod.add_left (r^2)).mul_left (r^127))

/-- Every value in every filtered menu is attained by an ordinary modular
factor pair, and any such pair maps back to the menu. -/
theorem exact_menu (n : Fin 64) (I : Finset (Fin 32)) (s : ℕ) :
    s∈choices n I ↔ ∃ p q : ℕ,p*q≡product n [MOD 512] ∧ slot p∈I ∧ (p+q)%512=s := by
  constructor
  · rintro h
    obtain ⟨i,hi,rfl⟩:=mem_image.mp h
    let r:=representative i
    let q:=r^127*product n
    have prod : r*q≡product n [MOD 512] := by
      simpa only [q,←mul_assoc,←pow_succ',one_mul] using (units i).mul_right (product n)
    exact ⟨r,q,prod,by simpa [r,slot_rep] using hi,by simpa [r,slot_rep] using choose_sum n prod⟩
  · rintro ⟨p,q,prod,h,rfl⟩
    exact mem_image.mpr ⟨slot p,h,(choose_sum n prod).symm⟩

noncomputable def opposite (s : ℕ) := min s (512-s)

set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

noncomputable def counts (n : Fin 64) : Prop :=
  let all:=choices n univ
  all.card=14 ∧ (all.image opposite).card=7 ∧
  ∀ l : Fin 8, (choices n (byLabel n l)).card=2 ∧
    ((choices n (byLabel n l)).image opposite).card=1 ∧
    ∀ b : Bool, (choices n (signedLabel n l b)).card=1

private noncomputable instance (n : Fin 64) : Decidable (counts n) := by unfold counts; infer_instance

private theorem cached_label : ∀ (n : Fin 8) (i : Fin 32),
    residueLabel n i=PrimeFactors.PrimeGridSignatureClasses.lookup n i := by decide +kernel

/-- The inverse columns depend on the 32 small representatives alone. -/
private noncomputable def inv512 : Fin 32 → ℕ :=
  ![1, 171, 205, 439, 57, 419, 197, 239, 241, 27, 317, 423, 41, 19, 53, 479, 481, 395, 429, 407, 25, 131, 421, 207, 209, 251, 29, 391, 9, 243, 277, 447]

private theorem cached_inverse : ∀ i : Fin 32,
    (representative i)^127 ≡ inv512 i [MOD 512] := by decide +kernel

private theorem quick_sum (n : Fin 64) (i : Fin 32) :
    sumAt n i=(representative i+inv512 i*product n)%512 := by
  let r:=representative i
  have id : r^127*r^2≡r [MOD 512] := by
    rw [←pow_add,show 127+2=128+1 by decide,pow_succ]
    simpa using (units i).mul_right r
  unfold sumAt
  dsimp only
  rw [Nat.mul_add]
  exact id.add ((cached_inverse i).mul_right _)

/-- Fourteen possible sums form seven opposite pairs. Each of the eight
measurement labels retains one pair, and either odd residue modulo four
for the first factor selects exactly one member. -/
theorem census : ∀ n : Fin 64, counts n := by
  simp only [counts, choices, signedLabel, byLabel, labelAt, cached_label, quick_sum]
  decide +kernel

/-- The sign decision depends only on the first factor modulo four. -/
theorem mod_eight {p q : ℕ} (one : p*q%8=1) : (p+q)%8=2*(p%4) := by
  have same := same8 one
  rw [Nat.add_mod,same]
  have pq : p%4=q%4 := (Nat.mod_mod_of_dvd p (by decide : 4∣8)).symm.trans
    ((congrArg (·%4) same).trans (Nat.mod_mod_of_dvd q (by decide : 4∣8)))
  rw [pq]
  omega

/-- The largest uniform power certified here from the representative gap.
The four equal endings have only a common signed residue modulo 32. -/
noncomputable def factors (n l : Fin 8) : ℕ × ℕ :=
  let a:=anchor n l
  let b:=(1+8*n.val)*a^15%64
  if a=b then (32,32) else (64,(a+64-b).gcd 64)

noncomputable def level (n l : Fin 8) : ℕ := (factors n l).1*(factors n l).2

private noncomputable def Fits (u v p q z : ℤ) : Prop :=
  (p≡z [ZMOD u] ∧ q≡z [ZMOD v]) ∨ (p≡z [ZMOD v] ∧ q≡z [ZMOD u])

private noncomputable instance (u v p q z : ℤ) : Decidable (Fits u v p q z) := by unfold Fits; infer_instance

private theorem certification : ∀ (n : Fin 8) (i : Fin 32),
    let l:=residueLabel n i
    let a:ℤ:=anchor n l
    let u:ℤ:=(factors n l).1; let v:ℤ:=(factors n l).2
    u∣64 ∧ v∣64 ∧ (anchor n l).Coprime (level n l) ∧
    (Fits u v (representative i) (partner n i) a ∨ Fits u v (representative i) (partner n i) (-a)) := by
  simp only [cached_label]
  decide +kernel

/-- Four, three and one of the eight labels have these three precision levels
at every allowed public product remainder modulo 64. -/
theorem level_counts : ∀ n : Fin 8,
    (univ.filter (fun l => level n l=512)).card=4 ∧
    (univ.filter (fun l => level n l=1024)).card=3 ∧
    (univ.filter (fun l => level n l=2048)).card=1 := by decide +kernel

private theorem from_fit {p q a w u v : ℤ} (fit : Fits u v p q a)
    (unit : w*a≡1 [ZMOD u*v]) : p+q≡w*(a^2+p*q) [ZMOD u*v] := by
  have prod : u*v∣(p-a)*(q-a) := by
    rcases fit with ⟨x,y⟩|⟨x,y⟩
    · exact mul_dvd_mul x.symm.dvd y.symm.dvd
    · rw [mul_comm u v]
      exact mul_dvd_mul x.symm.dvd y.symm.dvd
  have scaled : a*(p+q)≡a^2+p*q [ZMOD u*v] := by
    rw [Int.modEq_iff_dvd]
    convert prod using 1
    ring
  have lifted:=scaled.mul_left w
  rw [←mul_assoc] at lifted
  simpa using (unit.mul_right (p+q)).symm.trans lifted

/-- The public product and measured class determine two opposite residues
at the modulus supplied by their label. -/
theorem lifted_candidates {p q : ℕ} (n : Fin 8) (i : Fin 32)
    (p0 : representative i=p%64) (q0 : partner n i=q%64) :
    let l:=residueLabel n i
    let m:=level n l
    let a:=anchor n l
    let z:=Nat.gcdA a m*((a:ℤ)^2+(p:ℤ)*q)
    (p:ℤ)+q≡z [ZMOD (m:ℤ)] ∨ (p:ℤ)+q≡-z [ZMOD (m:ℤ)] := by
  let l:=residueLabel n i
  let u:ℤ:=(factors n l).1
  let v:ℤ:=(factors n l).2
  let a:=anchor n l
  let m:=level n l
  let inv:=Nat.gcdA a m
  have cast : (m:ℤ)=u*v := by simp only [m,level,u,v,Nat.cast_mul]
  obtain ⟨ud,vd,cop,found⟩:=certification n i
  have zp : (p:ℤ) ≡ (representative i:ℤ) [ZMOD 64] :=
    Int.natCast_modEq_iff.mpr (p0 ▸ (Nat.mod_modEq ..).symm)
  have zq : (q:ℤ) ≡ (partner n i:ℤ) [ZMOD 64] :=
    Int.natCast_modEq_iff.mpr (q0 ▸ (Nat.mod_modEq ..).symm)
  have extend (z : ℤ) : Fits u v (representative i) (partner n i) z → Fits u v p q z := by
    rintro (⟨x,y⟩|⟨x,y⟩)
    · exact Or.inl ⟨(zp.of_dvd ud).trans x,(zq.of_dvd vd).trans y⟩
    · exact Or.inr ⟨(zp.of_dvd vd).trans x,(zq.of_dvd ud).trans y⟩
  have inverse : inv*a≡1 [ZMOD u*v] := by
    rw [←cast,Int.modEq_iff_dvd]
    refine ⟨Nat.gcdB a m,?_⟩
    have bez:=Nat.gcd_eq_gcd_ab a m
    rw [show a.gcd m=1 from cop] at bez
    push_cast at bez
    dsimp only [inv]
    linarith only [bez]
  change (p:ℤ)+q≡inv*((a:ℤ)^2+(p:ℤ)*q) [ZMOD (m:ℤ)] ∨
      (p:ℤ)+q≡-(inv*((a:ℤ)^2+(p:ℤ)*q)) [ZMOD (m:ℤ)]
  rw [cast]
  rcases found with plus|minus
  · exact Or.inl (from_fit (extend _ plus) inverse)
  · right
    have neg : (-inv)*(-(a:ℤ))≡1 [ZMOD u*v] := by simpa using inverse
    simpa only [neg_sq,neg_mul] using from_fit (extend _ minus) neg


/-- Four modular lifts used to test the next bit at every precision level. -/
private noncomputable def testPoint (n l : Fin 8) (j : Fin 4) : ℕ :=
  let a:=anchor n l
  let h:=if (factors n l).1=32 then 32 else 64
  let t:=if j.val%2=0 then a else a+h
  if j.val<2 then t else 4096-t

/-- Two Newton steps from an odd number itself give its inverse modulo 4096.
The finite controls certify the resulting product for every point they use. -/
private noncomputable def inverse4096 (x : ℕ) : ℕ :=
  let v:=x*(4098-(x*x)%4096)%4096
  v*(4098-(x*v)%4096)%4096

/-- Modulus 4096 contains twice every precision level in the menu. -/
noncomputable def witnesses (d : Fin 512) (l : Fin 8) (j : Fin 4) : ℕ × ℕ :=
  let n : Fin 8:=⟨d.val%8,Nat.mod_lt _ (by decide)⟩
  let p:=testPoint n l j
  (p, (1+8*d.val)*inverse4096 p)

noncomputable def nextTest (d : Fin 512) (l : Fin 8) : Prop :=
  let n : Fin 8:=⟨d.val%8,Nat.mod_lt _ (by decide)⟩
  let m:=level n l
  (univ.image (fun j : Fin 4 => ((witnesses d l j).1+(witnesses d l j).2)%(2*m))).card=4 ∧
    ∀ j : Fin 4, let pair:=witnesses d l j
      pair.1*pair.2%4096=1+8*d.val ∧ residueLabel n (slot pair.1)=l ∧
      partner n (slot pair.1)=pair.2%64

private theorem point_ok : ∀ (n l : Fin 8) (j : Fin 4), let x:=testPoint n l j
    x*inverse4096 x%4096=1 ∧ residueLabel n (slot x)=l ∧
    partner n (slot x)=((1+8*n.val)*inverse4096 x)%64 := by
  simp only [cached_label]
  decide +kernel

/-- Compare the two lifts of the same sign at full precision, and opposite
signs at modulus eight. The translation coefficient agrees in that modulus. -/
private theorem differences : ∀ (n l : Fin 8) (i j : Fin 4), i≠j →
    let x:=testPoint n l i; let y:=testPoint n l j
    let M:=2*level n l
    let h:=if i.val/2=j.val/2 then M else 8
    h∣M ∧ 64*inverse4096 x≡64*inverse4096 y [MOD h] ∧
      ¬ (x+(1+8*n.val)*inverse4096 x≡y+(1+8*n.val)*inverse4096 y [MOD h]) := by decide +kernel

/-- Four ordinary residue pairs at every product modulo 4096 certify four
different sums at the next bit of every label's period. Only the base
product modulo 64 needs a finite table. -/
theorem sharp_next (d : Fin 512) (l : Fin 8) : nextTest d l := by
  let n : Fin 8:=⟨d.val%8,Nat.mod_lt _ (by decide)⟩
  let N:=1+8*d.val
  let B:=1+8*n.val
  have decomposition : N=B+64*(d.val/8) := by
    have := Nat.mod_add_div d.val 8
    dsimp [N,B,n]
    omega
  have nl : N<4096 := by have := d.isLt; dsimp [N]; omega
  constructor
  · rw [card_image_of_injective]
    · simp
    · intro i j eq
      by_contra diff
      let x:=testPoint n l i
      let y:=testPoint n l j
      let u:=inverse4096 x
      let v:=inverse4096 y
      let h:=if i.val/2=j.val/2 then 2*level n l else 8
      have agree : x+N*u ≡ y+N*v [MOD 2*level n l] := eq
      obtain ⟨dv,shift,base⟩:=differences n l i j diff
      have reduced : x+N*u ≡ y+N*v [MOD h] := agree.of_dvd dv
      have moving : (d.val/8)*(64*u) ≡ (d.val/8)*(64*v) [MOD h] := shift.mul_left _
      have total : x+B*u+(d.val/8)*(64*u) ≡ y+B*v+(d.val/8)*(64*v) [MOD h] := by
        rw [decomposition] at reduced
        convert reduced using 1 <;> ring
      exact base (moving.add_right_cancel total)
  · intro j
    let x:=testPoint n l j
    let u:=inverse4096 x
    obtain ⟨unit,cls,pair⟩:=point_ok n l j
    change x*(N*u)%4096=N ∧ residueLabel n (slot x)=l ∧ partner n (slot x)=N*u%64
    have inv : x*u≡1 [MOD 4096] := unit
    have mul : x*(N*u)≡N [MOD 4096] := by simpa [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using inv.mul_left N
    refine ⟨(show x*(N*u)%4096=N%4096 from mul).trans (Nat.mod_eq_of_lt nl),cls,?_⟩
    have reduced : N≡B [MOD 64] := by rw [decomposition]; simp [Nat.ModEq]
    exact pair.trans ((reduced.mul_right u).symm)


end
end PrimeFactors.SixReadingSumPopulation
