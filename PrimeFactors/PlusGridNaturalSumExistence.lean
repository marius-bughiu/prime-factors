import PrimeFactors.PlusGridNaturalSum

/-! # The natural signed sum is a label of the admissible raw word

Products are fixed through 8L while words use factor residues modulo L.
Multiplication by either oriented residue pins the same signed sum at the
larger precision. The finite affine interpolation therefore applies to this
specific arithmetic label. -/

namespace PrimeFactors.PlusGridNaturalSumExistence

open Finset HalfIndicatorKernel PlusGridAffineSpan PlusGridAffineCoordinates
open PlusGridNaturalSum PlusGridParityKernel DyadicParityLaneCollapse
open PlusGridStateInterpolation AffineWordInterpolation
open private PrimeFactors.PlusGridNaturalSum.partner_product PrimeFactors.PlusGridNaturalSum.same_low
  PrimeFactors.PlusGridNaturalSum.div_congr from PrimeFactors.PlusGridNaturalSum

private theorem orientation_residue {L x : ℕ} (lp : 0<L) (four : 4∣L) :
    signed x x ≡ (orient L (x%L):ℤ) [ZMOD (L:ℤ)] := by
  have low:=Nat.mod_mod_of_dvd x four
  have h:=Int.natCast_modEq_iff.mpr (Nat.mod_modEq x L).symm
  simp only [signed,orient,low]
  split_ifs
  · exact h
  · apply h.neg.trans
    rw [Int.natCast_sub (Nat.mod_lt _ lp).le,Int.modEq_iff_dvd]
    exact ⟨1,by ring⟩

private theorem cast_cancel {L x : ℕ} {a b : ℤ} (cop : L.Coprime x) (lp : 0<L)
    (eq : (x:ℤ)*a≡x*b [ZMOD (L:ℤ)]) : a≡b [ZMOD (L:ℤ)] := by
  have g : Int.gcd (L:ℤ) (x:ℤ)=1 := by simpa only [Int.gcd_natCast_natCast] using cop
  simpa only [g,Nat.cast_one,Int.ediv_one] using eq.cancel_left_div_gcd (by exact_mod_cast lp)

private theorem anchor {d n p q : ℕ} (one : n%8=1) (op : Odd p) (prod : p*q≡n [MOD width d]) :
    let L:=width d
    let a:=orient L (p%L)
    let b:=orient L (q%L)
    let S:=signed p (p+partner d n p)
    (a:ℤ)*S≡(a:ℤ)^2+n [ZMOD 8*(L:ℤ)] ∧ (b:ℤ)*S≡(b:ℤ)^2+n [ZMOD 8*(L:ℤ)] := by
  let L:=width d
  let t:=partner d n p
  have lp : 0<L := by dsimp [L,width]; positivity
  have eight : 8∣L := ⟨2^d,rfl⟩
  have four : 4∣L := (by decide : 4∣8).trans eight
  have pow : L=2^(d+3) := by dsimp [L,width]; rw [pow_add]; ring
  have cop : L.Coprime p := pow ▸ op.coprime_two_left.pow_left _
  have pt : p*t≡n [MOD 8*L] := PrimeFactors.PlusGridNaturalSum.partner_product d n p op
  have tq : t%L=q%L := Nat.ModEq.cancel_left_of_coprime cop
    ((pt.of_dvd (dvd_mul_left ..)).trans prod.symm)
  have same := PrimeFactors.PlusGridNaturalSum.same_low one (pt.of_dvd (dvd_mul_right ..))
  have cls : p%4=t%4 := by omega
  have pz:=orientation_residue (x:=p) lp four
  have tz:=orientation_residue (x:=t) lp four
  rw [tq] at tz
  have sxy : signed p (p+t)=signed p p+signed t t := by
    simp only [signed,←cls]; split_ifs <;> push_cast <;> ring
  have sp : signed p p*signed t t≡(n:ℤ) [ZMOD 8*(L:ℤ)] := by
    have hpz:=Int.natCast_modEq_iff.mpr pt
    push_cast at hpz
    simp only [signed,←cls]
    split_ifs <;> simpa using hpz
  have near : signed p p ≡ signed t t [ZMOD (8:ℤ)] := by
    have base:=Int.natCast_modEq_iff.mpr (show p≡t [MOD 8] from same)
    simp only [signed,←cls]
    split_ifs
    · exact base
    · exact base.neg
  have eightZ : (8:ℤ)∣L := by exact_mod_cast eight
  change ((orient L (p%L):ℤ)*signed p (p+t)≡_ [ZMOD 8*(L:ℤ)]) ∧
    ((orient L (q%L):ℤ)*signed p (p+t)≡_ [ZMOD 8*(L:ℤ)])
  rw [sxy]
  refine ⟨lifted_sum pz (near.symm.trans (pz.of_dvd eightZ)) sp,?_⟩
  rw [add_comm (signed p p) (signed t t)]
  exact lifted_sum tz (near.trans (tz.of_dvd eightZ)) (mul_comm (signed p p) (signed t t) ▸ sp)

/-- Two compatible input words agree on the signed sum modulo 8L. -/
theorem word_sum {d n p q r s : ℕ} (one : n%8=1) (op : Odd p) (oq : Odd q)
    (orr : Odd r) (os : Odd s) (pq : p*q≡n [MOD width d]) (rs : r*s≡n [MOD width d])
    (eq : word d p q=word d r s) :
    signed p (p+partner d n p) ≡ signed r (r+partner d n r) [ZMOD 8*(width d:ℤ)] := by
  let L:=width d
  have lp : 0<L := by dsimp [L,width]; positivity
  have eight : 8∣L := ⟨2^d,rfl⟩
  have two : 2∣L := (by decide : 2∣8).trans eight
  have form : H (d+1)=L := by dsimp [H,L,width]; rw [pow_succ]; ring
  have pp:=((Nat.mod_modEq p L).mul (Nat.mod_modEq q L)).trans pq
  have rr:=((Nat.mod_modEq r L).mul (Nat.mod_modEq s L)).trans rs
  have base : (p%L*(q%L))%8=1 := Eq.trans (pp.of_dvd eight) one
  have agree (b : ℕ) (bl : b<L/2) (lane : b%8=1 ∨ b%8=7) :
      threeFloors L (p%L) (q%L) b ≡ threeFloors L (r%L) (s%L) b [MOD 2] := by
    have mem : b∈PlusGridNewtonInversion.sample d := mem_filter.mpr ⟨mem_range.mpr (form ▸ bl),lane⟩
    rw [←sites_eq] at mem
    obtain ⟨i,il,rfl⟩ := mem_image.mp mem
    have h := congrFun eq (⟨i,mem_range.mp il⟩ : Fin (2^d))
    exact ((reduce_factors lp two op oq _).symm.trans ((ZMod.natCast_eq_natCast_iff ..).mp h)).trans
      (reduce_factors lp two orr os _)
  have inspect:=PlusGridParityKernel.raw (d:=d) (p:=p%L) (q:=q%L) (c:=r%L) (z:=s%L)
  rw [form] at inspect
  have classified:=inspect (Nat.mod_lt _ lp) (Nat.mod_lt _ lp) (Nat.mod_lt _ lp) (Nat.mod_lt _ lp)
    base (pp.trans rr.symm) agree
  have ab:=anchor one op pq
  have xy:=anchor one orr rs
  let a:=orient L (p%L)
  have odd : Odd a := by
    have z:=Nat.odd_iff.mp op
    have small:=Nat.mod_mod_of_dvd p two
    have low:=Nat.mod_lt p lp
    dsimp [a,orient]; split_ifs <;> apply Nat.odd_iff.mpr <;> obtain ⟨k,hk⟩:=two <;> omega
  have pow : 8*L=2^(d+6) := by dsimp [L,width]; rw [pow_add]; ring
  have cp : (8*L).Coprime a := pow ▸ odd.coprime_two_left.pow_left _
  have az (x : ℕ) (eq : a=orient L (x%L)) {S : ℤ}
      (h : (orient L (x%L):ℤ)*S≡(orient L (x%L):ℤ)^2+n [ZMOD 8*(L:ℤ)]) :
      (a:ℤ)*S≡(a:ℤ)^2+n [ZMOD 8*(L:ℤ)] := by rw [eq]; exact h
  have lifted : (a:ℤ)*signed p (p+partner d n p) ≡ (a:ℤ)*signed r (r+partner d n r) [ZMOD 8*(L:ℤ)] := by
    rcases classified with h|h
    · exact ab.1.trans (az r h.1 xy.1).symm
    · exact ab.1.trans (az s h.1 xy.2).symm
  norm_cast at lifted ⊢
  exact cast_cancel cp (by positivity) lifted

/-- A representing affine check exists for this specific arithmetic output on
all compatible odd inputs, including arbitrary lifts and either orientation. -/
theorem exists_mask (d n : ℕ) (one : n%8=1) : ∃ (w : ℕ → HalfIndicatorKernel.Bit) (c : HalfIndicatorKernel.Bit), Fits d n w c := by
  classical
  let L:=width d
  have lp : 0<L := by dsimp [L,width]; positivity
  have eight : 8∣L := ⟨2^d,rfl⟩
  have form : L=2^(d+3) := by dsimp [L,width]; rw [pow_add]; ring
  have oddn:=Nat.odd_iff.mpr (show n%2=1 by omega)
  let u : PlusGridStateInterpolation.Unit d := ZMod.unitOfCoprime n (oddn.coprime_two_right.pow_right _)
  have low : u.val.val=n%L := by dsimp only [u]; rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast,form]
  have nu : u.val.val ≡ n [MOD L] := by rw [low]; exact Nat.mod_modEq ..
  have elig : u.val.val%8=1 := Eq.trans (nu.of_dvd eight) one
  choose P Q posP posQ same words using PlusGridStateInterpolation.attained d u
  let lab (s : State d u) := sumBit d n (P s)
  obtain ⟨check,agrees,_⟩:=unique_check (stateWord d u)
    ((Fintype.card_coe _).trans (PlusGridOrbitCapacity.capacity d u elig)) (noConstant d u elig) lab
  let w (i : ℕ) : HalfIndicatorKernel.Bit := if h:i<2^d then check.2 ⟨i,h⟩ else 0
  refine ⟨w,check.1,?_⟩
  intro p q op oq pq
  obtain ⟨s,hs⟩:=covers d u elig op oq (pq.trans nu.symm)
  have eq := word_sum one op oq (posP s) (posQ s) pq ((same s).trans nu)
    (hs.symm.trans (words s).symm)
  have dens : 2*((4*L:ℕ):ℤ)=8*(L:ℤ) := by push_cast; ring
  have digits := PrimeFactors.PlusGridNaturalSum.div_congr (A:=4*L) (by positivity) (dens.symm ▸ eq)
  have actual : sumBit d n p=lab s := by
    dsimp only [sumBit,lab]
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using digits
  rw [actual,←agrees s,hs]
  rw [PlusGridAffineCoordinates.weighted_eq,←Fin.sum_univ_eq_sum_range]
  simp only [w,dif_pos (Fin.isLt _),Fin.eta,readCheck,parity,word]

/-- The minimum support size in the entire class of representing masks is
attained, and every such mask has that same size. -/
theorem exact_cost (d n : ℕ) (one : n%8=1) :
    (∃ w c, Fits (d+1) n w c ∧ ((range (2^(d+1))).filter (fun i=>w i=1)).card=2^d) ∧
      (∀ w c, Fits (d+1) n w c → ((range (2^(d+1))).filter (fun i=>w i=1)).card=2^d) := by
  obtain ⟨w,c,h⟩:=exists_mask (d+1) n one
  exact ⟨⟨w,c,h,mask_cost one h⟩,fun _ _ fits=>mask_cost one fits⟩

/-- At modulus sixteen the first and second public lift bits can change the
mask even after allowing arbitrary changes of its constant term. Rows at
p=1 and p=5 witness a nonconstant difference in both comparisons. -/
theorem lift_controls :
    (sumBit 1 1 1,sumBit 1 17 1,sumBit 1 1 5,sumBit 1 17 5)=(0,0,1,0) ∧
    (sumBit 1 9 1,sumBit 1 41 1,sumBit 1 9 5,sumBit 1 41 5)=(0,0,0,1) := by
  rw [sumBit_spec 1 1 1 1 (by decide) (by decide),sumBit_spec 1 17 1 17 (by decide) (by decide),
    sumBit_spec 1 1 5 77 (by decide) (by decide),sumBit_spec 1 17 5 29 (by decide) (by decide),
    sumBit_spec 1 9 1 9 (by decide) (by decide),sumBit_spec 1 41 1 41 (by decide) (by decide),
    sumBit_spec 1 9 5 53 (by decide) (by decide),sumBit_spec 1 41 5 85 (by decide) (by decide)]
  decide +kernel

end PrimeFactors.PlusGridNaturalSumExistence
