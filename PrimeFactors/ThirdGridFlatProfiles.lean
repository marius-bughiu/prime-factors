import PrimeFactors.OddPrimePrefixRecovery

/-! # The first third of an odd grid detects every nonconstant pair

Pigeonholing multiples in bins of three separates any two distinct unit
columns. When one candidate is diagonal or opposite-diagonal this suffices
to compare complete two-column profiles. -/

namespace PrimeFactors.ThirdGridFlatProfiles

open OddPrefixShiftKernel
open private PrimeFactors.OddPrimePrefixRecovery.odd_cast PrimeFactors.OddPrimePrefixRecovery.opposite
  from PrimeFactors.OddPrimePrefixRecovery

abbrev cutoff (d : ℕ) := (d+2)/3

/-- Two of the first K+1 multiples modulo d lie in the same bin of three. -/
private theorem short {d : ℕ} (dp : 0<d) (c : ℕ) :
    ∃ j k : ℕ, 0<j ∧ j≤cutoff d ∧ j*c≤k*d+2 ∧ k*d≤j*c+2 := by
  let K:=cutoff d
  let f (i : Fin (K+1)) : Fin K := ⟨(i.val*c%d)/3,by
    have low:=Nat.mod_lt (i.val*c) dp; dsimp [K,cutoff]; omega⟩
  have room : Fintype.card (Fin K)<Fintype.card (Fin (K+1)):=by simp
  obtain ⟨a,b,ne,eq⟩:=Fintype.exists_ne_map_eq_of_card_lt f room
  have ordered : ∃ x y : Fin (K+1),x.val<y.val ∧ f x=f y := by
    rcases lt_or_gt_of_ne ne with less|more
    · exact ⟨a,b,less,eq⟩
    · exact ⟨b,a,more,eq.symm⟩
  obtain ⟨x,y,less,eq⟩:=ordered
  have bins:=congrArg Fin.val eq
  change (x.val*c%d)/3=(y.val*c%d)/3 at bins
  have yc:=y.isLt
  have order : x.val*c/d≤y.val*c/d:=Nat.div_le_div_right (Nat.mul_le_mul_right c less.le)
  have e : (y.val-x.val)*c+x.val*c=y.val*c := by rw [←Nat.add_mul,Nat.sub_add_cancel less.le]
  have e' : (y.val*c/d-x.val*c/d)*d+(x.val*c/d)*d=(y.val*c/d)*d := by
    rw [←Nat.add_mul,Nat.sub_add_cancel order]
  have xq:=Nat.mod_add_div (x.val*c) d
  have yq:=Nat.mod_add_div (y.val*c) d
  rw [Nat.mul_comm d] at xq yq
  refine ⟨y.val-x.val,y.val*c/d-x.val*c/d,by omega,by omega,?_,?_⟩ <;> omega

/-- Between two same-parity unit slopes there is a rational with
denominator at most ceil(d/3). The lower endpoint is strict. -/
theorem between {a b d : ℕ} (ap : 0<a) (gap : a+2≤b)
    (bd : b<d) (cop : a.Coprime d) :
    ∃ j k : ℕ, 0<j ∧ j≤cutoff d ∧ j*a<k*d ∧ k*d≤j*b := by
  have dp : 0<d:=by omega
  have kp : 0<cutoff d:=by dsimp [cutoff]; omega
  have kd : cutoff d<d:=by dsimp [cutoff]; omega
  have cover : d≤3*cutoff d:=by dsimp [cutoff]; omega
  obtain ⟨j,k,jp,jk,lo,hi⟩:=short dp (a+1)
  have strict {i n : ℕ} (ip : 0 < i) (id : i<d) (e : i*a≤n*d) : i*a<n*d := by
    apply lt_of_le_of_ne e
    intro same
    have div : d∣i*a:=⟨n,by rw [same,Nat.mul_comm]⟩
    have di : d∣i := cop.symm.dvd_of_dvd_mul_right div
    exact (Nat.not_dvd_of_pos_of_lt ip id) di
  by_cases two : 2≤j
  · have width:=Nat.mul_le_mul_left j gap
    refine ⟨j,k,jp,jk,strict jp (jk.trans_lt kd) ?_,?_⟩ <;> nlinarith only [lo,hi,two,width]
  · have one : j=1:=by omega
    subst j
    simp only [one_mul] at lo hi
    have small : k≤1 := by
      by_contra! h
      have m:=Nat.mul_le_mul_right d (show 2≤k by omega)
      omega
    rcases Nat.eq_zero_or_pos k with zero|pos
    · subst k
      simp only [zero_mul,zero_add] at lo
      have a1 : a=1:=by omega
      have big:=Nat.mul_le_mul_left (cutoff d) (show 3≤b by omega)
      exact ⟨cutoff d,1,kp,le_rfl,by simpa only [a1,mul_one,one_mul] using kd,
        by simpa only [one_mul] using cover.trans (by nlinarith only [big])⟩
    · have k1 : k=1:=by omega
      subst k
      simp only [one_mul] at hi
      have a' : a+3=d:=by omega
      have b' : b+1=d:=by omega
      have inc : cutoff d-1+1=cutoff d:=by omega
      have e := congrArg (fun x=>cutoff d*x) a'
      have e' := congrArg (fun x=>cutoff d*x) b'
      have mult := congrArg (fun x=>x*d) inc
      refine ⟨cutoff d,cutoff d-1,kp,le_rfl,strict kp kd ?_,?_⟩ <;>
        nlinarith only [e,e',mult,cover,kd]

private theorem step {a d : ℕ} (ad : a<d) (j : ℕ) :
    j*a/d≤(j+1)*a/d ∧ (j+1)*a/d≤j*a/d+1 := by
  rw [Nat.add_mul,one_mul]
  refine ⟨Nat.div_le_div_right (Nat.le_add_right ..),?_⟩
  have cmp:=(show (j*a+a)/d≤(j*a+d)/d from Nat.div_le_div_right (Nat.add_le_add_left ad.le (j*a)))
  simpa only [Nat.add_div_right _ (by omega : 0<d)] using cmp

private theorem decompose {d : ℕ} [NeZero d] (odd : Odd d) (x : (ZMod d)ˣ) (j : ℕ) :
    column x (j:ZMod d)+((j*x.val.val/d:ℕ):Bit)=(j:Bit)*x.val.val := by
  have col : column x (j:ZMod d)=((j*x.val.val%d:ℕ):Bit) := by
    unfold column
    have eq : ((j*x.val.val:ℕ):ZMod d)=(j:ZMod d)*x.val:=by simp
    rw [←eq,ZMod.val_natCast]
  rw [col]
  have e:=congrArg (Nat.cast : ℕ→Bit) (Nat.mod_add_div (j*x.val.val) d)
  simpa only [Nat.cast_add,Nat.cast_mul,PrimeFactors.OddPrimePrefixRecovery.odd_cast odd,one_mul] using e

/-- Distinct unit columns on any odd modulus differ at a site in the first
third. This includes composite moduli and uses no product information. -/
theorem injective {d : ℕ} [NeZero d] (size : 1<d) (odd : Odd d) (a b : (ZMod d)ˣ)
    (same : ∀ j : ℕ, 0<j → j≤cutoff d → column a (j:ZMod d)=column b (j:ZMod d)) : a=b := by
  have k1 : 1≤cutoff d:=by dsimp [cutoff]; omega
  have values : (a.val.val:Bit)=(b.val.val:Bit) := by simpa [column] using same 1 (by decide) k1
  have floorEq (j : ℕ) (jk : j≤cutoff d) : j*a.val.val/d=j*b.val.val/d := by
    induction j with
    | zero => simp
    | succ j ih =>
      have prev:=ih (by omega)
      have left:=decompose odd a (j+1)
      rw [same _ (Nat.succ_pos _) jk,values] at left
      have parity:= (ZMod.natCast_eq_natCast_iff ..).mp (add_left_cancel (left.trans (decompose odd b (j+1)).symm))
      change ((j+1)*a.val.val/d)%2=((j+1)*b.val.val/d)%2 at parity
      obtain ⟨l1,l2⟩:=step (ZMod.val_lt a.val) j
      obtain ⟨r1,r2⟩:=step (ZMod.val_lt b.val) j
      omega
  have separate (x y : (ZMod d)ˣ) (gap : x.val.val+2≤y.val.val) :
      ∃ j≤cutoff d,j*x.val.val/d<j*y.val.val/d := by
    have cop:=ZMod.val_coe_unit_coprime x
    have pos : 0<x.val.val := by
      by_contra! h
      rw [show x.val.val=0 by omega,Nat.coprime_zero_left] at cop
      omega
    obtain ⟨j,k,_,jk,lo,hi⟩:=between pos gap (ZMod.val_lt y.val) cop
    exact ⟨j,jk,((Nat.div_lt_iff_lt_mul (by omega)).mpr lo).trans_le ((Nat.le_div_iff_mul_le (by omega)).mpr hi)⟩
  have parity:=(ZMod.natCast_eq_natCast_iff ..).mp values
  change a.val.val%2=b.val.val%2 at parity
  apply Units.ext
  apply ZMod.val_injective d
  by_contra ne
  rcases lt_or_gt_of_ne ne with less|more
  · obtain ⟨j,jk,le⟩:=separate a b (by omega)
    exact le.ne (floorEq j jk)
  · obtain ⟨j,jk,le⟩:=separate b a (by omega)
    exact le.ne (floorEq j jk).symm

private theorem negative {d : ℕ} [NeZero d] (odd : Odd d) (x : (ZMod d)ˣ)
    {j : ZMod d} (nonzero : j≠0) : column (-x) j=1+column x j := by
  calc
    _ = column x (-j) := by simp [column]
    _ = _ := PrimeFactors.OddPrimePrefixRecovery.opposite odd x nonzero

/-- All zeros or all ones on the first third force, respectively, equal
or opposite endings. These are then the corresponding complete profiles
(away from the common zero site). -/
theorem flat {d : ℕ} [NeZero d] (size : 1<d) (odd : Odd d) (a b : (ZMod d)ˣ) :
    ((∀ j : ℕ, 0<j → j≤cutoff d → column a (j:ZMod d)+column b (j:ZMod d)=0) ↔ a=b) ∧
    ((∀ j : ℕ, 0<j → j≤cutoff d → column a (j:ZMod d)+column b (j:ZMod d)=1) ↔ a= -b) := by
  have nz {j : ℕ} (jp : 0<j) (jk : j≤cutoff d) : (j:ZMod d)≠0 := by
    intro zero
    have e:=(ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp zero
    apply (Nat.not_dvd_of_pos_of_lt jp (show j<d by dsimp [cutoff] at jk; omega)) e
  constructor
  · constructor
    · intro h
      exact injective size odd a b (fun j jp jk=>sub_eq_zero.mp (by simpa only [CharTwo.sub_eq_add] using h j jp jk))
    · rintro rfl j _ _
      exact CharTwo.add_self_eq_zero _
  · constructor
    · intro h
      apply injective size odd a (-b)
      intro j jp jk
      rw [negative odd b (nz jp jk)]
      have e:=h j jp jk
      calc
        _ = (column a (j:ZMod d)+column b (j:ZMod d))+column b (j:ZMod d) := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
        _ = _ := by rw [e]
    · rintro rfl j jp jk
      rw [negative odd b (nz jp jk),add_assoc,CharTwo.add_self_eq_zero,add_zero]

/-- If one row has equal or opposite endings, agreement through the first
third extends to the whole grid, including its zero site. -/
theorem complete_of_flat {d : ℕ} [NeZero d] (size : 1<d) (odd : Odd d)
    (a b c e : (ZMod d)ˣ) (special : a=b ∨ a= -b)
    (same : ∀ j : ℕ, 0<j → j≤cutoff d →
      column a (j:ZMod d)+column b (j:ZMod d)=column c (j:ZMod d)+column e (j:ZMod d)) :
    ∀ j : ZMod d, column a j+column b j=column c j+column e j := by
  rcases special with diag|opp
  · have cdiag:=(flat size odd c e).1.mp
      (fun j jp jk=>(same j jp jk).symm.trans ((flat size odd a b).1.mpr diag j jp jk))
    subst a; subst c; intro j; rw [CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero]
  · have copp:=(flat size odd c e).2.mp
      (fun j jp jk=>(same j jp jk).symm.trans ((flat size odd a b).2.mpr opp j jp jk))
    subst a; subst c
    intro j
    by_cases zero : j=0
    · simp [zero,column]
    · simp only [negative odd _ zero,add_assoc,CharTwo.add_self_eq_zero,add_zero]

/-- At odd prime denominators the supplied product resolves which equal
or opposite pair this is, up to simultaneous sign and interchange. -/
theorem prime_of_flat {d : ℕ} [Fact d.Prime] (odd : Odd d) (a b c e : (ZMod d)ˣ)
    (product : a*b=c*e) (special : a=b ∨ a= -b)
    (same : ∀ j : ℕ, 0<j → j≤cutoff d →
      column a (j:ZMod d)+column b (j:ZMod d)=column c (j:ZMod d)+column e (j:ZMod d)) :
    Equivalent a b c e :=
  OddPrimePrefixRecovery.units odd a b c e product
    (complete_of_flat (Fact.out : d.Prime).one_lt odd a b c e special same)

/-- If one ending is shared, all ambiguity in the other ends within the
first third. The sum of the two columns is the observable after removing
the two floor terms determined by the public product and denominator. -/
theorem shared {d : ℕ} [NeZero d] (size : 1<d) (odd : Odd d) (a b c : (ZMod d)ˣ)
    (same : ∀ j : ℕ, 0<j → j≤cutoff d →
      column a (j:ZMod d)+column b (j:ZMod d)=column a (j:ZMod d)+column c (j:ZMod d)) : b=c :=
  injective size odd b c (fun j jp jk=>add_left_cancel (same j jp jk))

private def floorPair (d a b j : ℕ) := (j*a/d+j*b/d)%2

/-- Without conditioning on the product, two genuinely nonconstant rows
at denominator 11 agree throughout the first four sites, then differ. -/
theorem distinct_panels :
    (1*9)%22=9 ∧ (5*7)%22=13 ∧
    (∀ j : Fin 5, floorPair 11 1 9 j.val=floorPair 11 5 7 j.val) ∧
    floorPair 11 1 9 5=0 ∧ floorPair 11 5 7 5=1 := by decide +kernel

end PrimeFactors.ThirdGridFlatProfiles
