import PrimeFactors.PlusGridStateInterpolation

/-! # The highest signed-sum bit on the positive grid

For an odd residue a above an ending of the oriented pair, the product and
a determine the signed sum modulo eight times the residue modulus. Changing
both residues by half the modulus gives an exact binary difference. -/

namespace PrimeFactors.PlusGridNaturalSum

open Finset HalfIndicatorKernel PlusGridAffineSpan PlusGridAffineCoordinates
open DyadicParityLaneCollapse PlusGridAffineLifts JacobiResidueLift

/-- With one full residue a and the partner sharing its low three bits, the
identity a(p+q)=a²+pq holds modulo 8L. -/
theorem lifted_sum {L p q a N : ℤ} (pa : p≡a [ZMOD L]) (qa : q≡a [ZMOD 8])
    (prod : p*q≡N [ZMOD 8*L]) : a*(p+q)≡a^2+N [ZMOD 8*L] := by
  have h:=mul_dvd_mul qa.symm.dvd pa.symm.dvd
  have eq : a*(p+q)≡a^2+p*q [ZMOD 8*L] := by
    rw [Int.modEq_iff_dvd]
    convert h using 1
    ring
  exact eq.trans (prod.add_left _)

/-- Canonical residue of the partner modulo 8L for an odd first residue. -/
noncomputable def partner (d n p : ℕ) : ℕ :=
  ((n:ZMod (8*width d))*(p:ZMod (8*width d))⁻¹).val

private theorem partner_product (d n p : ℕ) (op : Odd p) :
    p*partner d n p ≡ n [MOD 8*width d] := by
  have form : 8*width d=2^(d+6) := by dsimp only [width]; rw [pow_add]; ring
  have cop : p.Coprime (8*width d) := form ▸ op.coprime_two_right.pow_right _
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  simp only [partner,Nat.cast_mul,ZMod.natCast_zmod_val]
  calc
    _ = (n:ZMod (8*width d))*((p:ZMod (8*width d))*(p:ZMod (8*width d))⁻¹) := by ring
    _ = _ := by rw [ZMod.coe_mul_inv_eq_one _ cop,mul_one]

def signed (p s : ℕ) : ℤ := if p%4=1 then s else -(s:ℤ)

/-- Highest bit of the signed factor sum modulo 8L. The sign places the
first factor in the residue class 1 modulo four. -/
noncomputable def sumBit (d n p : ℕ) : Bit :=
  ((signed p (p+partner d n p)/(4*(width d:ℤ)) : ℤ):Bit)

private theorem div_congr {A : ℕ} (pos : 0<A) {x y : ℤ} (eq : x≡y [ZMOD 2*(A:ℤ)]) :
    ((x/(A:ℤ):ℤ):Bit)=((y/(A:ℤ):ℤ):Bit) := by
  obtain ⟨t,ht⟩:=eq.dvd
  have h : y=x+(A:ℤ)*(2*t) := by linarith only [ht,show 2*(A:ℤ)*t=(A:ℤ)*(2*t) by ring]
  have az : (A:ℤ)≠0 := by exact_mod_cast pos.ne'
  rw [h,Int.add_mul_ediv_left _ _ az]
  push_cast
  simp only [CharTwo.two_eq_zero,zero_mul,add_zero]

/-- Any compatible lift of the partner yields the same signed sum bit. -/
theorem sumBit_spec (d n p q : ℕ) (op : Odd p) (prod : p*q ≡ n [MOD 8*width d]) :
    sumBit d n p=((signed p (p+q)/(4*(width d:ℤ)):ℤ):Bit) := by
  have form : 8*width d=2^(d+6) := by dsimp only [width]; rw [pow_add]; ring
  have cop : (8*width d).Coprime p := form ▸ op.coprime_two_left.pow_left _
  have mate := Nat.ModEq.cancel_left_of_coprime cop ((partner_product d n p op).trans prod.symm)
  have sums:=Int.natCast_modEq_iff.mpr (mate.add_left p)
  push_cast at sums
  have pos : 0<4*width d := by dsimp [width]; positivity
  dsimp only [sumBit,signed]
  split_ifs
  · apply div_congr (A:=4*width d) pos
    push_cast
    convert sums using 1; ring
  · apply div_congr (A:=4*width d) pos
    push_cast
    convert sums.neg using 1; ring

private theorem same_low {p q n : ℕ} (one : n%8=1) (prod : p*q≡n [MOD 8]) : p%8=q%8 := by
  have tab : ∀ a b : Fin 8, (a.val*b.val)%8=1 → a=b := by decide +kernel
  exact congrArg Fin.val (tab ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩
    ((Nat.mul_mod p q 8).symm.trans (Eq.trans prod one)))

private theorem oriented_shift {A e s t p q : ℕ} (cls : p%4=q%4)
    (eq : t≡s+A*e [MOD 2*A]) :
    signed q t ≡ signed p s + (A:ℤ)*e [ZMOD 2*(A:ℤ)] := by
  have eq':=Int.natCast_modEq_iff.mpr eq
  push_cast at eq'
  simp only [signed,←cls]
  split_ifs
  · exact eq'
  · apply eq'.neg.trans
    rw [Int.modEq_iff_dvd]
    exact ⟨e,by ring⟩

/-- The common lift by H at width 2H changes the highest signed-sum bit by
the parity of floor(p/8)+floor(q/8)+H/8, for any compatible representatives. -/
theorem sum_lift (d n p q : ℕ) (one : n%8=1) (op : Odd p)
    (prod : p*q≡n [MOD width (d+1)]) :
    sumBit (d+1) n (p+width d)+sumBit (d+1) n p=
      ((p/8+q/8+2^d:ℕ):Bit) := by
  let H:=width d
  let A:=8*H
  let e:=p/8+q/8+2^d
  let a:=partner (d+1) n p
  let b:=partner (d+1) n (p+H)
  have Hform : H=8*2^d := rfl
  have fine : width (d+1)=2*H := by dsimp only [H,width]; rw [pow_succ]; ring
  have modl : 8*width (d+1)=16*H := by rw [fine]; ring
  have pos : 0<H := by dsimp [H,width]; positivity
  have evenH : Even H := by rw [Hform]; exact (by decide : Even 8).mul_right _
  have op' := op.add_even evenH
  have pa : p*a≡n [MOD 16*H] := modl ▸ partner_product (d+1) n p op
  have pb : (p+H)*b≡n [MOD 16*H] := modl ▸ partner_product (d+1) n (p+H) op'
  have small : 16∣2*H := ⟨2^d,by rw [Hform]; ring⟩
  have med : 16∣16*H := dvd_mul_right ..
  have pq := (fine ▸ prod).of_dvd small
  have qa := Nat.ModEq.cancel_left_of_coprime (show Nat.Coprime 16 p from op.coprime_two_left.pow_left 4)
    (pq.trans (pa.of_dvd med).symm)
  have agree := same_low one (pq.of_dvd (by decide : 8∣16))
  have short : p+H ≡ a+8*e*(p+H) [MOD 16] := by
    obtain ⟨j,hj⟩:=op'
    rw [show 8*e*(p+H) = 8*e+16*(e*j) by rw [hj]; ring,←Nat.add_assoc]
    have plain : p+H ≡ a+8*e [MOD 16] := by
      change q%16=a%16 at qa
      change (p+H)%16=(a+8*e)%16
      dsimp only [e]
      rw [Hform]
      omega
    simpa only [←Nat.add_assoc,Nat.add_mul_mod_self_left,Nat.ModEq] using plain
  have scale:=short.mul_left' H
  rw [Nat.mul_comm H 16] at scale
  have both : (p+H)*((p+H)+b) ≡ (p+H)*(p+a+A*e) [MOD 16*H] := by
    calc
      _ = p*(p+H)+((p+H)*b+H*(p+H)) := by ring
      _ ≡ p*(p+H)+(p*a+H*(a+8*e*(p+H))) [MOD 16*H] := ((pb.trans pa.symm).add scale).add_left _
      _ = _ := by dsimp [A]; ring
  have power : 16*H=2^(d+7) := by rw [Hform,pow_add]; ring
  have cop : (16*H).Coprime (p+H) := power ▸ op'.coprime_two_left.pow_left _
  have sums:=Nat.ModEq.cancel_left_of_coprime cop both
  have hm : 2*A=16*H := by dsimp [A]; ring
  have same4 : p%4=(p+H)%4 := by rw [Hform]; omega
  have signedEq:=oriented_shift same4 (hm.symm ▸ sums)
  have posA : 0<A := by dsimp [A]; positivity
  have hh:=div_congr posA signedEq
  rw [Int.add_mul_ediv_left _ _ (by exact_mod_cast posA.ne')] at hh
  push_cast at hh
  have den : 4*(width (d+1):ℤ)=(A:ℤ) := by rw [fine]; dsimp only [A]; push_cast; ring
  simp only [sumBit,den]
  change ((signed (p+H) (p+H+b)/(A:ℤ):ℤ):Bit)+((signed p (p+a)/(A:ℤ):ℤ):Bit)=(e:Bit)
  rw [hh]
  linear_combination CharTwo.add_self_eq_zero ((signed p (p+a)/(A:ℤ):ℤ):Bit)


private theorem sample_sum (d : ℕ) (f : ℕ → Bit) :
    PlusGridAffineSpan.weighted d (fun _ => 1) f = ∑ b∈PlusGridNewtonInversion.sample d, f b := by
  rw [weighted_eq,←sites_eq,sum_image (site_inj d)]
  simp

private theorem single_column (d x : ℕ) (xo : Odd x) :
    PlusGridAffineSpan.weighted d (fun _ => 1) (fun b => (half (width d) b x:Bit)) =
      (x/8:ℕ)+(if d=0 then 0 else (x/2:ℕ):ℕ) := by
  cases d with
  | zero => simp [PlusGridAffineSpan.weighted,width,half,ZMod.natCast_mod]
  | succ j =>
    let g (b : ℕ) := if b%8=1 ∨ b%8=7 then 1 else 0
    have gx (b : ℕ) (even : Even b) : g b=0 := by
      have eq:=Nat.even_iff.mp even
      simp only [g,if_neg (show ¬(b%8=1 ∨ b%8=7) by omega)]
    have per (b k : ℕ) : g (b+8*k)=g b := by simp [g]
    have mir (b : ℕ) (bl : b≤8) : g (8-b)=g b := by unfold g; split_ifs <;> omega
    have cp : (2^j).Coprime x := xo.coprime_two_left.pow_left _
    have h:=DyadicParityLaneCollapse.weighted (l:=4) (m:=2^j) (by decide) (by positivity)
      (by decide) xo cp g gx per mir
    have H : width (j+1)=2*(8*2^j) := by dsimp [width]; rw [pow_succ]; ring
    have width':HalfIndicatorKernel.H ((j+1)+1)/2=8*2^j := by
      dsimp [HalfIndicatorKernel.H]; rw [pow_succ,pow_succ]; omega
    have cf : (∑ b∈range 4,g b*(x/2+x*b/8))=x/2+x/8 := by
      simp [sum_range_succ,g]
    rw [cf] at h
    rw [sample_sum,PlusGridNewtonInversion.sample,sum_filter,width',H]
    simp only [half,ZMod.natCast_mod,Nat.succ_ne_zero,if_false,Nat.cast_add]
    have bit := (ZMod.natCast_eq_natCast_iff ..).mpr h
    simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_add] at bit
    rw [add_comm]
    convert bit using 1
    apply sum_congr rfl
    intro i _
    simp only [g]
    split_ifs <;> simp [Nat.mul_comm i x]

/-- The mask selecting the original numerator in every sibling pair. -/
noncomputable def leftWeight (i : ℕ) : Bit := if i%2=0 then 1 else 0

private theorem left_eq (d : ℕ) (f : ℕ → Bit) :
    PlusGridAffineSpan.weighted (d+1) leftWeight f=PlusGridAffineSpan.weighted d (fun _ => 1) f := by
  rw [PlusGridAffineSpan.weighted]
  have lhs : (fun i => leftWeight (2*i))=(fun _ : ℕ => (1:Bit)) := by funext i; simp [leftWeight]
  have rhs : (fun i => leftWeight (2*i+1))=(fun _ : ℕ => (0:Bit)) := by
    funext i; simp only [leftWeight,if_neg (show ¬(2*i+1)%2=0 by omega)]
  rw [lhs,rhs,weighted_eq d (fun _=>0)]
  simp

open private PrimeFactors.PlusGridAffineSpan.add_read PrimeFactors.PlusGridAffineSpan.congr_read
  from PrimeFactors.PlusGridAffineSpan
open private PrimeFactors.JacobiResidueLift.odd_cast from PrimeFactors.JacobiResidueLift

/-- The left sibling in every pair, taken together, has the same common-lift
difference as the top bit of the natural signed sum. -/
theorem left_lift (d n p q : ℕ) (one : n%8=1) (op : Odd p) (oq : Odd q)
    (prod : p*q≡n [MOD width (d+1)]) :
    PlusGridAffineSpan.weighted (d+1) leftWeight (raw (width (d+1)) (p+width d) (q+width d))+
      PlusGridAffineSpan.weighted (d+1) leftWeight (raw (width (d+1)) p q)=
      ((p/8+q/8+2^d:ℕ):Bit) := by
  let H:=width d
  have Hform : H=8*2^d := rfl
  have fine : width (d+1)=2*H := by dsimp only [H,width]; rw [pow_succ]; ring
  have pos : 0<H := by dsimp [H,width]; positivity
  have evenH : Even H := by rw [Hform]; exact (by decide : Even 8).mul_right _
  have eight : 8∣width (d+1) := ⟨2^(d+1),rfl⟩
  have same:=same_low one (prod.of_dvd eight)
  have delta:=lift_difference pos evenH op oq
  rw [left_eq,left_eq,←PrimeFactors.PlusGridAffineSpan.add_read,fine]
  have wt := PrimeFactors.PlusGridAffineSpan.congr_read d (fun _=>1)
    (f:=fun b=>raw (2*H) (p+H) (q+H) b+raw (2*H) p q b)
    (g:=fun b=>(((p+q+H)/2:ℕ):Bit)+(half H b p:Bit)+(half H b q:Bit))
    (fun b _ sel => delta b (Nat.odd_iff.mpr (by omega)))
  rw [wt,PrimeFactors.PlusGridAffineSpan.add_read,PrimeFactors.PlusGridAffineSpan.add_read,
    single_column d p op,single_column d q oq]
  have oc : Odd ((p+q+H)/2) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp op; rw [Hform]; omega)
  rw [PrimeFactors.JacobiResidueLift.odd_cast oc,weighted_eq]
  simp only [one_mul,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_add]
  have h : ((p/2:ℕ):Bit)=((q/2:ℕ):Bit) := (ZMod.natCast_eq_natCast_iff ..).mpr (by
    change (p/2)%2=(q/2)%2; omega)
  split_ifs <;> simp only [Nat.cast_zero,add_zero,h] <;> abel_nf
  all_goals simp [two_nsmul,CharTwo.add_self_eq_zero,CharTwo.two_eq_zero]

open private PrimeFactors.PlusGridAffineSpan.add_weight from PrimeFactors.PlusGridAffineSpan

/-- A fixed affine parity on the complete raw word representing the natural
output at this public product residue. -/
def Fits (d n : ℕ) (w : ℕ→Bit) (c : Bit) : Prop :=
  ∀ p q : ℕ, Odd p → Odd q → p*q≡n [MOD width d] →
    c+PlusGridAffineSpan.weighted d w (raw (width d) p q)=sumBit d n p

private theorem rearrange : ∀ c x y u v : Bit, (c+x)+(c+y)=u+v → x+u=y+v := by decide +kernel

/-- Every representing mask selects exactly one of each pair of reflected
sibling numerators. This holds for every lift of the public product. -/
theorem opposite_siblings {d n : ℕ} (one : n%8=1) {w : ℕ→Bit} {c : Bit}
    (fits : Fits (d+1) n w c) : ∀ i<2^d, w (2*i)+w (2*i+1)=1 := by
  let v (i : ℕ) := w i+leftWeight i
  let H:=width d
  have evenH : Even H := (by decide : Even 8).mul_right _
  have fine : width (d+1)=2*H := by dsimp [H,width]; rw [pow_succ]; ring
  have inv : LiftInvariant d n v := by
    intro p q op oq prod
    have lifted : (p+H)*(q+H)≡n [MOD width (d+1)] := by
      rw [fine] at prod ⊢
      exact (common_lift evenH op oq).trans prod
    have a:=fits (p+H) (q+H) (op.add_even evenH) (oq.add_even evenH) lifted
    have b:=fits p q op oq prod
    have eq:=(sum_lift d n p q one op prod).trans (left_lift d n p q one op oq prod).symm
    change sumBit (d+1) n (p+H)+sumBit (d+1) n p=_ at eq
    rw [←a,←b] at eq
    dsimp only [v]
    rw [PrimeFactors.PlusGridAffineSpan.add_weight,PrimeFactors.PlusGridAffineSpan.add_weight]
    exact rearrange _ _ _ _ _ eq
  intro i il
  have eq:=equal_siblings one v inv i il
  change w (2*i)+leftWeight (2*i)=w (2*i+1)+leftWeight (2*i+1) at eq
  simp only [leftWeight,Nat.mul_mod_right,if_true,if_neg (show ¬(2*i+1)%2=0 by omega),add_zero] at eq
  rw [←eq,←add_assoc,CharTwo.add_self_eq_zero,zero_add]

private theorem tally (w : ℕ→Bit) (n : ℕ) (pairs : ∀ i<n, w (2*i)+w (2*i+1)=1) :
    ((range (2*n)).filter (fun i=>w i=1)).card=n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have sum : ∑ i∈range (2*n), (if w i=1 then 1 else 0 : ℕ)=n := by
      simpa only [sum_boole,Nat.cast_id] using ih (fun i hi=>pairs i (by omega))
    have pair := pairs n (by omega)
    have table : ∀ a b : Bit, a+b=1 → (if a=1 then 1 else 0 : ℕ)+(if b=1 then 1 else 0)=1 := by decide +kernel
    have delta:=table _ _ pair
    rw [←show (∑ i∈range (2*(n+1)), (if w i=1 then 1 else 0:ℕ)) =
      ((range (2*(n+1))).filter (fun i=>w i=1)).card by simp]
    rw [show 2*(n+1)=(2*n+1)+1 by omega,sum_range_succ,sum_range_succ,sum]
    omega

theorem mask_cost {d n : ℕ} (one : n%8=1) {w : ℕ→Bit} {c : Bit}
    (fits : Fits (d+1) n w c) : ((range (2^(d+1))).filter (fun i=>w i=1)).card=2^d := by
  rw [pow_succ']
  exact tally w _ (opposite_siblings one fits)

/-- Adding kL to the public product moves the un-oriented partner by
kL times the first residue modulo eight. -/
theorem partner_lift (d n p k : ℕ) (op : Odd p) :
    partner d (n+k*width d) p ≡ partner d n p+k*width d*(p%8) [MOD 8*width d] := by
  let H:=width d
  have pp : p*(p%8) ≡ 1 [MOD 8] := by
    change (p*(p%8))%8=1
    rw [Nat.mul_mod,Nat.mod_mod]
    have odd:=Nat.odd_iff.mp op
    rcases (show p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 by omega) with h|h|h|h <;> rw [h]
  have shift:= (pp.mul_right k).mul_left' H
  rw [Nat.mul_comm H 8] at shift
  have form : 8*H=2^(d+6) := by dsimp [H,width]; rw [pow_add]; ring
  have cop : (8*H).Coprime p := form ▸ op.coprime_two_left.pow_left _
  apply Nat.ModEq.cancel_left_of_coprime cop
  apply (partner_product d (n+k*H) p op).trans
  have h:=(partner_product d n p op).add shift
  convert h.symm using 1 <;> ring

/-- The highest public-product lift flips the constant bit for every state. -/
theorem top_product_lift (d n p : ℕ) (op : Odd p) :
    sumBit d (n+4*width d) p=sumBit d n p+1 := by
  let H:=width d
  let A:=4*H
  let a:=partner d n p
  let b:=partner d (n+4*H) p
  have h:=partner_lift d n p 4 op
  have odd : Odd (p%8) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp op; omega)
  obtain ⟨s,eq⟩:=odd
  have Hpos : 0<H := by dsimp [H,width]; positivity
  have ab : b≡a+A [MOD 2*A] := by
    change b≡a+A*(p%8) [MOD 8*H] at h
    rw [eq,show A*(2*s+1)=A+(8*H)*s by dsimp [A]; ring,←Nat.add_assoc] at h
    change b%(2*A)=(a+A)%(2*A)
    rw [show 2*A=8*H by dsimp [A]; ring]
    simpa only [Nat.ModEq,Nat.add_mul_mod_self_left] using h
  have hs : p+b≡p+a+A*1 [MOD 2*A] := by simpa only [mul_one,Nat.add_assoc] using ab.add_left p
  have shift:=oriented_shift (p:=p) (q:=p) rfl hs
  have lp : 0<A := by dsimp [A]; positivity
  have bit:=div_congr lp shift
  rw [Int.add_mul_ediv_left _ _ (by exact_mod_cast lp.ne')] at bit
  push_cast at bit
  exact bit

end PrimeFactors.PlusGridNaturalSum
