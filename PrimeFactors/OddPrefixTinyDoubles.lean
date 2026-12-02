import PrimeFactors.OddPrefixFirstWrap

/-! # Two parities identify a pair with tiny doubled representatives -/

namespace PrimeFactors.OddPrefixTinyDoubles
open OddPrefixFirstWrap OddPrefixShiftKernel

private def carry (t : ℤ) := if t%2=1 then (1:ℤ) else if t<0 then 2 else 0
private def first (r t : ℤ) := ((t+carry t*r)/2)%2
private def second (t : ℤ) := (t+(if t<0 then 1 else 0))%2

private def smallInt (x : Fin 13) : ℤ := (x.val:ℤ)-6

private theorem table :
    ∀(r : Fin 2) (a b c e : Fin 13),
      let R:ℤ:=2*r.val+1
      let x:=smallInt a
      let y:=smallInt b
      let z:=smallInt c
      let w:=smallInt e
      x≠0 → y≠0 → z≠0 → w≠0 → x*y=z*w →
      (first R x+first R y)%2=(first R z+first R w)%2 →
      (second x+second y)%2=(second z+second w)%2 → Equivalent x y z w := by
  unfold Equivalent; decide +kernel

/-- The assumptions concern the canonical residues of twice each ending. -/
noncomputable def Tiny {d : ℕ} (a : U d) : Prop := magnitude d (2*a.val).val≤6

private theorem rep {d : ℕ} [Fact d.Prime] (large : 72<d) (a : U d) (tiny : Tiny a) :
    ∃ t : ℤ, -6≤t ∧ t≤6 ∧ t≠0 ∧ (t:ZMod d)=2*a.val := by
  let v:=2*a.val
  have two : (2:ZMod d)≠0:=fun z=>Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega)
    ((ZMod.natCast_zmod_eq_zero_iff_dvd 2 d).mp (by simpa using z))
  have pos : 0<v.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero v).not.mpr (mul_ne_zero two a.ne_zero))
  have vd:=v.val_lt
  change min v.val (d-v.val)≤6 at tiny
  by_cases le : v.val≤6
  · exact ⟨v.val,by omega,by omega,by omega,by rw [Int.cast_natCast,ZMod.natCast_zmod_val]⟩
  · refine ⟨(v.val:ℤ)-d,by omega,by omega,by omega,?_⟩
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_self,sub_zero,ZMod.natCast_zmod_val]

/-- Recover both tested parity bits from a signed doubled representative,
using only d modulo four. -/
private theorem observed {d : ℕ} [Fact d.Prime] (odd : Odd d) (large : 72<d)
    (a : U d) (t : ℤ) (lo : -6≤t) (hi : t≤6) (val : (t:ZMod d)=2*a.val) :
    (column a 1:Bit)=(first ((d:ℤ)%4) t:ℤ) ∧ (column a 2:Bit)=(second t:ℤ) := by
  let x:=a.val.val
  have xp : 0<x:=Nat.pos_of_ne_zero ((ZMod.val_eq_zero a.val).not.mpr a.ne_zero)
  have xd : x<d:=a.val.val_lt
  have dp : 0<(d:ℤ):=by omega
  have od : (d:ℤ)%2=1 := by exact_mod_cast Nat.odd_iff.mp odd
  have cong : t≡2*(x:ℤ) [ZMOD d] := by
    apply (ZMod.intCast_eq_intCast_iff ..).mp
    rw [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact val
  obtain ⟨k,eq⟩:=Int.modEq_iff_dvd.mp cong
  have k0 : 0≤k := by
    by_contra! kn
    have := mul_le_mul_of_nonneg_left (by omega : k≤ -1) dp.le
    linarith
  have k2 : k≤2 := by
    by_contra! kg
    have := mul_le_mul_of_nonneg_left (by omega : 3≤k) dp.le
    linarith
  have one : (x:ℤ)%2=first ((d:ℤ)%4) t := by
    interval_cases k <;> simp only [mul_zero,mul_one,mul_two] at eq <;>
      dsimp [first,carry] <;> split_ifs <;> omega
  have sc : (((2:ZMod d)*a.val).val:ℤ)%2=second t := by
    have showVal (u : ℕ) (ud : u<d) (congr : (u:ZMod d)=2*a.val) :
        (2*a.val).val=u := by rw [←congr,ZMod.val_natCast,Nat.mod_eq_of_lt ud]
    by_cases nonneg : 0≤t
    · have eqn : (t.toNat:ℤ)=t:=Int.toNat_of_nonneg nonneg
      have zcast : (t.toNat:ZMod d)=2*a.val := by rw [←Int.cast_natCast (R:=ZMod d),eqn,val]
      have vv:=showVal t.toNat (by omega) zcast
      rw [vv,eqn]; simp [second,not_lt.mpr nonneg]
    · have pos' : 0≤t+(d:ℤ) := by omega
      have unit : (((t+d).toNat:ℕ):ZMod d)=2*a.val := by
        rw [←Int.cast_natCast (R:=ZMod d),Int.toNat_of_nonneg pos',Int.cast_add,Int.cast_natCast,ZMod.natCast_self,add_zero,val]
      have vv:=showVal (t+d).toNat (by omega) unit
      rw [vv,Int.toNat_of_nonneg pos']; dsimp [second]; split_ifs <;> omega
  constructor
  · change ((1*a.val).val:Bit)=_
    rw [one_mul]
    rw [←Int.cast_natCast (R:=Bit)]
    apply (ZMod.intCast_eq_intCast_iff ..).mpr
    change (x:ℤ)%2=first ((d:ℤ)%4) t%2
    simpa [first] using one
  · change (((2:ZMod d)*a.val).val:Bit)=_
    rw [←Int.cast_natCast (R:=Bit)]
    apply (ZMod.intCast_eq_intCast_iff ..).mpr
    simpa [Int.ModEq,second] using sc

private theorem encode (t : ℤ) (lo : -6≤t) (hi : t≤6) : ∃i:Fin 13,smallInt i=t := by
  refine ⟨⟨(t+6).toNat,by omega⟩,?_⟩
  dsimp [smallInt]; omega

/-- Agreement at the first two sites suffices when every doubled ending
has a signed representative of magnitude at most six. -/
theorem identify {d : ℕ} [Fact d.Prime] (odd : Odd d) (large : 72<d) {a b c e : U d}
    (prod : a*b=c*e) (ha : Tiny a) (hb : Tiny b) (hc : Tiny c) (he : Tiny e)
    (one : Agrees a b c e 1) (two : Agrees a b c e 2) : Equivalent a b c e := by
  obtain ⟨x,xl,xh,xn,xv⟩:=rep large a ha
  obtain ⟨y,yl,yh,yn,yv⟩:=rep large b hb
  obtain ⟨z,zl,zh,zn,zv⟩:=rep large c hc
  obtain ⟨w,wl,wh,wn,wv⟩:=rep large e he
  have P : a.val*b.val=c.val*e.val := congrArg Units.val prod
  have cong : x*y≡z*w [ZMOD d] := by
    apply (ZMod.intCast_eq_intCast_iff ..).mp
    rw [Int.cast_mul,Int.cast_mul,xv,yv,zv,wv]
    linear_combination 4*P
  have bound {t u : ℤ} (tl : -6≤t) (th : t≤6) (ul : -6≤u) (uh : u≤6) : |t*u|≤36 := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨tl,th⟩) (abs_le.mpr ⟨ul,uh⟩) (abs_nonneg _) (by decide)
  have pe : x*y=z*w := by
    have width:=((abs_sub _ _).trans (add_le_add (bound zl zh wl wh) (bound xl xh yl yh)))
    have eq:=Int.eq_zero_of_abs_lt_dvd (Int.modEq_iff_dvd.mp cong) (by omega : |z*w-x*y|<(d:ℤ))
    linarith
  obtain ⟨a1,a2⟩:=observed odd large a x xl xh xv
  obtain ⟨b1,b2⟩:=observed odd large b y yl yh yv
  obtain ⟨c1,c2⟩:=observed odd large c z zl zh zv
  obtain ⟨e1,e2⟩:=observed odd large e w wl wh wv
  let R:=(d:ℤ)%4
  have read1 : (first R x+first R y)%2=(first R z+first R w)%2 := by
    apply (ZMod.intCast_eq_intCast_iff ..).mp
    push_cast only [Int.cast_add]
    simpa only [Agrees,Nat.cast_one,a1,b1,c1,e1] using one
  have read2 : (second x+second y)%2=(second z+second w)%2 := by
    apply (ZMod.intCast_eq_intCast_iff ..).mp
    push_cast only [Int.cast_add]
    simpa only [Agrees,Nat.cast_ofNat,a2,b2,c2,e2] using two
  obtain ⟨i,ei⟩:=encode x xl xh
  obtain ⟨j,ej⟩:=encode y yl yh
  obtain ⟨s,es⟩:=encode z zl zh
  obtain ⟨t,et⟩:=encode w wl wh
  have ro : ∃r:Fin 2,2*(r.val:ℤ)+1=R := by
    have od:=Nat.odd_iff.mp odd
    dsimp [R]
    by_cases h : d%4=1
    · exact ⟨0,by norm_num; omega⟩
    · exact ⟨1,by norm_num; omega⟩
  obtain ⟨r,rr⟩:=ro
  have tab:=table r i j s t
  dsimp only at tab
  rw [rr,ei,ej,es,et] at tab
  have solved:=tab xn yn zn wn pe read1 read2
  have nz : (2:ZMod d)≠0:=fun v=>Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega)
    ((ZMod.natCast_zmod_eq_zero_iff_dvd 2 d).mp (by simpa using v))
  have lift {u v : U d} {f g : ℤ} (uv : (f:ZMod d)=2*u.val)
      (vv : (g:ZMod d)=2*v.val) (eq : f=g) : u=v := by
    apply Units.ext
    apply mul_left_cancel₀ nz
    rw [←uv,←vv,eq]
  have liftNeg {u v : U d} {f g : ℤ} (uv : (f:ZMod d)=2*u.val)
      (vv : (g:ZMod d)=2*v.val) (eq : f= -g) : u= -v := by
    apply lift uv (g:=-g) _ eq
    rw [Int.cast_neg,vv,Units.val_neg,mul_neg]
  rcases solved with ⟨ac,be⟩|⟨ae,bc⟩|⟨ac,be⟩|⟨ae,bc⟩
  · exact Or.inl ⟨lift xv zv ac,lift yv wv be⟩
  · exact Or.inr (Or.inl ⟨lift xv wv ae,lift yv zv bc⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨liftNeg xv zv ac,liftNeg yv wv be⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨liftNeg xv wv ae,liftNeg yv zv bc⟩))

end PrimeFactors.OddPrefixTinyDoubles
