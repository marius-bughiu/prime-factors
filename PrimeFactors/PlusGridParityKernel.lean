import PrimeFactors.HalfIndicatorKernel
import PrimeFactors.DyadicParityLaneCollapse

/-! # Distinguishing powers of five from the two positive-square lanes

The restricted samples use powers of 25. Each of the two possible parities of a
power-of-five index has an antiperiodic profile. The parity of a full window
of two translates reveals the parity of their index sum. The known product
separates the two profiles, after which the half-indicator kernel applies. -/

namespace PrimeFactors.PlusGridParityKernel

open Finset HalfIndicatorKernel

private theorem window (f : ℕ → Bit) (D u : ℕ) (anti : ∀ j, f (j+D)=f j+1) :
    (∑ j∈range D, f (j+u)) = (∑ j∈range D, f j) + (u:Bit) := by
  induction u with
  | zero => simp
  | succ u ih =>
    let g (j : ℕ) := f (j+u)
    have h := (sum_range_succ' g D).symm.trans (sum_range_succ g D)
    change (∑ j∈range D, f (j+1+u)) + f (0+u) =
      (∑ j∈range D, f (j+u)) + f (D+u) at h
    simp only [zero_add, Nat.add_comm D u, anti, ih] at h
    simp only [show ∀ j, j+1+u=j+(u+1) by omega] at h
    push_cast
    linear_combination h

/-- Summing two shifted profiles over a full even window removes their
common offset and reads the parity of the sum of their shift indices. -/
theorem window_parity (f : ℕ → Bit) {D : ℕ} (evenD : Even D)
    (anti : ∀ j, f (j+D)=f j+1) (u v : ℕ) (s : Bit) :
    (∑ j∈range D, (s+f (j+u)+f (j+v))) = (u:Bit)+(v:Bit) := by
  obtain ⟨k, hk⟩ := evenD
  have zero : (D:Bit)=0 := by rw [hk]; push_cast; exact CharTwo.add_self_eq_zero _
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,zero,zero_mul,
    zero_add,window f D u anti,window f D v anti]
  linear_combination (CharTwo.add_self_eq_zero (∑ j∈range D,f j))

/-- The first-half generator profile for the exponent lane e. -/
noncomputable def profile (d e x : ℕ) : Bit := column (d+1) (2*x+e) 1

open private PrimeFactors.HalfIndicatorKernel.five_flip from PrimeFactors.HalfIndicatorKernel

theorem profile_flip (d e j : ℕ) :
    profile d e (j+2^d)=profile d e j+1 := by
  have h := PrimeFactors.HalfIndicatorKernel.five_flip (d+1) (2*j+e) (j:=1) (by decide)
  change column (d+1) (2*j+e+2^(d+1)) 1=_ at h
  simpa only [profile,show 2*(j+2^d)+e=2*j+e+2^(d+1) by rw [pow_succ]; omega] using h

/-- At fixed product index parity, equality of the restricted profiles
determines the lane, the orientation bit, and the unordered pair of distinct
indices. Repeated indices contribute the zero translation vector. -/
theorem restricted_pairs {d e k a b c z : ℕ} (pos : 0<d) (el : e<2) (kl : k<2)
    (al : a<2^d) (bl : b<2^d) (cl : c<2^d) (zl : z<2^d)
    (product : a+b+e ≡ c+z+k [MOD 2]) (s t : Bit) :
    (∀ j, s+profile d e (j+a)+profile d e (j+b) =
      t+profile d k (j+c)+profile d k (j+z)) ↔
      e=k ∧ s=t ∧ ((a=b ∧ c=z) ∨ (a=c ∧ b=z) ∨ (a=z ∧ b=c)) := by
  constructor
  · intro agree
    have evenD : Even (2^d) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
      rw [pow_succ]; exact even_two.mul_left _
    have same := Finset.sum_congr (rfl : range (2^d) = _) (fun j _ => agree j)
    rw [window_parity _ evenD (profile_flip d e), window_parity _ evenD (profile_flip d k)] at same
    have equal : (a+b)%2 = (c+z)%2 := by
      have h : ((a+b:ℕ):Bit) = ((c+z:ℕ):Bit) := by push_cast; exact same
      exact (ZMod.natCast_eq_natCast_iff ..).mp h
    change (a+b+e)%2=(c+z+k)%2 at product
    have ek : e=k := by omega
    subst k
    exact ⟨rfl,(pairs d _ (profile_flip d e) al bl cl zl s t).mp agree⟩
  · rintro ⟨rfl, h⟩
    exact (pairs d _ (profile_flip d e) al bl cl zl s t).mpr h


open DyadicParityLaneCollapse JacobiResidueLift

/-- A raw reading is the sum of the known product column, its constant
product carry, and the two half-indicator columns at an odd multiplier. -/
theorem split_raw {L : ℕ} (pos : 0<L) (p q b : ℕ) (bo : Odd b) :
    (threeFloors L p q b : Bit) =
      (half L b ((p*q)%L):Bit) + ((p*q/L:ℕ):Bit) +
        (half L b p:Bit) + (half L b q:Bit) := by
  have normal (n : ℕ) : ((n%2:ℕ):Bit)=(n:Bit) := ZMod.natCast_mod n 2
  have T : b*(p*q)=b*((p*q)%L)+L*(b*(p*q/L)) := by
    conv_lhs => rw [←Nat.mod_add_div (p*q) L]
    ring
  have bone : (b:Bit)=1 := by
    obtain ⟨j,hj⟩ := bo
    rw [hj]; push_cast; simp only [CharTwo.two_eq_zero,zero_mul,zero_add]
  simp only [threeFloors,half,normal,T,Nat.add_mul_div_left _ _ pos,Nat.cast_add,Nat.cast_mul,
    bone,one_mul]

/-- For canonical factor residues, the first raw observation supplies the
extra product bit that distinguishes diagonal residue pairs. -/
theorem product_lift {L p q c z : ℕ} (pl : p<L) (ql : q<L) (cl : c<L) (zl : z<L)
    (product : p*q ≡ c*z [MOD L]) (first : threeFloors L p q 1 ≡ threeFloors L c z 1 [MOD 2]) :
    p*q ≡ c*z [MOD 2*L] := by
  simp only [threeFloors,one_mul,Nat.div_eq_of_lt pl,Nat.div_eq_of_lt ql,
    Nat.div_eq_of_lt cl,Nat.div_eq_of_lt zl,add_zero] at first
  have remx:=Nat.mod_add_div ((p*q)%(2*L)) L
  have remy:=Nat.mod_add_div ((c*z)%(2*L)) L
  have div : L∣2*L := dvd_mul_left ..
  rw [Nat.mod_mod_of_dvd _ div] at remx remy
  change (p*q)%L=(c*z)%L at product
  change (p*q/L)%2=(c*z/L)%2 at first
  change (p*q)%(2*L)=(c*z)%(2*L)
  rw [←remx,←remy,product]
  congr 2
  simpa only [←Nat.mod_mul_left_div_self] using first

/-- Two oriented diagonal residues, both 1 mod 4, are equal modulo L as soon
as their squares agree modulo 2L. This also handles the two square-root lifts. -/
theorem diagonal {k x y : ℕ} (xone : x%4=1) (yone : y%4=1)
    (lift : x*x ≡ y*y [MOD 2*2^k]) : x ≡ y [MOD 2^k] := by
  let w := (x+y)/2
  have sum : 2*w=x+y := by dsimp [w]; omega
  have oddw : Odd w := Nat.odd_iff.mpr (by dsimp [w]; omega)
  have joined := lift.add_right (x*y)
  have l : x*x+x*y=2*(w*x) := by rw [←mul_assoc,sum]; ring
  have r : y*y+x*y=2*(w*y) := by rw [←mul_assoc,sum]; ring
  rw [l,r] at joined
  exact Nat.ModEq.cancel_left_of_coprime (oddw.coprime_two_left.pow_left k)
    (Nat.ModEq.mul_left_cancel' (by decide) joined)

/-- Storing only the lower of a sample and its reflection preserves its two
factor columns. Lifting a sample by L adds the same bit to each column. -/
private theorem half_reduce {L : ℕ} (pos : 0<L) (j p : ℕ) (jo : Odd j) :
    (half L j p:Bit)=(half L j (p%L):Bit)+(p/L:ℕ) := by
  have split : j*p=j*(p%L)+L*(j*(p/L)) := by
    conv_lhs => rw [←Nat.mod_add_div p L]
    ring
  have one : (j:Bit)=1 := by
    obtain ⟨m,hm⟩:=jo
    rw [hm]; push_cast; simp only [CharTwo.two_eq_zero,zero_mul,zero_add]
  simp only [half, ZMod.natCast_mod,split,Nat.add_mul_div_left _ _ pos,Nat.cast_add,
    Nat.cast_mul,one,one_mul]

private theorem half_swap (L b x : ℕ) : half L b x=half L x b := by
  simp only [half,Nat.mul_comm b x]

/-- For an odd sample congruent to 1 modulo 8, equality of the two-column
readings on the restricted lower window suffices. -/
theorem extend_samples {L p q c z : ℕ} (lp : 0<L) (eight : 8∣L)
    (po : Odd p) (qo : Odd q) (co : Odd c) (zo : Odd z)
    (readings : ∀ b<L/2, (b%8=1 ∨ b%8=7) →
      (half L b p:Bit)+(half L b q:Bit)=(half L b c:Bit)+(half L b z:Bit))
    {m : ℕ} (mo : m%8=1) :
    (half L m p:Bit)+(half L m q:Bit)=(half L m c:Bit)+(half L m z:Bit) := by
  let b := m%L
  have b8 : b%8=1 := (Nat.mod_mod_of_dvd m eight).trans mo
  have bl : b<L := Nat.mod_lt _ lp
  have bo : Odd b := Nat.odd_iff.mpr (by omega)
  have four : 4∣L := (by decide : 4∣8).trans eight
  have reduce (w : ℕ) (wo : Odd w) :
      (half L m w:Bit)=(half L b w:Bit)+(m/L:ℕ) := by
    rw [half_swap L m,half_swap L b]
    exact half_reduce lp _ _ wo
  have someb : (half L b p:Bit)+(half L b q:Bit)=(half L b c:Bit)+(half L b z:Bit) := by
    by_cases low : b<L/2
    · exact readings b low (Or.inl b8)
    · obtain ⟨k,hk⟩:=eight
      have ml : L-b<L/2 := by omega
      have m7 : (L-b)%8=7 := by omega
      have flip (w : ℕ) (wo : Odd w) : half L b w=half L (L-b) w := by
        rw [half_swap L b,half_swap L (L-b)]
        exact complementary_halves lp four wo bo (by omega)
      simpa only [flip p po,flip q qo,flip c co,flip z zo] using readings (L-b) ml (Or.inr m7)
  rw [reduce p po,reduce q qo,reduce c co,reduce z zo]
  linear_combination someb

private theorem power_mod16 (i : ℕ) : 5^i ≡ 1+4*i [MOD 16] := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [pow_succ]
    apply (ih.mul_right 5).trans
    change ((1+4*i)*5)%16=(1+4*(i+1))%16
    omega

private theorem width_form (d : ℕ) : H (d+1)=2^(d+3) := by
  simp [H,pow_succ]; ring

private theorem selected (j : ℕ) : 5^(2*j)%8=1 := by
  have h := (power_mod16 (2*j)).of_dvd (by decide : 8∣16)
  change _%8=_%8 at h
  omega

private theorem rep_columns {d x a e : ℕ} (rep : x ≡ 5^(2*a+e) [MOD H (d+1)]) :
    ∃ s : Bit, ∀ j, (half (H (d+1)) (5^(2*j)) x : Bit)= s+profile d e (j+a) := by
  let L:=H (d+1)
  let u:=5^(2*a+e)
  have pos : 0<L := by dsimp [L,H]; positivity
  refine ⟨((x/L:ℕ):Bit)+(u/L:ℕ),?_⟩
  intro j
  let m:=5^(2*j)
  have odd : Odd m := (by decide : Odd 5).pow
  change (half L m x:Bit)=_+_
  have eq : (half L m x:Bit)=(half L m u:Bit)+((x/L:ℕ):Bit)+(u/L:ℕ) := by
    have r:=half_reduce pos m x odd
    have s:=half_reduce pos m u odd
    change x%L=u%L at rep
    rw [rep] at r
    linear_combination r-s - CharTwo.add_self_eq_zero ((u/L:ℕ):Bit)
  have value : (half L m u:Bit)=profile d e (j+a) := by
    simp only [L,m,u,profile,column,half,one_mul,←pow_add,
      show 2*j+(2*a+e)=2*(j+a)+e by omega]
  rw [eq,value]
  abel

private theorem eight_width (d : ℕ) : 8 ∣ H (d+1) := by
  refine ⟨2^d,?_⟩
  simp [H,pow_succ]; ring

private theorem sixteen_width {d : ℕ} (hd : 0<d) : 16 ∣ H (d+1) := by
  obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  refine ⟨2^t,?_⟩
  simp [H,pow_succ]; ring

private theorem label_pair {d p q : ℕ} (p4 : p%4=1) (q4 : q%4=1) (one : (p*q)%8=1) :
    ∃ a b e : ℕ, a<2^d ∧ b<2^d ∧ e<2 ∧
      p ≡ 5^(2*a+e) [MOD H (d+1)] ∧ q ≡ 5^(2*b+e) [MOD H (d+1)] := by
  obtain ⟨u,ul,hu⟩:=five_representative d p4
  obtain ⟨v,vl,hv⟩:=five_representative d q4
  have width : 2*H d=H (d+1) := by simp [H,pow_succ]; ring
  rw [width] at hu hv
  have prod := (hu.mul hv).of_dvd (eight_width d)
  rw [←pow_add] at prod
  have reduced := prod.trans ((power_mod16 (u+v)).of_dvd (by decide : 8∣16))
  change (p*q)%8=(1+4*(u+v))%8 at reduced
  have parity : u%2=v%2 := by omega
  refine ⟨u/2,v/2,u%2,by omega,by omega,by omega,?_,?_⟩
  · simpa only [show 2*(u/2)+u%2=u by omega] using hu
  · simpa only [show 2*(v/2)+u%2=v by omega] using hv

private theorem product_parity {d p q c z a b l h e k : ℕ} (hd : 0<d)
    (ra : p ≡ 5^(2*a+e) [MOD H (d+1)]) (rb : q ≡ 5^(2*b+e) [MOD H (d+1)])
    (rl : c ≡ 5^(2*l+k) [MOD H (d+1)]) (rh : z ≡ 5^(2*h+k) [MOD H (d+1)])
    (product : p*q ≡ c*z [MOD H (d+1)]) :
    a+b+e ≡ l+h+k [MOD 2] := by
  have total := (((ra.mul rb).symm.trans product).trans (rl.mul rh)).of_dvd (sixteen_width hd)
  rw [←pow_add,←pow_add] at total
  have final:=((power_mod16 _).symm.trans total).trans (power_mod16 _)
  change (1+4*(2*a+e+(2*b+e)))%16=(1+4*(2*l+k+(2*h+k)))%16 at final
  change (a+b+e)%2=(l+h+k)%2
  omega

/-- The restricted raw observations recover the oriented canonical pair,
including diagonal pairs, for every L=8*2^d with d>0. Here the simultaneous
orientation selects the representatives that are 1 modulo 4. -/
theorem oriented {d p q c z : ℕ} (hd : 0<d)
    (pl : p<H (d+1)) (ql : q<H (d+1)) (cl : c<H (d+1)) (zl : z<H (d+1))
    (p4 : p%4=1) (q4 : q%4=1) (c4 : c%4=1) (z4 : z%4=1)
    (one : (p*q)%8=1) (product : p*q ≡ c*z [MOD H (d+1)])
    (readings : ∀ b<H (d+1)/2, (b%8=1 ∨ b%8=7) →
      threeFloors (H (d+1)) p q b ≡ threeFloors (H (d+1)) c z b [MOD 2]) :
    (p=c ∧ q=z) ∨ (p=z ∧ q=c) := by
  let L := H (d+1)
  have lp : 0<L := by dsimp [L,H]; positivity
  have wide : 1<L/2 := by obtain ⟨k,eq⟩:=eight_width d; change 1<H (d+1)/2; omega
  have odd (w : ℕ) (hw : w%4=1) : Odd w := Nat.odd_iff.mpr (by omega)
  have lift := product_lift pl ql cl zl product (readings 1 wide (by decide))
  have cancel (b : ℕ) (bl : b<L/2) (lane : b%8=1 ∨ b%8=7) :
      (half L b p:Bit)+(half L b q:Bit)=(half L b c:Bit)+(half L b z:Bit) := by
    have hh : ((threeFloors L p q b:ℕ):Bit)=((threeFloors L c z b:ℕ):Bit) :=
      (ZMod.natCast_eq_natCast_iff ..).mpr (readings b bl lane)
    have bo : Odd b := Nat.odd_iff.mpr (by omega)
    rw [split_raw lp p q b bo,split_raw lp c z b bo] at hh
    have quot : ((p*q/L:ℕ):Bit)=((c*z/L:ℕ):Bit) := by
      apply (ZMod.natCast_eq_natCast_iff ..).mpr
      change (p*q/L)%2=(c*z/L)%2
      rw [←Nat.mod_mul_left_div_self,←Nat.mod_mul_left_div_self]
      exact congrArg (· /L) lift
    change (p*q)%L=(c*z)%L at product
    rw [quot,product] at hh
    linear_combination hh
  have other : (c*z)%8=1 := Eq.trans (product.of_dvd (eight_width d)).symm one
  obtain ⟨a,b,e,al,bl,el,ra,rb⟩:=label_pair (d:=d) p4 q4 one
  obtain ⟨l,h,k,ll,hl,kl,rl,rh⟩:=label_pair (d:=d) c4 z4 other
  obtain ⟨sa,fa⟩:=rep_columns ra
  obtain ⟨sb,fb⟩:=rep_columns rb
  obtain ⟨sl,fl⟩:=rep_columns rl
  obtain ⟨sh,fh⟩:=rep_columns rh
  have data (j : ℕ) : (sa+sb)+profile d e (j+a)+profile d e (j+b) =
      (sl+sh)+profile d k (j+l)+profile d k (j+h) := by
    have row:=extend_samples lp (eight_width d) (odd p p4) (odd q q4) (odd c c4) (odd z z4)
      cancel (selected j)
    change (half (H (d+1)) _ p:Bit)+_=(half (H (d+1)) _ c:Bit)+_ at row
    rw [fa,fb,fl,fh] at row
    linear_combination row
  obtain ⟨rfl,_,eq⟩:=(restricted_pairs hd el kl al bl ll hl (product_parity hd ra rb rl rh product)
    (sa+sb) (sl+sh)).mp data
  rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain rfl: p=q := (ra.trans rb.symm).eq_of_lt_of_lt pl ql
    obtain rfl: c=z := (rl.trans rh.symm).eq_of_lt_of_lt cl zl
    rw [width_form] at lift
    have eq := diagonal p4 c4 lift
    rw [←width_form] at eq
    exact Or.inl ⟨eq.eq_of_lt_of_lt pl cl,eq.eq_of_lt_of_lt pl cl⟩
  · exact Or.inl ⟨(ra.trans rl.symm).eq_of_lt_of_lt pl cl,(rb.trans rh.symm).eq_of_lt_of_lt ql zl⟩
  · exact Or.inr ⟨(ra.trans rh.symm).eq_of_lt_of_lt pl zl,(rb.trans rl.symm).eq_of_lt_of_lt ql cl⟩

private theorem oriented_eight {p q c z : ℕ} (pl : p<8) (ql : q<8) (cl : c<8) (zl : z<8)
    (p4 : p%4=1) (q4 : q%4=1) (c4 : c%4=1) (z4 : z%4=1)
    (one : (p*q)%8=1) (product : p*q ≡ c*z [MOD 8])
    (first : threeFloors 8 p q 1 ≡ threeFloors 8 c z 1 [MOD 2]) :
    (p=c ∧ q=z) ∨ (p=z ∧ q=c) := by
  have cases (x : ℕ) (xl : x<8) (x4 : x%4=1) : x=1 ∨ x=5 := by omega
  rcases cases p pl p4 with rfl|rfl <;> rcases cases q ql q4 with rfl|rfl <;>
    rcases cases c cl c4 with rfl|rfl <;> rcases cases z zl z4 with rfl|rfl <;>
    norm_num [threeFloors,Nat.ModEq] at *

/-- The canonical choice from x and L−x is the residue that is 1 modulo 4.
For a pair with product 1 mod 8, both signs change together. -/
def orient (L x : ℕ) := if x%4=1 then x else L-x

open private PrimeFactors.JacobiResidueLift.half_congr from PrimeFactors.JacobiResidueLift

private theorem orientation {L p q : ℕ} (four : 4∣L) (pl : p<L) (ql : q<L) (one : (p*q)%8=1) :
    orient L p<L ∧ orient L q<L ∧ orient L p%4=1 ∧ orient L q%4=1 ∧
      orient L p*orient L q ≡ p*q [MOD 2*L] ∧
      (∀ b, Odd b → threeFloors L (orient L p) (orient L q) b ≡ threeFloors L p q b [MOD 2]) := by
  have opq : Odd (p*q) := Nat.odd_iff.mpr (by omega)
  obtain ⟨op,oq⟩:=Nat.odd_mul.mp opq
  have p2:=Nat.odd_iff.mp op
  have q2:=Nat.odd_iff.mp oq
  have pq4 : (p*q)%4=1 := by omega
  rw [Nat.mul_mod] at pq4
  rcases (show p%4=1 ∨ p%4=3 by omega) with p4|p4
  · have q4 : q%4=1 := by rw [p4] at pq4; simp at pq4; exact pq4
    simp only [orient,p4,q4,if_true]
    exact ⟨pl,ql,True.intro,True.intro,Nat.ModEq.rfl,fun _ _ => Nat.ModEq.rfl⟩
  · have q4 : q%4=3 := by rw [p4] at pq4; omega
    have pn : p%4≠1 := by omega
    have qn : q%4≠1 := by omega
    simp only [orient,if_neg pn,if_neg qn]
    obtain ⟨n,hn⟩:=four
    have prod : (L-p)*(L-q) ≡ p*q [MOD 2*L] := by
      apply Nat.modEq_iff_dvd.mpr
      use (p:ℤ)/2 + (q:ℤ)/2 + 1 - (L:ℤ)/2
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub pl.le,Nat.cast_sub ql.le]
      have evenL : (L:ℤ)=2*((L:ℤ)/2) := by omega
      have hp : (p:ℤ)=2*((p:ℤ)/2)+1 := by omega
      have hq : (q:ℤ)=2*((q:ℤ)/2)+1 := by omega
      push_cast
      nlinarith only [congrArg (fun t : ℤ => (L:ℤ)*t) evenL,
        congrArg (fun t : ℤ => (L:ℤ)*t) hp,congrArg (fun t : ℤ => (L:ℤ)*t) hq]
    refine ⟨by omega,by omega,by omega,by omega,prod,?_⟩
    intro b bo
    have eq:=PrimeFactors.JacobiResidueLift.half_congr (prod.mul_left b)
    have pcol:=complementary_halves (by omega : 0<L) (show 4∣L from ⟨n,hn⟩) bo op
      (show p+(L-p)=L by omega)
    have qcol:=complementary_halves (by omega : 0<L) (show 4∣L from ⟨n,hn⟩) bo oq
      (show q+(L-q)=L by omega)
    unfold half at pcol qcol
    exact ((show b*((L-p)*(L-q))/L ≡ b*(p*q)/L [MOD 2] from eq).add
      (show b*(L-p)/L ≡ b*p/L [MOD 2] from pcol.symm)).add qcol.symm

/-- For every power of two L=8*2^d, equal public product residues 1 mod 8
and just the lower positive-square sample lanes determine the unordered
residue pair up to simultaneous negation. This includes equal endings. -/
theorem raw {d p q c z : ℕ} (pl : p<H (d+1)) (ql : q<H (d+1)) (cl : c<H (d+1)) (zl : z<H (d+1))
    (one : (p*q)%8=1) (product : p*q ≡ c*z [MOD H (d+1)])
    (readings : ∀ b<H (d+1)/2, (b%8=1 ∨ b%8=7) →
      threeFloors (H (d+1)) p q b ≡ threeFloors (H (d+1)) c z b [MOD 2]) :
    let L := H (d+1)
    (orient L p=orient L c ∧ orient L q=orient L z) ∨
    (orient L p=orient L z ∧ orient L q=orient L c) := by
  let L:=H (d+1)
  have four : 4∣L := (by decide : 4∣8).trans (eight_width d)
  have co : (c*z)%8=1 := Eq.trans (product.of_dvd (eight_width d)).symm one
  obtain ⟨pl',ql',p4,q4,pp,ph⟩:=orientation four pl ql one
  obtain ⟨cl',zl',c4,z4,cc,ch⟩:=orientation four cl zl co
  have lower : L∣2*L := dvd_mul_left ..
  have prod := ((pp.of_dvd lower).trans product).trans (cc.of_dvd lower).symm
  have first : (orient L p*orient L q)%8=1 := Eq.trans
    (pp.of_dvd ((eight_width d).trans lower)) one
  have eqs (b : ℕ) (bl : b<L/2) (lane : b%8=1 ∨ b%8=7) :
      threeFloors L (orient L p) (orient L q) b ≡ threeFloors L (orient L c) (orient L z) b [MOD 2] := by
    have bo := Nat.odd_iff.mpr (show b%2=1 by omega)
    exact ((ph b bo).trans (readings b bl lane)).trans (ch b bo).symm
  by_cases pos : 0<d
  · exact oriented pos pl' ql' cl' zl' p4 q4 c4 z4 first prod eqs
  · obtain rfl : d=0 := by omega
    exact oriented_eight pl' ql' cl' zl' p4 q4 c4 z4 first prod (eqs 1 (by decide) (by decide))

end PrimeFactors.PlusGridParityKernel
