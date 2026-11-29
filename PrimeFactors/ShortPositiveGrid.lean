import PrimeFactors.AllWidthNativeClassification

/-! # The last positive-grid coordinate distinguishes just the two diagonal states

Removing the final Pascal coordinate identifies sample vectors up to addition
of a constant. At fixed product this loses only a common-ending lift. -/

namespace PrimeFactors.ShortPositiveGrid

open Finset HalfIndicatorKernel PlusGridParityKernel PlusGridNewtonInversion
open DyadicParityLaneCollapse JacobiResidueLift EvenMomentFactorialBounds
open PeriodicMomentCongruence QuadraticMomentPolynomial NegativeEightTamePair
open private PrimeFactors.PlusGridParityKernel.orientation PrimeFactors.PlusGridParityKernel.eight_width
  PrimeFactors.PlusGridParityKernel.label_pair PrimeFactors.PlusGridParityKernel.rep_columns
  PrimeFactors.PlusGridParityKernel.selected PrimeFactors.PlusGridParityKernel.product_parity
  from PrimeFactors.PlusGridParityKernel

private theorem translated (d N r : ℕ) (w : ℕ → Bit) (s : Bit) :
    transformed d N (fun b => w b+s) r =
      transformed d N w r + transformed d N (fun _ => 1) r*s := by
  simp [transformed,mul_add,sum_add_distrib,Finset.sum_mul]

/-- The only ambiguity after the last Pascal row is removed is the constant vector. -/
theorem missing_row (d : ℕ) {N : ℕ} (one : N%8=1) (v w : ℕ → Bit) :
    (∀ r<2^d-1, transformed d N v r=transformed d N w r) ↔
      ∃ s : Bit, ∀ b∈sample d, v b=w b+s := by
  have pos : 0<2^d := by positivity
  constructor
  · intro eq
    let s:=transformed d N v (2^d-1)-transformed d N w (2^d-1)
    refine ⟨s,transformed_injective d one v (fun b => w b+s) ?_⟩
    intro r hr
    rw [translated,transformed_ones one hr]
    split_ifs with last
    · have e : r=2^d-1 := by omega
      subst r
      simp [s]
    · simpa using eq r (by omega)
  · rintro ⟨s,shift⟩ r hr
    calc
      _ = transformed d N (fun b => w b+s) r :=
        sum_congr rfl (fun b hb => congrArg _ (shift b hb))
      _ = _ := by rw [translated,transformed_ones one (by omega),if_neg (by omega),zero_mul,add_zero]

/-- Equal up to exchange, or both pairs have equal endings. -/
def SameOrDiagonal (p q c z : ℕ) : Prop :=
  (p=c ∧ q=z) ∨ (p=z ∧ q=c) ∨ (p=q ∧ c=z)

private theorem half_classify {d p q c z : ℕ} (hd : 0<d)
    (pl : p<H (d+1)) (ql : q<H (d+1)) (cl : c<H (d+1)) (zl : z<H (d+1))
    (p4 : p%4=1) (q4 : q%4=1) (c4 : c%4=1) (z4 : z%4=1)
    (one : (p*q)%8=1) (product : p*q ≡ c*z [MOD H (d+1)])
    (agree : ∀ b<H (d+1)/2, (b%8=1 ∨ b%8=7) →
      (half (H (d+1)) b p:Bit)+(half (H (d+1)) b q:Bit)=
      (half (H (d+1)) b c:Bit)+(half (H (d+1)) b z:Bit)) : SameOrDiagonal p q c z := by
  have odd (w : ℕ) (hw : w%4=1) : Odd w := Nat.odd_iff.mpr (by omega)
  have other : (c*z)%8=1 := Eq.trans (product.of_dvd (PrimeFactors.PlusGridParityKernel.eight_width d)).symm one
  obtain ⟨a,b,e,al,bl,el,ra,rb⟩:=PrimeFactors.PlusGridParityKernel.label_pair (d:=d) p4 q4 one
  obtain ⟨l,h,k,ll,hl,kl,rl,rh⟩:=PrimeFactors.PlusGridParityKernel.label_pair (d:=d) c4 z4 other
  obtain ⟨sa,fa⟩:=PrimeFactors.PlusGridParityKernel.rep_columns ra
  obtain ⟨sb,fb⟩:=PrimeFactors.PlusGridParityKernel.rep_columns rb
  obtain ⟨sl,fl⟩:=PrimeFactors.PlusGridParityKernel.rep_columns rl
  obtain ⟨sh,fh⟩:=PrimeFactors.PlusGridParityKernel.rep_columns rh
  have data (j : ℕ) : (sa+sb)+profile d e (j+a)+profile d e (j+b) =
      (sl+sh)+profile d k (j+l)+profile d k (j+h) := by
    have row:=extend_samples (by dsimp [H]; positivity) (PrimeFactors.PlusGridParityKernel.eight_width d)
      (odd p p4) (odd q q4) (odd c c4) (odd z z4) agree (PrimeFactors.PlusGridParityKernel.selected j)
    rw [fa,fb,fl,fh] at row
    linear_combination row
  obtain ⟨rfl,_,eq⟩:=(restricted_pairs hd el kl al bl ll hl
    (PrimeFactors.PlusGridParityKernel.product_parity hd ra rb rl rh product) (sa+sb) (sl+sh)).mp data
  rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inr (Or.inr ⟨(ra.trans rb.symm).eq_of_lt_of_lt pl ql,(rl.trans rh.symm).eq_of_lt_of_lt cl zl⟩)
  · exact Or.inl ⟨(ra.trans rl.symm).eq_of_lt_of_lt pl cl,(rb.trans rh.symm).eq_of_lt_of_lt ql zl⟩
  · exact Or.inr (Or.inl ⟨(ra.trans rh.symm).eq_of_lt_of_lt pl zl,(rb.trans rl.symm).eq_of_lt_of_lt ql cl⟩)

/-- A projected grid coordinate at the actual, unrestricted input residues. -/
noncomputable def moment (d p q r : ℕ) := transformed d (p*q) (fun b => (threeFloors (H (d+1)) p q b:Bit)) r

/-- Representative of the public simultaneous sign that is one modulo four. -/
def ending (d x : ℕ) := orient (H (d+1)) (x%(H (d+1)))

private theorem index_change (d : ℕ) {N M : ℕ} (one : N%8=1) (other : M%8=1)
    (pr : N≡M [MOD H (d+1)]) (w : ℕ → Bit) (r : ℕ) :
    transformed d N w r=transformed d M w r :=
  sum_congr rfl fun b hb => by rw [index_congr one other hb pr]

private theorem shifts {d p q c z : ℕ} (one : p*q%8=1) (pr : p*q≡c*z [MOD H (d+1)]) :
    (∀ r<2^d-1, moment d p q r=moment d c z r) ↔
    ∃ s : Bit, ∀ b∈sample d, (threeFloors (H (d+1)) p q b:Bit)=(threeFloors (H (d+1)) c z b:Bit)+s := by
  have other := Eq.trans (pr.of_dvd (PrimeFactors.PlusGridParityKernel.eight_width d)).symm one
  rw [←missing_row d one]
  exact forall₂_congr (fun r _ => by unfold moment; rw [index_change d one other pr (fun b => (threeFloors _ c z b:Bit)) r])

private theorem normalized {d p q : ℕ} (one : p*q%8=1) :
    let L:=H (d+1)
    ending d p<L ∧ ending d q<L ∧ ending d p%4=1 ∧ ending d q%4=1 ∧
      ending d p*ending d q ≡ p*q [MOD L] ∧
      ∀ r, moment d p q r=moment d (ending d p) (ending d q) r := by
  let L:=H (d+1)
  have lp : 0<L := by dsimp [L,H]; positivity
  have eight := PrimeFactors.PlusGridParityKernel.eight_width d
  have pq := (Nat.mod_modEq p L).mul (Nat.mod_modEq q L)
  have reduced : (p%L*(q%L))%8=1 := Eq.trans (pq.of_dvd eight) one
  obtain ⟨pl,ql,p4,q4,prod,bits⟩ := PrimeFactors.PlusGridParityKernel.orientation ((by decide : 4∣8).trans eight)
    (Nat.mod_lt p lp) (Nat.mod_lt q lp) reduced
  have pr := prod.of_dvd (dvd_mul_left L 2)
  refine ⟨pl,ql,p4,q4,pr.trans pq,?_⟩
  have oriented : (ending d p*ending d q)%8=1 := Eq.trans (pr.of_dvd eight) reduced
  intro r
  rw [moment,transformed_reduce d one,moment]
  apply sum_congr rfl
  intro b hb
  rw [index_congr reduced oriented hb pr.symm]
  have lane := (mem_filter.mp hb).2
  exact congrArg _ ((ZMod.natCast_eq_natCast_iff ..).mpr (bits b (Nat.odd_iff.mpr (by omega)))).symm

private theorem oriented_short {d p q c z : ℕ} (hd : 0<d)
    (pl : p<H (d+1)) (ql : q<H (d+1)) (cl : c<H (d+1)) (zl : z<H (d+1))
    (p4 : p%4=1) (q4 : q%4=1) (c4 : c%4=1) (z4 : z%4=1)
    (one : p*q%8=1) (pr : p*q≡c*z [MOD H (d+1)])
    (eq : ∀ r<2^d-1, moment d p q r=moment d c z r) : SameOrDiagonal p q c z := by
  let L:=H (d+1)
  have lp : 0<L := by dsimp [L,H]; positivity
  obtain ⟨s,shift⟩ := (shifts one pr).mp eq
  have first:=shift 1 (by
    have bound : 1<L/2 := by
      obtain ⟨k,hk⟩:=PrimeFactors.PlusGridParityKernel.eight_width d
      change H (d+1)=8*k at hk
      change 0<H (d+1) at lp
      change 1<H (d+1)/2
      omega
    exact mem_filter.mpr ⟨mem_range.mpr bound,by decide⟩)
  simp only [threeFloors,one_mul,Nat.div_eq_of_lt pl,Nat.div_eq_of_lt ql,Nat.div_eq_of_lt cl,
    Nat.div_eq_of_lt zl,add_zero] at first
  apply half_classify hd pl ql cl zl p4 q4 c4 z4 one pr
  intro b bl lane
  have row:=shift b (mem_filter.mpr ⟨mem_range.mpr bl,lane⟩)
  have bo:=Nat.odd_iff.mpr (show b%2=1 by omega)
  rw [split_raw lp p q b bo,split_raw lp c z b bo] at row
  change (p*q)%L=(c*z)%L at pr
  rw [pr] at row
  linear_combination row-first

private theorem diagonal_agree {d x y : ℕ} (one : x*x%8=1) (pr : x*x≡y*y [MOD H (d+1)]) :
    ∀ r<2^d-1, moment d x x r=moment d y y r := by
  let L:=H (d+1)
  have lp : 0<L := by dsimp [L,H]; positivity
  apply (shifts one pr).mpr
  refine ⟨((x*x/L:ℕ):Bit)-((y*y/L:ℕ):Bit),?_⟩
  intro b hb
  have lane:=(mem_filter.mp hb).2
  have bo:=Nat.odd_iff.mpr (show b%2=1 by omega)
  rw [split_raw lp x x b bo,split_raw lp y y b bo]
  change (x*x)%L=(y*y)%L at pr
  rw [pr]
  linear_combination CharTwo.add_self_eq_zero ((half L b x):Bit) - CharTwo.add_self_eq_zero ((half L b y):Bit)

/-- At fixed product, the shortened leading-bit transcript classifies the two
oriented endings up to exchange, with every common-ending state in a single class. -/
private theorem short_positive {d p q c z : ℕ} (hd : 0<d) (one : p*q%8=1)
    (pr : p*q≡c*z [MOD H (d+1)]) :
    (∀ r<2^d-1, moment d p q r=moment d c z r) ↔
      SameOrDiagonal (ending d p) (ending d q) (ending d c) (ending d z) := by
  have eight := PrimeFactors.PlusGridParityKernel.eight_width d
  have other : c*z%8=1 := Eq.trans (pr.of_dvd eight).symm one
  obtain ⟨pl,ql,p4,q4,prod,pa⟩:=normalized (d:=d) one
  obtain ⟨cl,zl,c4,z4,prod',ca⟩:=normalized (d:=d) other
  have normprod:= (prod.trans pr).trans prod'.symm
  have normone:= Eq.trans (prod.of_dvd eight) one
  have norm : (∀ r<2^d-1, moment d p q r=moment d c z r) ↔
      ∀ r<2^d-1, moment d (ending d p) (ending d q) r=moment d (ending d c) (ending d z) r :=
    forall₂_congr fun r _ => by rw [pa r,ca r]
  rw [norm]
  refine ⟨oriented_short hd pl ql cl zl p4 q4 c4 z4 normone normprod,?_⟩
  rintro (⟨a,b⟩|⟨a,b⟩|⟨a,b⟩)
  · intro r _
    rw [a,b]
  · intro r _
    rw [a,b,moment,moment,Nat.mul_comm (ending d z) (ending d c)]
    apply sum_congr rfl
    intro j _
    simp only [threeFloors,Nat.mul_comm (ending d z) (ending d c),add_right_comm]
  · rw [a] at normone
    rw [a,b] at normprod ⊢
    exact diagonal_agree normone normprod

/-- The exact shortened equivalence also holds at width eight, where the
empty list puts the two possible common endings together. -/
theorem short_iff {d p q c z : ℕ} (one : p*q%8=1) (pr : p*q≡c*z [MOD H (d+1)]) :
    (∀ r<2^d-1, moment d p q r=moment d c z r) ↔
      SameOrDiagonal (ending d p) (ending d q) (ending d c) (ending d z) := by
  by_cases hd : 0<d
  · exact short_positive hd one pr
  obtain rfl : d=0 := by omega
  have other : c*z%8=1 := Eq.trans (pr.of_dvd (by decide : 8∣H (0+1))).symm one
  have diag {a b : ℕ} (ab : a*b%8=1) : ending 0 a=ending 0 b := by
    have t : ∀ x y : Fin 8, x.val*y.val%8=1 → x.val=y.val := by decide
    rw [Nat.mul_mod] at ab
    have eq:=t ⟨a%8,Nat.mod_lt _ (by decide)⟩ ⟨b%8,Nat.mod_lt _ (by decide)⟩ ab
    change orient 8 (a%8)=orient 8 (b%8)
    exact congrArg _ eq
  exact ⟨fun _ => Or.inr (Or.inr ⟨diag one,diag other⟩),fun _ r hr => by omega⟩

/-- At fixed product any two oriented square roots are congruent modulo half the width. -/
theorem diagonal_half {d x y : ℕ} (xone : x%4=1) (yone : y%4=1)
    (prod : x*x≡y*y [MOD H (d+1)]) : x≡y [MOD 2^(d+2)] := by
  apply diagonal xone yone
  rw [show 2*2^(d+2)=H (d+1) by dsimp [H]; simp only [pow_succ]; ring]
  exact prod

/-- Every oriented diagonal in the lower half has a different partner in the
upper half with the same product residue and shortened transcript. -/
theorem diagonal_twins {d x : ℕ} (one : x%4=1) (low : x<4*2^d) :
    let t:=4*2^d
    let L:=H (d+1)
    x+t<L ∧ x≠x+t ∧ x*x≡(x+t)*(x+t) [MOD L] ∧
      (∀ r<2^d-1,moment d x x r=moment d (x+t) (x+t) r) ∧
      moment d x x (2^d-1)≠moment d (x+t) (x+t) (2^d-1) := by
  let t:=4*2^d
  let L:=H (d+1)
  have base : 0<2^d := by positivity
  have form : L=2*t := by dsimp [L,t,H]; rw [pow_succ]; ring
  have tp : 0<t := by dsimp [t]; positivity
  have xl : x<L := by change x<t at low; omega
  have xh : x+t<L := by change x<t at low; omega
  have xo : (x+t)%4=1 := by dsimp [t]; omega
  have x8 : x*x%8=1 := by
    have hx:=Nat.mod_lt x (by decide : 0<8)
    rw [Nat.mul_mod]
    rcases (show x%8=1 ∨ x%8=5 by omega) with h|h <;> rw [h]
  have eq : x*x≡(x+t)*(x+t) [MOD L] := by
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨x+2*(2^d:ℤ),?_⟩
    rw [form]
    dsimp [t]
    push_cast
    ring
  have lower:=diagonal_agree (d:=d) x8 eq
  refine ⟨xh,by omega,eq,lower,?_⟩
  intro top
  have full := classify (d:=d) xl xl xh xh x8 eq (fun r hr => by
    by_cases low : r<2^d-1
    · exact lower _ low
    · have e : r=2^d-1 := by omega
      exact e ▸ top)
  change (orient L x=orient L (x+t) ∧ _) ∨ (orient L x=orient L (x+t) ∧ _) at full
  simp only [orient,one,xo,if_true] at full
  rcases full with h|h <;> have := h.1 <;> omega

/-- One fewer reading saves exactly four bits of sufficient uniform precision. -/
theorem precision_saving {d : ℕ} (hd : 0<d) :
    bits 4 (2^d-2)+3+4=bits 4 (2^d-1)+3 := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  let m:=2^k-1
  have pos : 0<2^k := by positivity
  have first : 2^(k+1)-2=2*m := by dsimp [m]; rw [pow_succ]; omega
  have last : 2^(k+1)-1=2*m+1 := by dsimp [m]; rw [pow_succ]; omega
  simp only [first,last,bits,padicValNat_factorial_mul_add (p:=2) m (by decide : 1<2)]
  omega

open private PrimeFactors.AllWidthNativeClassification.order_le PrimeFactors.AllWidthNativeClassification.ns
  PrimeFactors.AllWidthNativeClassification.leading_eq from PrimeFactors.AllWidthNativeClassification
open private PrimeFactors.PairedGridEncoding.row_near from PrimeFactors.PairedGridEncoding

/-- Equality of the first D−1 raw native measurements at sufficient common precision. -/
noncomputable def ReadingAgreement (d p q c z : ℕ) : Prop :=
  ∀ t<2^d-1, (values 4 (p*q) c4 t+values 8 (p*q) c8 t) -
    (values 4 (c*z) c4 t+values 8 (c*z) c8 t) ∈ multiples (bits 4 (2^d-2)+3)

private theorem native_coordinates {d p q c z : ℕ} (pp : p.Prime) (qp : q.Prime)
    (cp : c.Prime) (zp : z.Prime) (pq : p≠q) (cz : c≠z) (op : Odd p) (oq : Odd q)
    (oc : Odd c) (oz : Odd z) (one : p*q%8=1) (pr : p*q≡c*z [MOD H (d+1)])
    (samples : ReadingAgreement d p q c z) :
    ∀ r<2^d-1, moment d p q r=moment d c z r := by
  intro r hr
  have cap : r<2^d := by omega
  have other := Eq.trans (pr.of_dvd (PrimeFactors.PlusGridParityKernel.eight_width d)).symm one
  let X:=values 4 (p*q) c4+values 8 (p*q) c8
  let Y:=values 4 (c*z) c4+values 8 (c*z) c8
  have hL : H (d+1)=8*2^d := by dsimp [H]; rw [pow_succ]; ring
  have Xc:=AllWidthGridScale.native pp qp pq op oq one (PrimeFactors.AllWidthNativeClassification.ns pp qp pq) d r cap
  have Yc:=AllWidthGridScale.native cp zp cz oc oz other (PrimeFactors.AllWidthNativeClassification.ns cp zp cz) d r cap
  have XY:=PrimeFactors.PairedGridEncoding.row_near (X:=X) (Y:=Y) 1 (fun t (ht:t≤r) =>
    lower (Nat.add_le_add_right (PrimeFactors.AllWidthNativeClassification.order_le (show r≤2^d-2 by omega)) 3)
      (samples t (ht.trans_lt hr)))
  have same:=PrimeFactors.AllWidthNativeClassification.leading_eq Xc Yc XY
  rw [moment,moment,transformed_eq_gate_sum d one cap,transformed_eq_gate_sum d other cap,hL]
  push_cast at same
  exact same

/-- The shorter native input suffices for every unequal-ending state and
recognizes the remaining class of common-ending states. -/
theorem native_short {d p q c z : ℕ} (pp : p.Prime) (qp : q.Prime)
    (cp : c.Prime) (zp : z.Prime) (pq : p≠q) (cz : c≠z) (op : Odd p) (oq : Odd q)
    (oc : Odd c) (oz : Odd z) (one : p*q%8=1) (pr : p*q≡c*z [MOD H (d+1)])
    (samples : ReadingAgreement d p q c z) :
    SameOrDiagonal (ending d p) (ending d q) (ending d c) (ending d z) :=
  (short_iff one pr).mp (native_coordinates pp qp cp zp pq cz op oq oc oz one pr samples)

/-- Any single raw position fixes the additive constant lost at the last Pascal row. -/
theorem one_anchor {d p q c z b : ℕ} (one : p*q%8=1) (pr : p*q≡c*z [MOD H (d+1)])
    (samples : ∀ r<2^d-1,moment d p q r=moment d c z r) (hb : b∈sample d)
    (anchor : (threeFloors (H (d+1)) p q b:Bit)=(threeFloors (H (d+1)) c z b:Bit)) :
    (ending d p=ending d c ∧ ending d q=ending d z) ∨
    (ending d p=ending d z ∧ ending d q=ending d c) := by
  obtain ⟨s,shift⟩:=(shifts one pr).mp samples
  have first:=shift b hb
  rw [anchor] at first
  have zero : s=0 := by linear_combination -first
  have other:=Eq.trans (pr.of_dvd (PrimeFactors.PlusGridParityKernel.eight_width d)).symm one
  apply classify_residues one pr
  intro r _
  calc
    _ = transformed d (p*q) (fun i => (threeFloors (H (d+1)) c z i:Bit)) r := sum_congr rfl
      (fun i hi => congrArg _ (by simpa only [zero,add_zero] using shift i hi))
    _ = _ := index_change d one other pr _ r

private theorem first_prefix {L p q : ℕ} (wide : 1<L) (pp : p.Prime) (qp : q.Prime) (ne : p≠q) :
    (JacobiEighthParity.characterSum (p*q) (p*q/L):Bit)=(threeFloors L p q 1:Bit) := by
  have raw:=JacobiEighthParity.quotients pp qp ne wide
  simp only [threeFloors,one_mul,Nat.cast_add] at raw ⊢
  linear_combination raw-CharTwo.add_self_eq_zero ((p/L:ℕ):Bit)-CharTwo.add_self_eq_zero ((q/L:ℕ):Bit)

/-- The first D−1 signed native readings plus the actual Jacobi-prefix parity
through floor(N/L) distinguish the full oriented unordered pair at all widths. -/
theorem native_with_first_prefix {d p q c z : ℕ} (pp : p.Prime) (qp : q.Prime)
    (cp : c.Prime) (zp : z.Prime) (pq : p≠q) (cz : c≠z) (op : Odd p) (oq : Odd q)
    (oc : Odd c) (oz : Odd z) (one : p*q%8=1) (pr : p*q≡c*z [MOD H (d+1)])
    (samples : ReadingAgreement d p q c z)
    (readAtOne : (JacobiEighthParity.characterSum (p*q) (p*q/H (d+1)):Bit)=
      (JacobiEighthParity.characterSum (c*z) (c*z/H (d+1)):Bit)) :
    (ending d p=ending d c ∧ ending d q=ending d z) ∨
    (ending d p=ending d z ∧ ending d q=ending d c) := by
  have pos : 0<H (d+1) := by dsimp [H]; positivity
  obtain ⟨k,hk⟩:=PrimeFactors.PlusGridParityKernel.eight_width d
  have wide : 1<H (d+1)/2 := by omega
  have low : 1<H (d+1) := by omega
  rw [first_prefix low pp qp pq,first_prefix low cp zp cz] at readAtOne
  exact one_anchor one pr (native_coordinates pp qp cp zp pq cz op oq oc oz one pr samples)
    (mem_filter.mpr ⟨mem_range.mpr wide,by decide⟩) readAtOne

end PrimeFactors.ShortPositiveGrid
