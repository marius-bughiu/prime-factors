import PrimeFactors.PlusGridParityKernel
import PrimeFactors.HigherGridParityResidues

/-! # The square index and binomial transform on the positive dyadic grid

For an odd product ending in 1 modulo 8, the divided square permutes the
positive-square samples onto the column indices of a unit triangular Pascal
matrix. Its binary readings classify any supplied binary sample vector. -/

namespace PrimeFactors.PlusGridNewtonInversion

open Finset HalfIndicatorKernel PlusGridParityKernel HigherGridParityResidues
open private PrimeFactors.HigherGridParityResidues.choose_period from PrimeFactors.HigherGridParityResidues
open private PrimeFactors.PlusGridParityKernel.orientation PrimeFactors.PlusGridParityKernel.width_form
  PrimeFactors.PlusGridParityKernel.eight_width from PrimeFactors.PlusGridParityKernel

noncomputable def sample (d : ℕ) := (range (H (d+1)/2)).filter (fun b => b%8=1 ∨ b%8=7)

def index (d N b : ℕ) := (((N*b)^2-1)/16) % 2^d

noncomputable def transformed (d N : ℕ) (v : ℕ → Bit) (r : ℕ) : Bit :=
  ∑ b∈sample d, ((index d N b).choose r : Bit)*v b

theorem choose_reduced {d n r : ℕ} (hr : r<2^d) :
    n.choose r ≡ (n%2^d).choose r [MOD 2] := PrimeFactors.HigherGridParityResidues.choose_period d n r hr

private theorem square_lane (x : ℕ) : x^2%16=1 ↔ x%8=1 ∨ x%8=7 := by
  have sm:=Nat.mod_lt x (by decide : 0<16)
  have hm:=Nat.mod_mod_of_dvd x (by decide : 8∣16)
  rw [Nat.pow_mod]
  interval_cases h : x%16 <;> norm_num at * <;> omega

private theorem selected_square {N : ℕ} (one : N%8=1) (b : ℕ) :
    (N*b)^2%16=1 ↔ b%8=1 ∨ b%8=7 := by
  rw [square_lane,Nat.mul_mod,one,one_mul,Nat.mod_mod]

theorem gate_on_sample {d N b r : ℕ} (one : N%8=1) (hb : b∈sample d) (hr : r<2^d) :
    (gate 1 r N b:Bit)=((index d N b).choose r:Bit) := by
  have square := (selected_square one b).mpr (mem_filter.mp hb).2
  let m:=((N*b)^2-1)/16
  have h := choose_reduced (d:=d) (n:=m) hr
  have cast := (ZMod.natCast_eq_natCast_iff ..).mpr h
  change ((if (N*b)^2%16=1 ∧ Odd (m.choose r) then 1 else 0 : ℕ):Bit)=_
  simp only [square,true_and]
  change _=((m%2^d).choose r : Bit)
  rw [←cast]
  split_ifs with odd
  · apply (ZMod.natCast_eq_natCast_iff ..).mpr
    change 1%2=_%2
    exact (Nat.odd_iff.mp odd).symm
  · apply (ZMod.natCast_eq_natCast_iff ..).mpr
    change 0%2=_%2
    have h:=Nat.not_odd_iff_even.mp odd
    exact (Nat.even_iff.mp h).symm

theorem gate_off_sample {d N b : ℕ} (one : N%8=1) (bl : b<H (d+1)/2)
    (outside : b∉sample d) (r : ℕ) : gate 1 r N b=0 := by
  have miss : ¬ (N*b)^2%16=1 := fun h => outside (mem_filter.mpr ⟨mem_range.mpr bl,(selected_square one b).mp h⟩)
  simp [gate,miss]

private theorem square_bits {d x y : ℕ} (xs : x^2%16=1) (ys : y^2%16=1)
    (eq : ((x^2-1)/16)%2^d=((y^2-1)/16)%2^d) :
    x^2 ≡ y^2 [MOD 16*2^d] := by
  have xq : (x^2-1)/16=x^2/16 := by omega
  have yq : (y^2-1)/16=y^2/16 := by omega
  rw [xq,yq,←Nat.mod_mul_left_div_self,←Nat.mod_mul_left_div_self] at eq
  change x^2%(16*2^d)=y^2%(16*2^d)
  have e : 16*2^d=2^d*16 := Nat.mul_comm ..
  rw [e]
  have xd:=Nat.mod_add_div (x^2%(2^d*16)) 16
  have yd:=Nat.mod_add_div (y^2%(2^d*16)) 16
  have sixteen : 16∣2^d*16 := dvd_mul_left ..
  rw [Nat.mod_mod_of_dvd _ sixteen,xs] at xd
  rw [Nat.mod_mod_of_dvd _ sixteen,ys] at yd
  omega

/-- Equal divided-square indices force equality of the lower-window samples. -/
theorem index_injective (d : ℕ) {N : ℕ} (one : N%8=1) :
    Set.InjOn (index d N) (sample d) := by
  intro b hb c hc eq
  obtain ⟨bl,blane⟩:=mem_filter.mp hb
  obtain ⟨cl,clane⟩:=mem_filter.mp hc
  replace bl := mem_range.mp bl
  replace cl := mem_range.mp cl
  have bs := (selected_square one b).mpr blane
  have cs := (selected_square one c).mpr clane
  have h:=square_bits bs cs eq
  rw [mul_pow,mul_pow] at h
  have den : 16*2^d=2^(d+4) := by rw [pow_add]; ring
  rw [den] at h
  have no := Nat.odd_iff.mpr (show N%2=1 by omega)
  have sq := Nat.ModEq.cancel_left_of_coprime ((no.pow (n:=2)).coprime_two_left.pow_left (d+4)) h
  let L:=H (d+1)
  have form : 2*L=2^(d+4) := by dsimp [L]; rw [PrimeFactors.PlusGridParityKernel.width_form,pow_succ' 2 (d+3)]
  rw [←form] at sq
  have four : 4∣L := (by decide : 4∣8).trans (PrimeFactors.PlusGridParityKernel.eight_width d)
  have form4:=four
  obtain ⟨w,hw⟩:=form4
  have bp : (b*b)%8=1 := by rw [Nat.mul_mod]; rcases blane with h|h <;> rw [h]
  have cp : (c*c)%8=1 := by rw [Nat.mul_mod]; rcases clane with h|h <;> rw [h]
  have bcap : b<L := by change b<L/2 at bl; omega
  have ccap : c<L := by change c<L/2 at cl; omega
  obtain ⟨bol,_,bo,_,bprod,_⟩ := PrimeFactors.PlusGridParityKernel.orientation four bcap bcap bp
  obtain ⟨col,_,co,_,cprod,_⟩ := PrimeFactors.PlusGridParityKernel.orientation four ccap ccap cp
  rw [pow_two,pow_two] at sq
  have equal := (bprod.trans sq).trans cprod.symm
  have lf : L=2^(d+3) := PrimeFactors.PlusGridParityKernel.width_form d
  have fixed := diagonal (k:=d+3) bo co (show _ ≡ _ [MOD 2*2^(d+3)] by simpa only [←lf] using equal)
  rw [←lf] at fixed
  have same := fixed.eq_of_lt_of_lt bol col
  change b<L/2 at bl
  change c<L/2 at cl
  simp only [orient] at same
  split_ifs at same <;> omega

/-- For a binary vector on any distinct subset of Pascal rows, the binomial
moments recover all coordinates. Descend from the largest differing index. -/
theorem binomial_separates {ι : Type*} (S : Finset ι) (k : ι → ℕ) (m : ℕ)
    (inj : Set.InjOn k S) (bound : ∀ a∈S, k a<m)
    (f g : ι → Bit) (data : ∀ r<m,
      (∑ a∈S, ((k a).choose r : Bit)*f a) = ∑ a∈S, ((k a).choose r : Bit)*g a) :
    ∀ a∈S, f a=g a := by
  classical
  intro a ha
  by_contra ne
  let T:=S.filter (fun j => f j≠g j)
  obtain ⟨b,hb,largest⟩:=exists_max_image T k (show T.Nonempty from ⟨a,mem_filter.mpr ⟨ha,ne⟩⟩)
  have bmem:= (mem_filter.mp hb).1
  have diff:= (mem_filter.mp hb).2
  have row := data (k b) (bound b bmem)
  let v (a : ι) : Bit := ((k a).choose (k b) : Bit)*(f a-g a)
  have zero : (∑ a∈S, v a)=0 := by
    simp only [v,mul_sub,sum_sub_distrib,row,sub_self]
  have vanish (j : ι) (js : j∈S) (ne : j≠b) : v j=0 := by
    by_cases agree : f j=g j
    · simp [v,agree]
    · have jl:=largest j (mem_filter.mpr ⟨js,agree⟩)
      have jl' : k j<k b := lt_of_le_of_ne jl (fun h => ne (inj js bmem h))
      simp [v,Nat.choose_eq_zero_of_lt jl']
  rw [sum_eq_single_of_mem b bmem vanish] at zero
  simp only [v,Nat.choose_self,Nat.cast_one,one_mul,sub_eq_zero] at zero
  exact diff zero

theorem transformed_injective (d : ℕ) {N : ℕ} (one : N%8=1) (v w : ℕ → Bit)
    (moments : ∀ r<2^d, transformed d N v r=transformed d N w r) :
    ∀ b∈sample d, v b=w b :=
  binomial_separates _ _ _ (index_injective d one) (fun _ _ => Nat.mod_lt _ (by positivity))
    v w moments

theorem transformed_eq_gate_sum (d : ℕ) {N r : ℕ} (one : N%8=1) (hr : r<2^d) (v : ℕ → Bit) :
    transformed d N v r=∑ b∈range (H (d+1)/2), (gate 1 r N b:Bit)*v b := by
  calc
    _ = ∑ b∈sample d, (gate 1 r N b:Bit)*v b := sum_congr rfl (fun b hb => by rw [gate_on_sample one hb hr])
    _ = _ := sum_subset (filter_subset ..) (fun b bl outside => by rw [gate_off_sample one (mem_range.mp bl) outside]; simp)

/-- The lower window contains exactly one selected odd integer per group of
four. Their quotients by four index the window in increasing order. -/
theorem card_sample (d : ℕ) : (sample d).card=2^d := by
  have width : H (d+1)/2=4*2^d := by simp [H,pow_succ]; omega
  let pick (i : ℕ) := 4*i + (if i%2=0 then 1 else 3)
  calc
    _ = (range (2^d)).card := by
      refine card_bij' (s:=sample d) (t:=range (2^d)) (fun b _ => b/4) (fun i _ => pick i) ?_ ?_ ?_ ?_
      · intro b hb
        have cap:=mem_range.mp (mem_filter.mp hb).1
        rw [width] at cap
        exact mem_range.mpr (show b/4 < 2^d by omega)
      · intro i hi
        have cap:=mem_range.mp hi
        apply mem_filter.mpr
        dsimp [pick]
        rw [mem_range,width]
        split_ifs <;> omega
      · intro b hb
        have lane:= (mem_filter.mp hb).2
        dsimp [pick]
        split_ifs <;> omega
      · intro i _
        dsimp [pick]
        split_ifs <;> omega
    _ = _ := card_range _

theorem index_image (d : ℕ) {N : ℕ} (one : N%8=1) :
    (sample d).image (index d N)=range (2^d) := by
  apply eq_of_subset_of_card_le _ (by rw [card_range,card_image_of_injOn (index_injective d one),card_sample])
  intro x hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (Nat.mod_lt _ (by positivity))

/-- Squaring odd representatives lifts equality modulo L to equality modulo
2L, because their sum is even. -/
private theorem lift_square {L x y : ℕ} (xo : Odd x) (yo : Odd y) (eq : x ≡ y [MOD L]) :
    x^2 ≡ y^2 [MOD 2*L] := by
  obtain ⟨t,ht⟩ := Nat.modEq_iff_dvd.mp eq
  have even : 2*((x:ℤ)/2+(y:ℤ)/2+1)=(x:ℤ)+y := by
    have hx:=Nat.odd_iff.mp xo
    have hy:=Nat.odd_iff.mp yo
    omega
  apply Nat.modEq_iff_dvd.mpr
  refine ⟨t*((x:ℤ)/2+(y:ℤ)/2+1),?_⟩
  push_cast
  linear_combination ((y:ℤ)+x)*ht - ((L:ℤ)*t)*even

theorem index_congr {d N M b : ℕ} (one : N%8=1) (other : M%8=1) (hb : b∈sample d)
    (eq : N ≡ M [MOD H (d+1)]) : index d N b=index d M b := by
  have blane:=(mem_filter.mp hb).2
  have bs:=(selected_square one b).mpr blane
  have cs:=(selected_square other b).mpr blane
  have no:=Nat.odd_iff.mpr (show N%2=1 by omega)
  have mo:=Nat.odd_iff.mpr (show M%2=1 by omega)
  have bo:=Nat.odd_iff.mpr (show b%2=1 by omega)
  have sq:=lift_square (no.mul bo) (mo.mul bo) (eq.mul_right b)
  have den : 2*H (d+1)=2^d*16 := by simp [H,pow_succ]; ring
  rw [den] at sq
  change _%(2^d*16)=_%(2^d*16) at sq
  dsimp only [index]
  rw [show ((N*b)^2-1)/16=(N*b)^2/16 by omega,show ((M*b)^2-1)/16=(M*b)^2/16 by omega,
    ←Nat.mod_mul_left_div_self,←Nat.mod_mul_left_div_self,sq]

/-- All the plus-grid binomial moments classify the unordered pair of residue
classes up to simultaneous sign, even when each set of columns uses its own
integer product in the square index. -/
theorem classify {d p q c z : ℕ} (pl : p<H (d+1)) (ql : q<H (d+1)) (cl : c<H (d+1)) (zl : z<H (d+1))
    (one : (p*q)%8=1) (product : p*q ≡ c*z [MOD H (d+1)])
    (moments : ∀ r<2^d,
      transformed d (p*q) (fun b => (DyadicParityLaneCollapse.threeFloors (H (d+1)) p q b:Bit)) r =
      transformed d (c*z) (fun b => (DyadicParityLaneCollapse.threeFloors (H (d+1)) c z b:Bit)) r) :
    let L := H (d+1)
    (orient L p=orient L c ∧ orient L q=orient L z) ∨
    (orient L p=orient L z ∧ orient L q=orient L c) := by
  let w (b : ℕ) : Bit:=DyadicParityLaneCollapse.threeFloors (H (d+1)) c z b
  have other : (c*z)%8=1 := Eq.trans (product.of_dvd (PrimeFactors.PlusGridParityKernel.eight_width d)).symm one
  have same (r : ℕ) : transformed d (c*z) w r=transformed d (p*q) w r := by
    exact sum_congr rfl (fun b hb => by rw [index_congr one other hb product])
  have equal := transformed_injective d one _ w (fun r hr => (moments r hr).trans (same r))
  apply raw pl ql cl zl one product
  intro b bl lane
  exact (ZMod.natCast_eq_natCast_iff ..).mp (equal b (mem_filter.mpr ⟨mem_range.mpr bl,lane⟩))

private theorem hockey (n r : ℕ) : (∑ j∈range n, j.choose r)=n.choose (r+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.choose_succ_succ,add_comm]

/-- The constant-one vector has a single nonzero Pascal moment on the initial
degree window. Hence the maximal degree is needed to distinguish constants. -/
theorem transformed_ones {d N r : ℕ} (one : N%8=1) (hr : r<2^d) :
    transformed d N (fun _ => 1) r = if r+1=2^d then 1 else 0 := by
  have raw : transformed d N (fun _ => 1) r = ((2^d).choose (r+1):Bit) := by
    calc
      _ = ∑ b∈sample d, ((index d N b).choose r:Bit) := by simp [transformed]
      _ = ∑ t∈range (2^d), (t.choose r:Bit) := by
        rw [←index_image d one]
        exact (sum_image (f:=fun t : ℕ => (t.choose r:Bit)) (index_injective d one)).symm
      _ = _ := by rw [←Nat.cast_sum,hockey]
  rw [raw]
  split_ifs with top
  · rw [top,Nat.choose_self,Nat.cast_one]
  · have eq := choose_reduced (n:=2^d) (show r+1<2^d by omega)
    simp only [Nat.mod_self,Nat.choose_zero_succ] at eq
    exact (ZMod.natCast_eq_natCast_iff ..).mpr eq

/-- Two distinct diagonal residue pairs, with the same public product 1,
give zero versus one at every raw sample. Their first D−1 binomial parities
agree, and degree D−1 distinguishes them. The statement concerns the binary
projections of the readings. -/
theorem diagonal_witness (d : ℕ) :
    let D:=2^d
    let L:=H (d+1)
    let x:=1+4*D
    x<L ∧ x*x%L=1 ∧ orient L x≠orient L 1 ∧
      ∀ r<D, transformed d 1 (fun b => (DyadicParityLaneCollapse.threeFloors L 1 1 b:Bit)) r=0 ∧
        transformed d (x*x) (fun b => (DyadicParityLaneCollapse.threeFloors L x x b:Bit)) r =
          if r+1=D then 1 else 0 := by
  let D:=2^d
  let L:=H (d+1)
  let x:=1+4*D
  have dp : 0<D := by dsimp [D]; positivity
  have form : L=8*D := by dsimp [L,H,D]; rw [pow_succ]; ring
  have width : 1<L := by omega
  have xp : x=1+4*D := rfl
  have square : x*x=1+L*(1+2*D) := by rw [xp,form]; ring
  have prod : (x*x)%L=1 := by rw [square,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt width]
  have carry : (x*x)/L=1+2*D := by rw [square,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt width,zero_add]
  have one : (x*x)%8=1 := ((Nat.mod_mod_of_dvd (x*x) (PrimeFactors.PlusGridParityKernel.eight_width d)).symm.trans
    (congrArg (·%8) prod))
  have pos : 0<L := by omega
  refine ⟨show x<L by omega,prod,?_,?_⟩
  · dsimp only [orient]
    rw [if_pos (show x%4=1 by omega),if_pos (by decide)]
    omega
  intro r hr
  have base (b : ℕ) (hb : b∈sample d) : (DyadicParityLaneCollapse.threeFloors L 1 1 b:Bit)=0 := by
    have lo : b<L/2 := mem_range.mp (mem_filter.mp hb).1
    simp [DyadicParityLaneCollapse.threeFloors,Nat.div_eq_of_lt (show b<L by omega)]
  have alt (b : ℕ) (hb : b∈sample d) : (DyadicParityLaneCollapse.threeFloors L x x b:Bit)=1 := by
    have lo : b<L/2 := mem_range.mp (mem_filter.mp hb).1
    have lane := (mem_filter.mp hb).2
    have bo:=Nat.odd_iff.mpr (show b%2=1 by omega)
    rw [split_raw pos _ _ _ bo,prod,carry]
    have h : JacobiResidueLift.half L b 1=0 := by simp [JacobiResidueLift.half,Nat.div_eq_of_lt (show b<L by omega)]
    rw [h]
    push_cast
    simp [CharTwo.two_eq_zero,add_assoc,CharTwo.add_self_eq_zero]
  constructor
  · apply sum_eq_zero
    intro b hb
    change _*(DyadicParityLaneCollapse.threeFloors L 1 1 b:Bit)=0
    rw [base b hb,mul_zero]
  · calc
      _ = transformed d (x*x) (fun _ => 1) r := sum_congr rfl (fun b hb =>
        congrArg (fun v : Bit => ((index d (x*x) b).choose r:Bit)*v) (alt b hb))
      _ = _ := transformed_ones one hr

/-- Evaluate the transformed row using the original inputs. Both its index
and its three-floor parity depend only on their residues modulo L. -/
theorem transformed_reduce (d : ℕ) {p q : ℕ} (one : p*q%8=1) (r : ℕ) :
    let L:=H (d+1)
    transformed d (p*q) (fun b => (DyadicParityLaneCollapse.threeFloors L p q b:Bit)) r =
      transformed d ((p%L)*(q%L)) (fun b =>
        (DyadicParityLaneCollapse.threeFloors L (p%L) (q%L) b:Bit)) r := by
  let L:=H (d+1)
  have lp : 0<L := by dsimp [L,H]; positivity
  have eight:=PrimeFactors.PlusGridParityKernel.eight_width d
  have product := (Nat.mod_modEq p L).mul (Nat.mod_modEq q L)
  have other : ((p%L)*(q%L))%8=1 := Eq.trans (product.of_dvd eight) one
  have po := Nat.odd_iff.mpr (show p*q%2=1 by omega)
  obtain ⟨op,oq⟩:=Nat.odd_mul.mp po
  apply sum_congr rfl
  intro b hb
  change ((index d (p*q) b).choose r:Bit)*(DyadicParityLaneCollapse.threeFloors L p q b:Bit)=_
  rw [index_congr one other hb product.symm]
  exact congrArg (((index d ((p%L)*(q%L)) b).choose r:Bit)*·)
    ((ZMod.natCast_eq_natCast_iff ..).mpr (DyadicParityLaneCollapse.reduce_factors lp
      ((by decide : 2∣8).trans eight) op oq b))

/-- Classification from the binary transforms of unrestricted input numbers. -/
theorem classify_residues {d p q c z : ℕ}
    (one : (p*q)%8=1) (product : p*q ≡ c*z [MOD H (d+1)])
    (moments : ∀ r<2^d,
      transformed d (p*q) (fun b => (DyadicParityLaneCollapse.threeFloors (H (d+1)) p q b:Bit)) r =
      transformed d (c*z) (fun b => (DyadicParityLaneCollapse.threeFloors (H (d+1)) c z b:Bit)) r) :
    let L := H (d+1)
    (orient L (p%L)=orient L (c%L) ∧ orient L (q%L)=orient L (z%L)) ∨
    (orient L (p%L)=orient L (z%L) ∧ orient L (q%L)=orient L (c%L)) := by
  let L:=H (d+1)
  have lp : 0<L := by dsimp [L,H]; positivity
  have eight:=PrimeFactors.PlusGridParityKernel.eight_width d
  have other : (c*z)%8=1 := Eq.trans (product.of_dvd eight).symm one
  have pairP := (Nat.mod_modEq p L).mul (Nat.mod_modEq q L)
  have pairC := (Nat.mod_modEq c L).mul (Nat.mod_modEq z L)
  exact classify (Nat.mod_lt _ lp) (Nat.mod_lt _ lp) (Nat.mod_lt _ lp) (Nat.mod_lt _ lp)
    (Eq.trans (pairP.of_dvd eight) one) ((pairP.trans product).trans pairC.symm)
    (fun r hr => ((transformed_reduce d one r).symm.trans (moments r hr)).trans (transformed_reduce d other r))

/-- The exact native precision exponent at the last distinguishing degree.
The additive form avoids truncated subtraction, including at D=1. -/
theorem last_precision (d : ℕ) :
    EvenMomentFactorialBounds.bits 4 (2^d-1)+3+d+2=5*2^d := by
  have fact (j : ℕ) : padicValNat 2 (2^j-1).factorial + j + 1 = 2^j := by
    induction j with
    | zero => simp [padicValNat.one]
    | succ j ih =>
      have pos : 0<2^j := by positivity
      rw [pow_succ',show 2*2^j-1=2*(2^j-1)+1 by omega]
      rw [padicValNat_factorial_mul_add (p:=2) (2^j-1) (by decide : 1<2),
        padicValNat_factorial_mul]
      omega
  have h:=fact d
  dsimp [EvenMomentFactorialBounds.bits]
  omega

end PrimeFactors.PlusGridNewtonInversion
