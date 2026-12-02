import PrimeFactors.OddPrefixLehmerPopulation
import Mathlib.Data.Nat.Bitwise

/-! # Joint population of the readings at powers of two -/

namespace PrimeFactors.OddPrefixBinaryBoxPopulation

open Finset OddPrefixShiftKernel OddPrefixLehmerPopulation

/-- Cell of x/d in the ordinary dyadic partition of [0,1). -/
def cell (d k x : ℕ) := 2^k*x/d

/-- Binary word from k normalized power-of-two sites, most significant
digit first. The proof below identifies each bit with its measured row. -/
def word {d : ℕ} (k : ℕ) (r x : U d) :=
  cell d k x.val.val ^^^ cell d k (r/x).val.val

theorem cell_lt {d x : ℕ} (xd : x<d) (k : ℕ) : cell d k x < 2^k := by
  apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
  exact Nat.mul_lt_mul_of_pos_left xd (by positivity)

theorem word_lt {d : ℕ} [NeZero d] (k : ℕ) (r x : U d) : word k r x < 2^k :=
  Nat.xor_lt_two_pow (cell_lt x.val.val_lt _) (cell_lt (r/x).val.val_lt _)

private theorem div_cell {d k i x : ℕ} (hi : i<k) :
    (cell d k x)/2^(k-(i+1))=2^(i+1)*x/d := by
  let t:=k-(i+1)
  have ex : i+1+t=k := by dsimp [t]; omega
  change (2^k*x/d)/2^t=_
  rw [Nat.div_div_eq_div_mul,←ex,pow_add,show 2^(i+1)*2^t*x=2^(i+1)*x*2^t by ring,
    Nat.mul_div_mul_right _ _ (by positivity)]

private theorem floor_column {d : ℕ} [NeZero d] (odd : Odd d) (i : ℕ) (x : U d) :
    column x (2^(i+1) : ZMod d) = ((2^(i+1)*x.val.val/d%2:ℕ):Bit) := by
  let z:=2^(i+1)*x.val.val
  have rep : (z:ZMod d)=2^(i+1)*x.val := by simp [z]
  have even : z%2=0 := by
    rw [show z=(2^i*x.val.val)*2 by dsimp [z]; rw [pow_succ]; ring]
    simp
  have eq:=Nat.mod_add_div z d
  obtain ⟨v,hv⟩:=odd
  have step : z%d+2*(v*(z/d))+z/d=z := by
    calc _ = z%d+(2*v+1)*(z/d) := by ring
         _ = _ := by rwa [←hv]
  unfold column
  rw [←rep,ZMod.val_natCast,ZMod.natCast_eq_natCast_iff]
  change z%d%2=(z/d%2)%2
  omega

/-- At site 2^(i+1), the normalized reading is bit k−i−1 of the word. -/
theorem reading {d k i : ℕ} [NeZero d] (odd : Odd d) (hi : i<k) (r x : U d) :
    (word k r x).testBit (k-(i+1))=true ↔
      column x (2^(i+1) : ZMod d)+column (r/x) (2^(i+1) : ZMod d)=1 := by
  unfold word
  rw [Nat.testBit_xor]
  simp only [Nat.testBit_to_div_mod,div_cell hi,floor_column odd]
  have cases' (n : ℕ) : n%2=0 ∨ n%2=1 := by omega
  rcases cases' (2^(i+1)*x.val.val/d) with hx|hx <;>
    rcases cases' (2^(i+1)*(r/x).val.val/d) with hy|hy <;> simp [hx,hy]

/-- Each valid k-bit word describes precisely the candidates with those
k readings. The result also covers the empty menu. -/
theorem match_iff {d k w : ℕ} [NeZero d] (odd : Odd d) (valid : w<2^k) (r x : U d) :
    word k r x=w ↔ ∀ i<k, (w.testBit (k-(i+1))=true ↔
      column x (2^(i+1) : ZMod d)+column (r/x) (2^(i+1):ZMod d)=1) := by
  constructor
  · rintro rfl i hi; exact reading odd hi r x
  · intro bits
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases small : b<k
    · let i:=k-(b+1)
      have hi : i<k := by dsimp [i]; omega
      have index : k-(i+1)=b := by dsimp [i]; omega
      have h := (reading odd hi r x).trans (bits i hi).symm
      rw [index] at h
      simpa using h
    · have bk : 2^k ≤ 2^b := Nat.pow_le_pow_right (by decide) (by omega)
      simp only [Nat.testBit_to_div_mod,Nat.div_eq_of_lt ((word_lt k r x).trans_le bk),
        Nat.div_eq_of_lt (valid.trans_le bk)]

private theorem divide_scale {d : ℕ} (r x u : U d) :
    (r/u^2)/(x/u)=(r/x)/u := by
  simp only [div_eq_mul_inv,pow_two,mul_inv_rev,inv_inv]
  calc _ = (r*x⁻¹*u⁻¹)*(u⁻¹*u) := by ac_rfl
       _ = _ := by simp

/-- Starting at site one instead of two just rescales the public product
by the inverse of four and the first ending by the inverse of two. -/
theorem reading_from_one {d k i : ℕ} [NeZero d] (odd : Odd d) (hi : i<k) (r x : U d) :
    let two:=ZMod.unitOfCoprime 2 odd.coprime_two_left
    (word k (r/two^2) (x/two)).testBit (k-(i+1))=true ↔
      column x (2^i : ZMod d)+column (r/x) (2^i : ZMod d)=1 := by
  let two:=ZMod.unitOfCoprime 2 odd.coprime_two_left
  change (word k (r/two^2) (x/two)).testBit (k-(i+1))=true ↔ _
  rw [reading odd hi,divide_scale]
  have col (u : U d) : column (u/two) (2^(i+1):ZMod d)=column u (2^i:ZMod d) := by
    have mul : two*(u/two)=u := by simp [div_eq_mul_inv,mul_comm,mul_left_comm]
    have eq : (2:ZMod d)*(u/two).val=u.val := by
      simpa only [two,Units.val_mul,ZMod.coe_unitOfCoprime,Nat.cast_ofNat] using congrArg Units.val mul
    simp only [column,pow_succ,mul_assoc,eq]
  rw [col,col]

/-- Number of ordered first endings with the observed word. -/
noncomputable def frequency {d : ℕ} [NeZero d] (k : ℕ) (r : U d) (w : ℕ) :=
  ((univ : Finset (U d)).filter fun x => word k r x=w).card

/-- Number of ordered points on the fixed modular hyperbola in one
specified pair of dyadic cells. -/
noncomputable def box {d : ℕ} [NeZero d] (k : ℕ) (r : U d) (u v : ℕ) :=
  ((univ : Finset (U d)).filter fun x =>
    cell d k x.val.val=u ∧ cell d k (r/x).val.val=v).card

theorem frequency_eq {d : ℕ} [NeZero d] (k : ℕ) (r : U d) (w : ℕ) :
    frequency k r w = ∑ u ∈ range (2^k), box k r u (u ^^^ w) := by
  let F:=(univ : Finset (U d)).filter fun x=>word k r x=w
  let f (x : U d):=cell d k x.val.val
  have sums:=sum_card_fiberwise_eq_card_filter F (range (2^k)) f
  have cover : F.filter (fun x=>f x∈range (2^k))=F :=
    filter_true_of_mem fun x _=>mem_range.mpr (cell_lt x.val.val_lt _)
  rw [cover] at sums
  change F.card=_
  rw [←sums]
  apply sum_congr rfl
  intro u _
  unfold box
  congr 1
  ext x
  simp only [F,f,mem_filter,mem_univ,true_and,word]
  constructor
  · rintro ⟨e,eq⟩
    rw [eq] at e
    exact ⟨eq,by rw [←e,Nat.xor_cancel_left]⟩
  · rintro ⟨eq,v⟩
    exact ⟨by rw [eq,v,Nat.xor_cancel_left],eq⟩

/-- First integer in the half-open cell indexed by u. -/
def edge (d T u : ℕ) := (u*d+(T-1))/T

private theorem edge_le {T : ℕ} (tp : 0<T) (d u x : ℕ) :
    edge d T u ≤ x ↔ u*d ≤ T*x := by
  change (u*d+(T-1))/T≤x ↔ _
  rw [←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul tp,Nat.succ_mul,Nat.mul_comm x]
  omega

private theorem cell_iff {d : ℕ} (dp : 0<d) (k u x : ℕ) : cell d k x=u ↔
    edge d (2^k) u≤x ∧ x<edge d (2^k) (u+1) := by
  have tp : 0<2^k := by positivity
  rw [edge_le tp,←not_le (a:=edge d (2^k) (u+1)),edge_le tp]
  unfold cell
  rw [Nat.div_eq_iff dp,Nat.add_mul,one_mul]
  omega

private theorem edge_step {d T : ℕ} (tp : 0<T) (u : ℕ) :
    edge d T u+d/T≤edge d T (u+1) ∧ edge d T (u+1)≤edge d T u+d/T+1 := by
  have e : (u+1)*d+(T-1)=(u*d+(T-1))+d := by ring
  dsimp only [edge]; rw [e,@Nat.add_div (u*d+(T-1)) d T tp]
  split <;> omega

/-- Count a square of ordinary integer representatives. If an endpoint
is d inclusive, the extra residue zero contributes no unit pairs. -/
noncomputable def square {d : ℕ} [NeZero d] (r : U d) (A B H : ℕ) :=
  ((univ : Finset (U d)).filter fun x =>
    x.val.val∈Ico A (A+H) ∧ (r/x).val.val∈Ico B (B+H)).card

/-- The uniform square estimate in Chan–Shparlinski (2010), equation (1).
The error E is measured in numbers of points. -/
def SquareEstimate {d : ℕ} [NeZero d] (r : U d) (E : ℝ) : Prop :=
  ∀ A B H : ℕ, 0<H → H<d → A+H≤d+1 → B+H≤d+1 →
    |(square r A B H : ℝ)-(H:ℝ)^2/d|≤E

private theorem square_box {d k u v : ℕ} [NeZero d] (r : U d) :
    let T : ℕ := 2^k
    let H:=d/T
    let A:=edge d T u
    let B:=edge d T v
    square r A B H ≤ box k r u v ∧ box k r u v ≤ square r A B (H+1) := by
  have dp:=NeZero.pos d
  have tp : 0<2^k := by positivity
  obtain ⟨ul,uh⟩:=edge_step (d:=d) tp u
  obtain ⟨vl,vh⟩:=edge_step (d:=d) tp v
  constructor
  · apply card_le_card
    intro x hx
    obtain ⟨_,xu,xv⟩:=mem_filter.mp hx
    obtain ⟨xu1,xu2⟩:=mem_Ico.mp xu
    obtain ⟨xv1,xv2⟩:=mem_Ico.mp xv
    exact mem_filter.mpr ⟨mem_univ _,(cell_iff dp _ _ _).mpr ⟨xu1,xu2.trans_le ul⟩,
      (cell_iff dp _ _ _).mpr ⟨xv1,xv2.trans_le vl⟩⟩
  · apply card_le_card
    intro x hx
    obtain ⟨_,xu,xv⟩:=mem_filter.mp hx
    obtain ⟨xu1,xu2⟩:=(cell_iff dp _ _ _).mp xu
    obtain ⟨xv1,xv2⟩:=(cell_iff dp _ _ _).mp xv
    exact mem_filter.mpr ⟨mem_univ _,mem_Ico.mpr ⟨xu1,xu2.trans_le uh⟩,
      mem_Ico.mpr ⟨xv1,xv2.trans_le vh⟩⟩

private theorem start_room {d T u : ℕ} (tp : 0<T) (uT : u<T) : edge d T u+d/T ≤ d := by
  apply (edge_step tp u).1.trans
  rw [edge_le tp]
  exact Nat.mul_le_mul_right d uT

/-- Finite population bracket from translated squares only. No independence
is assumed between the k parity readings. -/
theorem square_transfer {d k : ℕ} [NeZero d] (r : U d) {E : ℝ} (est : SquareEstimate r E)
    (nontrivial : 1<2^k) (fit : 2^k<d) {w : ℕ} (valid : w<2^k) :
    let T : ℕ := 2^k
    let H:=d/T
    (T:ℝ)*((H:ℝ)^2/d-E) ≤ (frequency k r w:ℝ) ∧
      (frequency k r w:ℝ) ≤ (T:ℝ)*(((H:ℝ)+1)^2/d+E) := by
  let T : ℕ := 2^k
  let H:=d/T
  have tp : 0<T := by positivity
  have hp : 0<H := Nat.div_pos fit.le tp
  have hd : H+1<d := by
    have le:=Nat.div_mul_le_self d T
    have twice:=Nat.mul_le_mul_left H (show 2≤T from nontrivial)
    change H*T≤d at le
    have dp : 2<d := by omega
    omega
  have bound (u : ℕ) (hu : u∈range T) :
      (H:ℝ)^2/d-E ≤ (box k r u (u ^^^ w):ℝ) ∧
      (box k r u (u ^^^ w):ℝ) ≤ ((H:ℝ)+1)^2/d+E := by
    have ur := start_room (d:=d) tp (mem_range.mp hu)
    have vr := start_room (d:=d) tp (Nat.xor_lt_two_pow (mem_range.mp hu) valid)
    let A:=edge d T u
    let B:=edge d T (u ^^^ w)
    change A+H≤d at ur
    change B+H≤d at vr
    have lo:= (abs_le.mp (est A B H hp (by omega) (by omega) (by omega))).1
    have hi:= (abs_le.mp (est A B (H+1) (by omega) hd (by omega) (by omega))).2
    obtain ⟨low,high⟩:=square_box (k:=k) (u:=u) (v:=u ^^^ w) r
    change square r A B H ≤ _ at low
    change _ ≤ square r A B (H+1) at high
    have lr : (square r A B H:ℝ) ≤ (box k r u (u ^^^ w):ℝ) := by exact_mod_cast low
    have hr : (box k r u (u ^^^ w):ℝ) ≤ (square r A B (H+1):ℝ) := by exact_mod_cast high
    push_cast at hi
    constructor <;> linarith
  rw [frequency_eq,Nat.cast_sum]
  change (T:ℝ)*_ ≤ (∑ u ∈ range T, _) ∧ (∑ u ∈ range T, _) ≤ (T:ℝ)*_
  constructor
  · simpa only [sum_const,card_range,nsmul_eq_mul] using
      sum_le_sum (s:=range T) (fun u hu => (bound u hu).1)
  · simpa only [sum_const,card_range,nsmul_eq_mul] using
      sum_le_sum (s:=range T) (fun u hu => (bound u hu).2)

private theorem rounding {D T H : ℝ} (tp : 1≤T) (fit : T≤D) (hn : 0≤H)
    (lo : H*T≤D) (hi : D<T*(H+1)) :
    D/T-2≤T*(H^2/D) ∧ T*((H+1)^2/D) ≤ D/T+3 := by
  have pos : 0<T := by linarith
  have dp : 0<D := pos.trans_le fit
  have low : 1≤D/T := (le_div_iff₀ pos).mpr (by simpa using fit)
  have lh : D/T-1 ≤ H := by
    have := (div_lt_iff₀ pos).mpr (show D<(H+1)*T by linarith)
    linarith only [this]
  have uh : H≤D/T := (le_div_iff₀ pos).mpr lo
  have lowAlg : T*((D/T-1)^2/D)=D/T-2+T/D := by field_simp; ring
  have hiAlg : T*((D/T+1)^2/D)=D/T+2+T/D := by field_simp; ring
  have ratlo : 0≤T/D := by positivity
  have rathi : T/D≤1 := (div_le_one dp).mpr fit
  constructor
  · have cmp := ((sq_le_sq₀ (by linarith only [low] : 0≤D/T-1) hn).mpr lh)
    have z := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right cmp dp.le) pos.le
    rw [lowAlg] at z; linarith only [z,ratlo]
  · have cmp := (sq_le_sq₀ (by positivity : 0≤H+1) (by positivity : 0≤D/T+1)).mpr (by linarith only [uh])
    have z := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right cmp dp.le) pos.le
    rw [hiAlg] at z; linarith only [z,rathi]

/-- Every individual word frequency is within T E + 4 of h/T, where
h=d−1 is the number of ordered unit endings and T=2^k. -/
theorem word_deviation {d k : ℕ} [prime : Fact d.Prime] (r : U d) {E : ℝ}
    (est : SquareEstimate r E) (nontrivial : 1<2^k) (fit : 2^k<d) {w : ℕ} (valid : w<2^k) :
    let T : ℕ := 2^k
    |(frequency k r w:ℝ)-(Fintype.card (U d):ℝ)/T| ≤ (T:ℝ)*E+4 := by
  let T : ℕ := 2^k
  let H:=d/T
  have bound:=square_transfer r est nontrivial fit valid
  change (T:ℝ)*((H:ℝ)^2/d-E) ≤ _ ∧ _ ≤ (T:ℝ)*(((H:ℝ)+1)^2/d+E) at bound
  have tr : (1:ℝ)≤T := by exact_mod_cast nontrivial.le
  have dr : (T:ℝ)≤d := by exact_mod_cast fit.le
  have h1 : (H:ℝ)*T ≤ d := by exact_mod_cast Nat.div_mul_le_self d T
  have h2 : (d:ℝ) < T*((H:ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ d (show 0<T by positivity)
  have z := rounding tr dr (by positivity) h1 h2
  have pos : 0<(T:ℝ) := by positivity
  have den : (1:ℝ)/T≤1 := (div_le_one pos).mpr tr
  have dpos:=prime.out.pos
  change |(frequency k r w:ℝ)-_/T|≤(T:ℝ)*E+4
  rw [ZMod.card_units_eq_totient,Nat.totient_prime prime.out,Nat.cast_sub (by omega : 1≤d),Nat.cast_one,sub_div]
  apply abs_le.mpr
  constructor <;> nlinarith only [z.1,z.2,bound.1,bound.2,den,show (0:ℝ)≤1/T by positivity]

/-- Count ordered pairs of candidate rows which give the identical word. -/
noncomputable def collisions {d : ℕ} [NeZero d] (k : ℕ) (r : U d) :=
  ∑ x : U d, frequency k r (word k r x)

private theorem masses {d k : ℕ} [NeZero d] (r : U d) (f : ℕ→ℝ) :
    (∑ w ∈ range (2^k), (frequency k r w:ℝ)*f w) = ∑ x : U d, f (word k r x) := by
  have maps : ∀ x∈(univ : Finset (U d)), word k r x∈range (2^k) :=
    fun x _=>mem_range.mpr (word_lt k r x)
  simpa only [frequency,sum_const,nsmul_eq_mul] using sum_fiberwise_of_maps_to' maps f

/-- Exact collision excess above the uniform 1/T baseline. After division
by h² the sum gives the probability for two independent uniform rows. -/
theorem collision_excess {d : ℕ} [NeZero d] (k : ℕ) (r : U d) :
    let T : ℕ := 2^k
    let h:ℝ:=Fintype.card (U d)
    (collisions k r:ℝ) = h^2/T + ∑ w ∈ range T, ((frequency k r w:ℝ)-h/T)^2 := by
  let T : ℕ := 2^k
  let h:ℝ:=Fintype.card (U d)
  let f (w:ℕ) : ℝ:=frequency k r w
  have total : (∑ w∈range T, f w)=h := by
    simpa [f,T,h] using masses (k:=k) r (fun _=>1)
  have sq : (∑ w∈range T, f w^2)=(collisions k r:ℝ) := by
    simpa only [sq,f,T,collisions,Nat.cast_sum] using masses (k:=k) r f
  have tp : (0:ℝ)<T := by positivity
  have expand (w:ℕ) : (f w-h/T)^2=f w^2-(2*h/T)*f w+(h/T)^2 := by ring
  change (collisions k r:ℝ) = h^2/T + ∑ w ∈ range T, (f w-h/T)^2
  rw [←sq]
  simp only [expand,sum_add_distrib,sum_sub_distrib,←mul_sum,total,sum_const,card_range,nsmul_eq_mul]
  field_simp
  ring

theorem collision_bounds {d k : ℕ} [Fact d.Prime] (r : U d) {E : ℝ}
    (est : SquareEstimate r E) (nontrivial : 1<2^k) (fit : 2^k<d) :
    let T : ℕ := 2^k
    let h:ℝ:=Fintype.card (U d)
    h^2/T ≤ (collisions k r:ℝ) ∧ (collisions k r:ℝ) ≤ h^2/T+T*((T:ℝ)*E+4)^2 := by
  let T : ℕ := 2^k
  let h:ℝ:=Fintype.card (U d)
  let D:ℝ:=(T:ℝ)*E+4
  have small : (∑ w ∈ range T, ((frequency k r w:ℝ)-h/T)^2) ≤ (T:ℝ)*D^2 := by
    have le (w:ℕ) (hw:w∈range T) : ((frequency k r w:ℝ)-h/T)^2≤D^2 := by
      have z:=abs_le.mp (word_deviation r est nontrivial fit (mem_range.mp hw))
      exact sq_le_sq' z.1 z.2
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum le
  have nonneg : 0≤∑ w ∈ range T, ((frequency k r w:ℝ)-h/T)^2 := by positivity
  rw [collision_excess]
  change _ ≤ h^2/T+_ ∧ h^2/T+_ ≤ h^2/T+_
  exact ⟨le_add_of_nonneg_right nonneg,add_le_add_left small _⟩

end PrimeFactors.OddPrefixBinaryBoxPopulation
