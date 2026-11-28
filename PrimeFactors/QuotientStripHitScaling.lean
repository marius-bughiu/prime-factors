import PrimeFactors.QuotientStripTwoHits
import Mathlib.Data.Nat.Dist

/-!
# Odd multiples of at most two primitive hit allocations

The smaller prime always multiplies the first coefficient. A scale multiplies
the sum and unsigned difference by c and the multiplier by c². The integer
height condition can remove large odd scales even after the parity test.
-/
namespace PrimeFactors.QuotientStripHitScaling
open QuotientStripGlobalSquare QuotientStripMultiplierSupport QuotientStripTwoHits
open QuotientStripRealFirst

def label (p q : ℕ) (A : Pair) := A.1*p+A.2*q
def root (p q : ℕ) (A : Pair) := Nat.dist (A.1*p) (A.2*q)

private theorem allocation_row (p q : ℕ) (A : Pair) :
    Row (p*q) (A.1*A.2) (label p q A) (root p q A) := by
  change (A.1*p+A.2*q)^2=(Nat.dist (A.1*p) (A.2*q))^2+4*(A.1*A.2)*(p*q)
  unfold Nat.dist
  rcases le_total (A.1*p) (A.2*q) with lo|hi
  · rw [Nat.sub_eq_zero_of_le lo,Nat.zero_add]
    have repl := congrArg (fun d : ℕ => d^2) (Nat.sub_add_cancel lo)
    dsimp only at repl
    have hz := congrArg (fun d : ℕ => d*(A.1*p)) (Nat.sub_add_cancel lo)
    dsimp only at hz
    nlinarith only [repl,hz]
  · rw [Nat.sub_eq_zero_of_le hi,Nat.add_zero]
    have repl := congrArg (fun d : ℕ => d^2) (Nat.sub_add_cancel hi)
    dsimp only at repl
    have hz := congrArg (fun d : ℕ => d*(A.2*q)) (Nat.sub_add_cancel hi)
    dsimp only at hz
    nlinarith only [repl,hz]

private theorem same_root {N h z d e : ℕ} (l : Row N h z d) (r : Row N h z e) : d=e := by
  change z^2=d^2+4*h*N at l
  change z^2=e^2+4*h*N at r
  exact (Nat.pow_left_inj (by decide : 2≠0)).mp (by omega)

private theorem accept_of_window {p q r : ℕ} {A : Pair}
    (win : Window (p*q) r (A.1*A.2) (label p q A)) : Accept (p:ℝ) q r A := by
  refine ⟨Nat.pos_of_mul_pos_right win.1,Nat.pos_of_mul_pos_left win.1,win.2.1,?_⟩
  apply (admitted_iff_trace rfl win.1).mpr
  dsimp only [label] at win
  exact ⟨by exact_mod_cast win.2.2.1,by exact_mod_cast win.2.2.2⟩

/-- Along a row already passing the schedule's parity test, exactly the
odd scales preserve parity at odd N. This theorem alone imposes no height cap. -/
theorem scaled_congruence {N h s c : ℕ} (odd : N%2=1) (base : Congruence N h s) :
    Congruence N (c^2*h) (c*s) ↔ c%2=1 := by
  by_cases co : c%2=1
  · let j := c/2
    have ce : c=2*j+1 := by dsimp [j]; omega
    have h4 : (c^2*h)%4=h%4 := by
      rw [ce,show (2*j+1)^2*h=h+4*((j*j+j)*h) by ring]
      simp
    have h2 : (c^2*h)%2=h%2 := by omega
    have s2 : (c*s)%2=s%2 := by rw [ce,show (2*j+1)*s=s+2*(j*s) by ring]; simp
    have out : Congruence N (c^2*h) (c*s) := by
      unfold Congruence at base ⊢
      rw [h2]
      split_ifs at base ⊢ with even
      · rwa [s2]
      · have half : s=2*(s/2) := by omega
        have scaled : (c*s)%4=s%4 := by
          have turn : c*s=s+4*(j*(s/2)) := by
            rw [ce]
            nlinarith only [congrArg (fun v : ℕ => j*v) half]
          rw [turn]; simp
        rw [scaled,base,Nat.add_mod h N,Nat.add_mod (c^2*h) N,h4]
    exact ⟨fun _=>co,fun _=>out⟩
  · have even : c=2*(c/2) := by omega
    have hz : (c*s)%2=0 := by rw [even,show 2*(c/2)*s=2*((c/2)*s) by ring]; simp
    have hk : (c^2*h)%2=0 := by rw [even,show (2*(c/2))^2*h=2*(2*(c/2)^2*h) by ring]; simp
    simp [Congruence,hk,hz,co]

/-- Exact remaining arithmetic conditions for a scaled row with primitive
weight h and primitive unsigned difference e. -/
def FitsScale (N r h e c : ℕ) : Prop :=
  c^2*h≤r ∧ 16*(c^2*h)*(r+1)^2*(c*e)^2 ≤ N*(16*(c^2*h)*(r+1)+1)

private theorem window_iff_gap {N r k z d : ℕ} (kp : 0<k) (row : Row N k z d) :
    Window N r k z ↔ k≤r ∧ 16*k*(r+1)^2*d^2≤N*(16*k*(r+1)+1) := by
  constructor
  · intro win; exact ⟨win.2.1,gap_cap win row⟩
  rintro ⟨kr,cap⟩
  change z^2=d^2+4*k*N at row
  refine ⟨kp,kr,by omega,?_⟩
  rw [mul_pow,row]
  unfold denominator
  nlinarith only [Nat.mul_le_mul_left (4*k) cap]

/-- Along a fixed ray the height condition is downward closed, including
smaller odd scales that need not divide the larger one. -/
theorem fits_smaller {N r h e c j : ℕ} (cp : 0<c) (jc : j≤c)
    (fit : FitsScale N r h e c) : FitsScale N r h e j := by
  have sq := Nat.pow_le_pow_left jc 2
  refine ⟨(Nat.mul_le_mul_right h sq).trans fit.1,?_⟩
  have diff := Nat.pow_le_pow_left (Nat.mul_le_mul_right e jc) 2
  have one := Nat.mul_le_mul_left (16*(c^2*h)*(r+1)^2) diff
  have both := Nat.mul_le_mul_left (j^2) (one.trans fit.2)
  have extra := Nat.mul_le_mul_right N sq
  apply Nat.le_of_mul_le_mul_left (c:=c^2) _ (pow_pos cp 2)
  nlinarith only [both,extra]

noncomputable def bases (p q r : ℕ) : Finset Pair := by
  classical
  exact ((Finset.Icc 1 r) ×ˢ (Finset.Icc 1 r)).filter (fun A =>
    A.1.Coprime A.2 ∧ Hit (p*q) r (A.1*A.2) (label p q A) (root p q A))

theorem mem_bases {p q r : ℕ} {A : Pair} :
    A∈bases p q r ↔ A.1.Coprime A.2 ∧
      Hit (p*q) r (A.1*A.2) (label p q A) (root p q A) := by
  classical
  constructor
  · exact fun h=>(Finset.mem_filter.mp h).2
  intro h
  have win := h.2.1
  have ap := Nat.pos_of_mul_pos_right win.1
  have bp := Nat.pos_of_mul_pos_left win.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨ap,(Nat.le_mul_of_pos_right _ bp).trans win.2.1⟩,
     Finset.mem_Icc.mpr ⟨bp,(Nat.le_mul_of_pos_left _ ap).trans win.2.1⟩⟩,h⟩

theorem bases_card {p q : ℕ} (pp : 0<p) (qp : 0<q) (r : ℕ) : (bases p q r).card≤2 := by
  apply at_most_two (x:=(p:ℝ)) (y:=(q:ℝ)) (r:=r) (by positivity) (by positivity)
  intro A ha
  obtain ⟨co,win,_,_⟩ := mem_bases.mp ha
  exact ⟨accept_of_window win,co⟩

theorem scaled_hit_iff {p q r c : ℕ} {A : Pair} (odd : (p*q)%2=1) (member : A∈bases p q r) :
    Hit (p*q) r (c^2*(A.1*A.2)) (c*label p q A) (c*root p q A) ↔
      c%2=1 ∧ FitsScale (p*q) r (A.1*A.2) (root p q A) c := by
  obtain ⟨_,base⟩ := mem_bases.mp member
  have parity := scaled_congruence (c:=c) odd base.2.1
  constructor
  · rintro ⟨win,ok,row⟩
    exact ⟨parity.mp ok,(window_iff_gap win.1 row).mp win⟩
  · rintro ⟨co,fit⟩
    have cp : 0<c := by omega
    have row := (scaled_row_iff (N:=p*q) (k:=A.1*A.2) (z:=label p q A)
      (d:=c*root p q A) cp).mpr ⟨_,rfl,base.2.2⟩
    exact ⟨(window_iff_gap (Nat.mul_pos (pow_pos cp 2) base.1.1) row).mpr fit,parity.mpr co,row⟩

/-- If any scale greater than one is feasible, the fixed pair has a single
primitive allocation in its entire sweep. Two primitive allocations therefore
exclude every nontrivial scaling of either. -/
theorem singleton_of_scale {p q r c : ℕ} {A : Pair} (pp : 0<p) (qp : 0<q)
    (odd : (p*q)%2=1) (member : A∈bases p q r) (big : 1<c) (co : c%2=1)
    (fit : FitsScale (p*q) r (A.1*A.2) (root p q A) c) : bases p q r={A} := by
  let scaled : Pair := (c*A.1,c*A.2)
  have sw : scaled.1*scaled.2=c^2*(A.1*A.2) := by dsimp [scaled]; ring
  have sl : label p q scaled=c*label p q A := by dsimp [scaled,label]; ring
  have win : Window (p*q) r (scaled.1*scaled.2) (label p q scaled) := by
    rw [sw,sl]; exact ((scaled_hit_iff odd member).mpr ⟨co,fit⟩).1
  have okA := mem_bases.mp member
  ext B
  rw [Finset.mem_singleton]
  constructor
  · intro mem
    obtain ⟨copB,hit⟩ := mem_bases.mp mem
    have same := scale_forces_line (A:=A) (by positivity : 0<(p:ℝ)) (by positivity : 0<(q:ℝ))
      big (accept_of_window win) (accept_of_window hit.1)
    exact (same_pair okA.1 copB (Nat.pos_of_mul_pos_right okA.2.1.1) same).symm
  · rintro rfl; exact member

/-- Complete description of every genuine integer square in the balanced
odd semiprime sweep. The base weights are oriented against p,q respectively.
The size assumptions keep both split entries below pq and k coprime to pq. -/
theorem all_hits {p q r k z d : ℕ} (pp : p.Prime) (qp : q.Prime) (order : p<q)
    (ratio : q≤2*p) (rlo : 5≤r) (cube : r^3≤p*q) (odd : (p*q)%2=1) :
    Hit (p*q) r k z d ↔ ∃ A∈bases p q r, ∃ c : ℕ, c%2=1 ∧
      FitsScale (p*q) r (A.1*A.2) (root p q A) c ∧
      k=c^2*(A.1*A.2) ∧ z=c*label p q A ∧ d=c*root p q A := by
  constructor
  · intro hit
    obtain ⟨small,_⟩ := small_coordinates pp.pos order.le ratio rlo cube hit.1 hit.2.2
    have prime_unit {v : ℕ} (vp : v.Prime) (kv : k<v) : k.Coprime v :=
      (vp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hit.1.1 kv)).symm
    have cop := Nat.coprime_mul_iff_right.mpr ⟨prime_unit pp small,prime_unit qp (small.trans order)⟩
    obtain ⟨c,h,s,e,_,wk,wz,wd,prim,base,_⟩ := primitive_descent odd cop hit.1 hit.2.2
    have coords := (small_coordinates pp.pos order.le ratio rlo cube base.1 base.2.2).2
    have diff := balanced_gap (Nat.mul_pos pp.pos qp.pos) ratio (by omega) base.1 base.2.2
    obtain ⟨a,b,wt,tr,_,_⟩ := narrow_allocation pp qp order ratio base.1.1 (by omega) diff base.2.2
    let A : Pair := (a,b)
    have labelEq : s=label p q A := tr
    have row : Row (p*q) (A.1*A.2) (label p q A) e := by
      change Row (p*q) (a*b) (label p q A) e
      rw [wt,←labelEq]; exact base.2.2
    have rootEq : e=root p q A := same_root row (allocation_row p q A)
    have member : A∈bases p q r := by
      apply mem_bases.mpr
      refine ⟨QuotientStripAllocationRange.primitive_allocation prim wt.symm tr,?_⟩
      change Hit (p*q) r (a*b) (label p q A) (root p q A)
      rwa [wt,←labelEq,←rootEq]
    have wk' : k=c^2*(A.1*A.2) := wt ▸ wk
    have wz' := wz.trans (congrArg (c*·) labelEq)
    have wd' := wd.trans (congrArg (c*·) rootEq)
    rw [wk',wz',wd'] at hit
    obtain ⟨co,fit⟩ := (scaled_hit_iff odd member).mp hit
    exact ⟨A,member,c,co,fit,wk',wz',wd'⟩
  · rintro ⟨A,member,c,co,fit,rfl,rfl,rfl⟩
    exact (scaled_hit_iff odd member).mpr ⟨co,fit⟩

end PrimeFactors.QuotientStripHitScaling
