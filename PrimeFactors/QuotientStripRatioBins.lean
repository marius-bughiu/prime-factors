import PrimeFactors.CircleMarkRationalFrequency
import PrimeFactors.QuotientStripRealFirst
import PrimeFactors.QuotientStripTwoHits

/-!
# How many narrow ratio intervals have many different first multipliers?

The population is a partition of [1,2] into prescribed equal intervals. The
product is fixed, and the factor coordinates realizing each center are real.
-/

namespace PrimeFactors.QuotientStripRatioBins

open Finset CircleMarkRationalFrequency
abbrev Pair := ℕ × ℕ

/-- z=(u,b) represents the center 1+u/b with 1≤u≤b≤Q. -/
noncomputable def centers (Q : ℕ) : Finset Pair :=
  (primitive Q Q).filter fun z => z.1≤z.2

private theorem mem_centers {z : Pair} {Q : ℕ} : z∈centers Q ↔
    0<z.1 ∧ z.1≤z.2 ∧ z.2≤Q ∧ z.1.Coprime z.2 := by
  simp only [centers,primitive,rectangle,mem_filter,mem_product,mem_Icc]
  constructor
  · rintro ⟨⟨⟨⟨hp,_⟩,⟨_,cap⟩⟩,co⟩,le⟩
    exact ⟨hp,le,cap,co⟩
  · rintro ⟨hp,le,cap,co⟩
    exact ⟨⟨⟨⟨hp,le.trans cap⟩,⟨hp.trans_le le,cap⟩⟩,co⟩,le⟩

theorem total {Q : ℕ} (qp : 0<Q) : Q^2<4*(centers Q).card := by
  classical
  let T := centers Q
  have subset : primitive Q Q⊆T∪T.image Prod.swap := by
    intro z mem
    obtain ⟨⟨⟨up,uq⟩,⟨bp,bq⟩⟩,co⟩ := (show (1≤z.1 ∧ z.1≤Q) ∧ (1≤z.2 ∧ z.2≤Q) from by
      simpa only [rectangle,mem_product,mem_Icc] using (mem_filter.mp mem).1),
      (mem_filter.mp mem).2
    rcases le_total z.1 z.2 with le|le
    · exact mem_union_left _ (mem_centers.mpr ⟨up,le,bq,co⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨z.swap,mem_centers.mpr ⟨bp,le,uq,co.symm⟩,rfl⟩)
  have size := (card_le_card subset).trans (card_union_le ..)
  have small := card_image_le (s:=T) (f:=Prod.swap)
  have many := majority qp qp
  change (primitive Q Q).card≤T.card+(T.image Prod.swap).card at size
  change Q^2<4*T.card
  rw [pow_two]
  omega

/-- Index j denotes the half-open cell j/B < u/b ≤ (j+1)/B. -/
def index (B : ℕ) (z : Pair) := (B*z.1-1)/z.2
def weight (z : Pair) := (z.2+z.1)*z.2
noncomputable def cell (Q B j : ℕ) := (centers Q).filter fun z => index B z=j
noncomputable def weights (Q B j : ℕ) : Finset ℕ := (cell Q B j).image weight

theorem index_spec {Q B : ℕ} {z : Pair} (bp : 0<B) (mem : z∈centers Q) :
    index B z*z.2<B*z.1 ∧ B*z.1≤(index B z+1)*z.2 ∧ index B z<B := by
  obtain ⟨up,ub,_,_⟩ := mem_centers.mp mem
  have dp : 0<z.2 := up.trans_le ub
  have prod := Nat.mul_pos bp up
  have low := Nat.div_mul_le_self (B*z.1-1) z.2
  have high := Nat.lt_mul_div_succ (B*z.1-1) dp
  have bound := Nat.mul_le_mul_left B ub
  unfold index
  refine ⟨by omega,by simpa only [Nat.mul_comm z.2] using (show B*z.1≤z.2*((B*z.1-1)/z.2+1) by omega),?_⟩
  exact (Nat.div_lt_iff_lt_mul dp).mpr (by omega)

private theorem by_denominator {Q B j : ℕ} {x y : Pair} (qsmall : Q≤2*B)
    (bp : 0<B) (xm : x∈cell Q B j) (ym : y∈cell Q B j) (same : weight x=weight y) :
    ¬x.2<y.2 := by
  obtain ⟨xc,xi⟩ := mem_filter.mp xm
  obtain ⟨yc,yi⟩ := mem_filter.mp ym
  obtain ⟨_,small,_,_⟩ := mem_centers.mp xc
  obtain ⟨_,_,xq,_⟩ := mem_centers.mp xc
  obtain ⟨_,hx,_⟩ := index_spec bp xc
  obtain ⟨ly,_,_⟩ := index_spec bp yc
  rw [xi] at hx
  rw [yi] at ly
  intro lt
  have growth := Nat.pow_le_pow_left (show x.2+1≤y.2 by omega) 2
  have diff := Nat.mul_le_mul_left (B+j) growth
  have gain := Nat.mul_le_mul_right x.2 (show x.2≤2*B by omega)
  dsimp [weight] at same
  nlinarith only [diff,gain,Nat.mul_le_mul_right x.2 hx,
    Nat.mul_lt_mul_of_pos_right ly (by omega : 0<y.2),congrArg (B*·) same,
    Nat.zero_le B,Nat.zero_le j,Nat.zero_le (j*x.2)]

theorem weights_card {Q B j : ℕ} (qsmall : Q≤2*B) (bp : 0<B) :
    (weights Q B j).card=(cell Q B j).card := by
  apply card_image_of_injOn
  intro x xm y ym eqn
  have dx := by_denominator qsmall bp xm ym eqn
  have dy := by_denominator qsmall bp ym xm eqn.symm
  have den : x.2=y.2 := by omega
  have pos := (mem_centers.mp (mem_filter.mp ym).1).1.trans_le (mem_centers.mp (mem_filter.mp ym).1).2.1
  change (x.2+x.1)*x.2=(y.2+y.1)*y.2 at eqn
  rw [den] at eqn
  have := Nat.eq_of_mul_eq_mul_right pos eqn
  exact Prod.ext (by omega) den

/-- Distinct reduced slopes with denominators up to Q have distinct indices
on the finer grid with exactly Q² intervals. -/
private theorem fine_inj {Q : ℕ} (qp : 0<Q) : Set.InjOn (index (Q^2)) (centers Q : Set Pair) := by
  have q2 : 0<Q^2 := by positivity
  have ordered {x y : Pair} (xm : x∈centers Q) (ym : y∈centers Q)
      (same : index (Q^2) x=index (Q^2) y) : ¬x.1*y.2<y.1*x.2 := by
    obtain ⟨up,ub,xq,_⟩ := mem_centers.mp xm
    obtain ⟨vp,vd,yq,_⟩ := mem_centers.mp ym
    obtain ⟨lo,_,_⟩ := index_spec q2 xm
    obtain ⟨_,hi,_⟩ := index_spec q2 ym
    rw [←same] at hi
    intro lt
    have step := Nat.mul_le_mul_left (Q^2) (show x.1*y.2+1≤y.1*x.2 by omega)
    have cap := Nat.mul_le_mul xq yq
    nlinarith only [step,cap,Nat.mul_lt_mul_of_pos_right lo (vp.trans_le vd),
      Nat.mul_le_mul_right x.2 hi]
  intro x xm y ym eqn
  have l := ordered xm ym eqn
  have h := ordered ym xm eqn.symm
  exact QuotientStripTwoHits.same_pair (mem_centers.mp xm).2.2.2 (mem_centers.mp ym).2.2.2
    (mem_centers.mp xm).1 (by rw [Nat.mul_comm x.2 y.1]; omega)

private theorem cell_cap {Q B F j : ℕ} (qp : 0<Q) (bp : 0<B) (factor : B*F=Q^2) :
    (cell Q B j).card≤F := by
  have cover : (cell Q B j).image (index (Q^2))⊆Ico (j*F) ((j+1)*F) := by
    intro i mem
    obtain ⟨z,zm,rfl⟩ := mem_image.mp mem
    obtain ⟨zc,zi⟩ := mem_filter.mp zm
    obtain ⟨lo,hi,_⟩ := index_spec bp zc
    rw [zi] at lo hi
    obtain ⟨flo,fhi,_⟩ := index_spec (by positivity : 0<Q^2) zc
    obtain ⟨zp,zb,_,_⟩ := mem_centers.mp zc
    have dp := zp.trans_le zb
    have fp : 0<F := by by_contra! zero; simp [show F=0 by omega] at factor; omega
    have l : j*F*z.2<(index (Q^2) z+1)*z.2 := by
      calc _ = F*(j*z.2) := by ring
           _ < F*(B*z.1) := Nat.mul_lt_mul_of_pos_left lo fp
           _ = Q^2*z.1 := by rw [←factor]; ring
           _ ≤ _ := fhi
    have h : index (Q^2) z*z.2<((j+1)*F)*z.2 := by
      calc _ < Q^2*z.1 := flo
           _ = F*(B*z.1) := by rw [←factor]; ring
           _ ≤ _ := by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left F hi
    exact mem_Ico.mpr ⟨by have := Nat.lt_of_mul_lt_mul_right l; omega,Nat.lt_of_mul_lt_mul_right h⟩
  have inject := (fine_inj qp).mono (show (cell Q B j:Set Pair)⊆centers Q from fun _ hz => (mem_filter.mp hz).1)
  have cap := card_le_card cover
  rw [card_image_of_injOn inject, Nat.card_Ico, Nat.add_mul,one_mul] at cap
  omega

/-- More than one eighth of the clue intervals have more than F/8 distinct
weights among these reduced centers. Here F is Q² divided by the bin count. -/
theorem many_bins {Q B F : ℕ} (qp : 0<Q) (bp : 0<B) (qsmall : Q≤2*B) (factor : B*F=Q^2) :
    B < 8*((range B).filter fun j => F<8*(weights Q B j).card).card := by
  classical
  let S := (range B).filter fun j => F<8*(weights Q B j).card
  have partition := card_eq_sum_card_fiberwise (s:=centers Q) (t:=range B) (f:=index B)
    (fun z hz => mem_range.mpr (index_spec bp hz).2.2)
  change (centers Q).card=∑ j∈range B,(cell Q B j).card at partition
  have major (j : ℕ) (jm : j∈range B) :
      8*(cell Q B j).card≤F+(if j∈S then 8*F else 0) := by
    by_cases rich : j∈S
    · simp only [rich,if_true]
      have cap := cell_cap (j:=j) qp bp factor
      omega
    · simp only [rich,if_false,add_zero]
      have miss : ¬F<8*(weights Q B j).card := fun h => rich (mem_filter.mpr ⟨jm,h⟩)
      rw [weights_card qsmall bp] at miss
      omega
  have bound := sum_le_sum major
  rw [←mul_sum,←partition,sum_add_distrib] at bound
  have sumS : (∑ j∈range B, if j∈S then 8*F else 0)=S.card*(8*F) := by
    rw [←sum_filter]
    have same : (range B).filter (·∈S)=S := by ext j; simp [S,and_assoc]
    rw [same]; simp
  rw [sumS] at bound
  simp only [sum_const,card_range,nsmul_eq_mul] at bound
  have count := total qp
  change B<8*S.card
  have inc : B*F < (8*S.card)*F := by nlinarith only [bound,count,factor]
  exact Nat.lt_of_mul_lt_mul_right inc

/-- Every counted multiplier is first at a real factor pair with the
specified product and a ratio in exactly the counted cell. -/
theorem realizes {Q B r j k : ℕ} {N : ℝ} (np : 0<N) (bp : 0<B) (cap : 2*Q^2≤r)
    (mem : k∈weights Q B j) : ∃ a b : ℕ, ∃ x y : ℝ,
    a*b=k ∧ a.Coprime b ∧ 0<x ∧ x≤y ∧ y≤2*x ∧ x*y=N ∧
    (1+(j:ℝ)/B)<y/x ∧ y/x≤1+((j+1:ℕ):ℝ)/B ∧
    QuotientStripRealFirst.admitted N r x y a b ∧
    ∀ u v : ℕ, 0<u → 0<v → u*v<k → ¬QuotientStripRealFirst.admitted N r x y u v := by
  obtain ⟨z,zm,rfl⟩ := mem_image.mp mem
  obtain ⟨zc,zi⟩ := mem_filter.mp zm
  obtain ⟨up,ub,bq,co⟩ := mem_centers.mp zc
  have bpos := up.trans_le ub
  have base : (z.2+z.1).Coprime z.2 := by simpa [Nat.coprime_add_self_left] using co
  have upper : weight z≤r := by
    apply le_trans _ cap
    have := Nat.mul_le_mul (Nat.add_le_add bq (ub.trans bq)) bq
    dsimp [weight]; nlinarith only [this]
  obtain ⟨xp,xy,bal,prod,_,_,ratio,_,inside,first⟩ := QuotientStripRealFirst.centered np
    (Nat.mul_pos (by omega : 0<z.2+z.1) bpos) upper (by omega) (by omega) base
  obtain ⟨lo,hi,_⟩ := index_spec bp zc
  rw [zi] at lo hi
  have dp : (0:ℝ)<z.2 := by exact_mod_cast bpos
  have rp : (0:ℝ)<B := by exact_mod_cast bp
  have l : (j:ℝ)/B<(z.1:ℝ)/z.2 := (div_lt_div_iff₀ rp dp).mpr (by exact_mod_cast (by nlinarith only [lo] : j*z.2<z.1*B))
  have h : (z.1:ℝ)/z.2≤((j+1:ℕ):ℝ)/B := (div_le_div_iff₀ dp rp).mpr (by exact_mod_cast (by nlinarith only [hi] : z.1*B≤(j+1)*z.2))
  have form : ((z.2+z.1:ℕ):ℝ)/z.2=1+(z.1:ℝ)/z.2 := by push_cast; rw [add_div,div_self dp.ne']
  exact ⟨z.2+z.1,z.2,_,_,rfl,base,xp,xy,bal,prod,
    by rw [ratio,form]; linarith only [l],by rw [ratio,form]; linarith only [h],inside,
    fun u v up vp lt => (first u v up vp lt).2⟩

set_option exponentiation.threshold 4096 in
/-- With 512 bits of absolute ratio resolution, over one eighth of the bins
contain more than 2^165 distinct first multipliers for varying real pairs. -/
theorem resolution_512 :
    2^509 < ((range (2^512)).filter fun j =>
      2^165 < (weights (2^340) (2^512) j).card).card := by
  have mass := many_bins (Q:=2^340) (B:=2^512) (F:=2^168)
    (by positivity) (by positivity) (by decide) (by decide)
  have same (j : ℕ) :
      2^168<8*(weights (2^340) (2^512) j).card ↔
      2^165<(weights (2^340) (2^512) j).card := by
    rw [show (2:ℕ)^168=8*2^165 by decide]
    omega
  simp_rw [same] at mass
  rw [show (2:ℕ)^512=8*2^509 by decide] at mass
  -- Keep the bin count, which is itself 2^512, in the same representation.
  simpa only [show (8:ℕ)*2^509=2^512 by decide] using Nat.lt_of_mul_lt_mul_left mass

set_option exponentiation.threshold 4096 in
theorem full_width_cap {N r : ℕ} (lo : 2^2047≤N) (top : N<(r+1)^3) :
    2*(2^340)^2≤r :=
  (by decide : 2*(2^340)^2≤(2:ℕ)^682).trans (QuotientStripSupportPopulation.cube_cap lo top)

/-- The very first interval next to ratio one behaves differently. Its entire
width can have first multiplier one, even for the same fixed product. -/
theorem near_equal_first {x y : ℝ} {r B : ℕ} (xp : 0<x) (xy : x≤y)
    (precision : r+1≤B^2) (narrow : (B:ℝ)*(y-x)≤x) :
    QuotientStripRealFirst.admitted (x*y) r x y 1 1 ∧
      ∀ a b : ℕ, 0<a → 0<b → ¬a*b<1 := by
  have yp := xp.trans_le xy
  have ep : 0≤y-x := sub_nonneg.mpr xy
  have sp : (0:ℝ)<r+1 := by positivity
  have prec : (r:ℝ)+1≤(B:ℝ)^2 := by exact_mod_cast precision
  have g := mul_self_le_mul_self (mul_nonneg (by positivity : 0≤(B:ℝ)) ep) narrow
  have cap : ((r:ℝ)+1)*(x-y)^2≤x*y := by
    nlinarith only [g,mul_le_mul_of_nonneg_right prec (sq_nonneg (y-x)),mul_le_mul_of_nonneg_left xy xp.le]
  constructor
  · unfold QuotientStripRealFirst.admitted QuotientStripRealFirst.gapLimit
    simp only [one_mul,Nat.cast_one]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left cap (show 0≤16*((r:ℝ)+1) by positivity),
      mul_nonneg xp.le yp.le]
  · intro a b ap bp
    exact not_lt.mpr (Nat.mul_pos ap bp)

end PrimeFactors.QuotientStripRatioBins
