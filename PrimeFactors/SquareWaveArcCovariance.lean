import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! # Covariance bound from rounding signed arc counts

One shifted lattice count on a half-open interval of fixed length takes
two consecutive integer values. Centering the entire signed reading at
the midpoint of its available range gives a bound linear in the number
of arcs. All finite-population means here are rational. -/

namespace PrimeFactors.SquareWaveArcCovariance

open Finset
open scoped BigOperators

/-- Integer points on [x,x+L) are counted by the difference of ceilings. -/
theorem arc_rounding (x L : ℚ) :
    ⌊L⌋ ≤ ⌈x+L⌉-⌈x⌉ ∧ ⌈x+L⌉-⌈x⌉ ≤ ⌊L⌋+1 := by
  have a:=Int.ceil_lt_add_one x
  have b:=Int.le_ceil (x+L)
  have c:=Int.le_ceil x
  have d:=Int.ceil_lt_add_one (x+L)
  have e:=Int.floor_le L
  have f:=Int.lt_floor_add_one L
  have lo : ⌊L⌋-1<⌈x+L⌉-⌈x⌉ := by
    exact_mod_cast (show ((⌊L⌋:ℤ):ℚ)-1<⌈x+L⌉-⌈x⌉ by linarith only [a,b,e])
  have hi : ⌈x+L⌉-⌈x⌉<⌊L⌋+2 := by
    exact_mod_cast (show ((⌈x+L⌉:ℤ):ℚ)-⌈x⌉<⌊L⌋+2 by linarith only [c,d,f])
  omega

variable {α ι : Type*} [Fintype α] [Nonempty α]

/-- If X in [−1,1] and Y in [b−R,b+R] have common mean m, their
covariance has absolute value at most R(1−m²). -/
theorem covariance (X Y : α→ℚ) (m b R : ℚ)
    (bound : ∀ i, |X i|≤1) (radius : ∀ i, |Y i-b|≤R)
    (mx : (𝔼 i,X i)=m) (my : (𝔼 i,Y i)=m) :
    |(𝔼 i,X i*Y i)-m^2|≤(1-m^2)*R := by
  have bm : |m|≤1:=by
    rw [←mx]
    exact (abs_expect_le univ X).trans (expect_le univ_nonempty fun i _=>bound i)
  have rp : 0≤R:=(abs_nonneg _).trans (radius (Classical.arbitrary α))
  have dev (i) : |X i-m|≤1-X i*m:=by
    obtain ⟨nm,pm⟩:=abs_le.mp bm
    obtain ⟨nx,px⟩:=abs_le.mp (bound i)
    rw [abs_le]
    constructor
    · nlinarith only [mul_nonneg (by linarith : 0≤1+X i) (sub_nonneg.mpr pm)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr px) (by linarith : 0≤1+m)]
  have point (i) : |(X i-m)*(Y i-b)|≤(1-X i*m)*R:=by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (radius i) (abs_nonneg _)).trans (mul_le_mul_of_nonneg_right (dev i) rp)
  have all:= (abs_expect_le univ (fun i=>(X i-m)*(Y i-b))).trans
    (expect_le_expect (s:=univ) (fun i _=>point i))
  have ex (i) : (X i-m)*(Y i-b)= X i*Y i-X i*b-m*Y i+m*b:=by ring
  have cancel (a b c : ℚ) : a-b-c+b=a-c:=by ring
  simpa only [ex,expect_add_distrib,expect_sub_distrib,Fintype.expect_const,←expect_mul,←mul_expect,
    mx,my,pow_two,cancel] using all

omit [Fintype α] [Nonempty α] in
/-- Signed values made from a finite set of arcs all fit within B/v of
a single common center. Endpoints are half-open, and arbitrary shifts in
each coordinate are allowed. -/
theorem arc_radius (I : Finset ι) (L : ι→ℚ) (t : α→ι→ℚ) (v : ℚ) (vp : 0<v) :
    let low:ℤ:=∑i∈I,⌊L i⌋
    let Y:=fun x : α=>1-2*(∑i∈I,((⌈t x i+L i⌉-⌈t x i⌉:ℤ):ℚ))/v
    let b:=1-(2*(low:ℚ)+I.card)/v
    ∀ x,|Y x-b|≤I.card/v := by
  intro low Y b x
  let C:=fun i=>⌈t x i+L i⌉-⌈t x i⌉
  have lo : low≤∑i∈I,C i:=sum_le_sum (fun i _=>(arc_rounding (t x i) (L i)).1)
  have hi : (∑i∈I,C i)≤low+I.card:=by
    simpa [C,low,sum_add_distrib] using sum_le_sum (s:=I) (fun i _=>(arc_rounding (t x i) (L i)).2)
  have lq : (low:ℚ) ≤ ∑i∈I,(C i:ℚ):=by exact_mod_cast lo
  have hq : (∑i∈I,(C i:ℚ))≤(low:ℚ)+I.card:=by exact_mod_cast hi
  change |(1-2*(∑i∈I,(C i:ℚ))/v)-(1-(2*(low:ℚ)+I.card)/v)|≤I.card/v
  rw [show (1-2*(∑i∈I,(C i:ℚ))/v)-(1-(2*(low:ℚ)+I.card)/v)=
    (2*(low:ℚ)+I.card-2*(∑i∈I,(C i:ℚ)))/v by ring,abs_div,abs_of_pos vp]
  apply div_le_div_of_nonneg_right _ vp.le
  rw [abs_le]; constructor <;> linarith only [lq,hq]

/-- At mean square at most 1/9, a spread of radius at most 1/4
forces Hamming disagreement probability at least one third. -/
theorem third (X Y : α→ℚ) (m b R : ℚ)
    (bound : ∀ i, |X i|≤1) (radius : ∀ i, |Y i-b|≤R)
    (mx : (𝔼 i,X i)=m) (my : (𝔼 i,Y i)=m)
    (small : 9*m^2≤1) (narrow : 4*R≤1) :
    (1:ℚ)/3 ≤ (1-(𝔼 i,X i*Y i))/2 := by
  have cap:=(abs_le.mp (covariance X Y m b R bound radius mx my)).2
  nlinarith only [cap,small,mul_nonneg (by linarith only [small] : 0≤1-m^2)
    (by linarith only [narrow] : 0≤1-4*R)]

end PrimeFactors.SquareWaveArcCovariance
