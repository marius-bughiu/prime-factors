import PrimeFactors.QuotientStripIntegerExtrema
import PrimeFactors.QuotientStripResidueRectangle
import Mathlib.Algebra.Ring.Int.Parity

/-!
# Fixed divisors on finite weighted-trace grids

The product changes quadratically when either trace advances along an
arithmetic progression. The first and second differences in each direction
and the mixed difference give its exact fixed divisor. An interval of one
or two points contributes only the differences that can actually be taken.
A fixed divisor of zero means that the product is constant.
-/

namespace PrimeFactors.QuotientStripTraceContent
open QuotientStripIntegerExtrema QuotientStripNeighborCertificate

def change (U V t : ℤ) := U*t+V*t^2

private theorem gcd_iff (D a b : ℤ) :
    D∣(Int.gcd a b:ℤ) ↔ D∣a ∧ D∣b :=
  ⟨fun h => ⟨h.trans Int.gcd_dvd_left,h.trans Int.gcd_dvd_right⟩,
    fun h => Int.dvd_coe_gcd h.1 h.2⟩

private theorem from_differences {D U V : ℤ} (first : D∣U+V) (second : D∣2*V) (t : ℤ) :
    D∣change U V t := by
  obtain ⟨k,hk⟩ := t.even_mul_pred_self.two_dvd
  have eqn : change U V t=(U+V)*t+(2*V)*k := by
    unfold change
    linear_combination V*hk
  exact eqn ▸ dvd_add (dvd_mul_of_dvd_left first t) (dvd_mul_of_dvd_left second k)

private theorem at_two {D U V : ℤ} (first : D∣change U V 1) (second : D∣change U V 2) :
    D∣2*V := by
  have eqn : change U V 2-2*change U V 1=2*V := by unfold change; ring
  exact eqn ▸ dvd_sub second (dvd_mul_of_dvd_right first 2)

/-- The full integer progression has fixed divisor gcd(U+V,2V). -/
theorem quadratic_fixed (D U V : ℤ) :
    (∀ t : ℤ, D∣change U V t) ↔ D∣(Int.gcd (U+V) (2*V):ℤ) := by
  rw [gcd_iff]
  exact ⟨fun h => ⟨by simpa [change] using h 1,at_two (h 1) (h 2)⟩,
    fun ⟨h₁,h₂⟩ => from_differences h₁ h₂⟩

/-- Exact fixed divisor for the indices 0,...,I, counting both endpoints. -/
def lineContent (U V : ℤ) (I : ℕ) : ℕ :=
  Int.gcd (if 1≤I then U+V else 0) (if 2≤I then 2*V else 0)

theorem finite_line (D U V : ℤ) (I : ℕ) :
    (∀ t : ℕ, t≤I → D∣change U V t) ↔ D∣(lineContent U V I:ℤ) := by
  rw [lineContent,gcd_iff]
  constructor
  · intro all
    constructor
    · split_ifs with h
      · simpa [change] using all 1 h
      · exact dvd_zero _
    · split_ifs with h
      · exact at_two (all 1 (by omega)) (all 2 h)
      · exact dvd_zero _
  · rintro ⟨one,two⟩ t ht
    rcases t with _|t
    · simp [change]
    rcases t with _|t
    · simpa [change,show 1≤I by omega] using one
    · apply from_differences
      · simpa [show 1≤I by omega] using one
      · simpa [show 2≤I by omega] using two

def meshChange (U V W T E i j : ℤ) := change U V i+change W T j+E*i*j

/-- Finite grid fixed divisor. The cross difference vanishes from the
calculation when either coordinate has only one point. -/
def meshContent (U V W T E : ℤ) (I J : ℕ) : ℕ :=
  Int.gcd (lineContent U V I) (Int.gcd (lineContent W T J) (if 1≤I ∧ 1≤J then E else 0))

theorem finite_mesh (D U V W T E : ℤ) (I J : ℕ) :
    (∀ i j : ℕ, i≤I → j≤J → D∣meshChange U V W T E i j) ↔
      D∣(meshContent U V W T E I J:ℤ) := by
  rw [meshContent,gcd_iff,gcd_iff,←finite_line,←finite_line]
  constructor
  · intro all
    have h₁ (i : ℕ) (hi : i≤I) : D∣change U V i := by simpa [meshChange,change] using all i 0 hi (by omega)
    have h₂ (j : ℕ) (hj : j≤J) : D∣change W T j := by simpa [meshChange,change] using all 0 j (by omega) hj
    refine ⟨h₁,h₂,?_⟩
    split_ifs with present
    · have eqn : meshChange U V W T E 1 1-change U V 1-change W T 1=E := by unfold meshChange; ring
      exact eqn ▸ dvd_sub (dvd_sub (all 1 1 present.1 present.2) (h₁ 1 present.1)) (h₂ 1 present.2)
    · exact dvd_zero _
  · rintro ⟨lineX,lineY,mix⟩ i j hi hj
    unfold meshChange
    apply dvd_add (dvd_add (lineX i hi) (lineY j hj))
    by_cases present : 1≤I ∧ 1≤J
    · rw [if_pos present] at mix
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left mix _) _
    · have zero : i=0 ∨ j=0 := by omega
      rcases zero with rfl|rfl <;> simp

/-- At fixed first trace z, the two coefficients are
m*(S*z-2*B*w) and -B*m², with B=ab and S=av+bu. -/
theorem line_expansion (A B S z w m t : ℤ) :
    form A B S z (w+m*t)-form A B S z w=change (m*(S*z-2*B*w)) (-B*m^2) t := by
  unfold form change
  ring

theorem trace_line (D A B S z w m : ℤ) :
    (∀ t : ℤ, D∣form A B S z (w+m*t)-form A B S z w) ↔
      D∣(Int.gcd (m*(S*z-2*B*w)-B*m^2) (-2*B*m^2):ℤ) := by
  simp only [line_expansion,quadratic_fixed]
  ring_nf

theorem finite_trace_line (D A B S z w m : ℤ) (J : ℕ) :
    (∀ t : ℕ, t≤J → D∣form A B S z (w+m*t)-form A B S z w) ↔
      D∣(lineContent (m*(S*z-2*B*w)) (-B*m^2) J:ℤ) := by
  simp only [line_expansion,finite_line]

def traceContent (A B S z w m : ℤ) (I J : ℕ) :=
  meshContent (m*(S*w-2*A*z)) (-A*m^2) (m*(S*z-2*B*w)) (-B*m^2) (m^2*S) I J

theorem mesh_expansion (A B S z w m i j : ℤ) :
    form A B S (z+m*i) (w+m*j)-form A B S z w=
      meshChange (m*(S*w-2*A*z)) (-A*m^2) (m*(S*z-2*B*w)) (-B*m^2) (m^2*S) i j := by
  unfold form meshChange change
  ring

/-- For weighted traces use A=uv, B=ab and S=av+bu. Six evaluations, including
the origin, suffice when both sides have at least three points.
This statement also gives the exact modulus on every smaller rectangle. -/
theorem trace_box (D A B S z w m : ℤ) (I J : ℕ) :
    (∀ i j : ℕ, i≤I → j≤J →
      D∣form A B S (z+m*i) (w+m*j)-form A B S z w) ↔ D∣(traceContent A B S z w m I J:ℤ) := by
  simp only [mesh_expansion,traceContent,finite_mesh]

theorem reject {A B S z w m N : ℤ} {I J : ℕ}
    (miss : ¬(traceContent A B S z w m I J:ℤ)∣N-form A B S z w) :
    ¬∃ i j : ℕ, i≤I ∧ j≤J ∧ form A B S (z+m*i) (w+m*j)=N := by
  rintro ⟨i,j,hi,hj,hit⟩
  exact miss (hit ▸ (trace_box _ A B S z w m I J).mpr (dvd_refl _) i j hi hj)


theorem zero_iff (A B S z w m : ℤ) (I J : ℕ) :
    traceContent A B S z w m I J=0 ↔
      ∀ i j : ℕ, i≤I → j≤J → form A B S (z+m*i) (w+m*j)=form A B S z w := by
  simpa only [zero_dvd_iff,Int.natCast_eq_zero,sub_eq_zero] using
    (trace_box 0 A B S z w m I J).symm

private theorem all_indices (D A B S z w m : ℤ) {I J : ℕ} (wideX : 2≤I) (wideY : 2≤J) :
    (∀ i j : ℤ, D∣form A B S (z+m*i) (w+m*j)-form A B S z w) ↔
      D∣(traceContent A B S z w m I J:ℤ) := by
  constructor
  · intro all
    exact (trace_box ..).mp (fun i j _ _ => all i j)
  · intro content i j
    have oneX : 1≤I := by omega
    have oneY : 1≤J := by omega
    simp only [traceContent,meshContent,lineContent,if_pos oneX,if_pos oneY,if_pos wideX,
      if_pos wideY,if_pos (And.intro oneX oneY),gcd_iff] at content
    rw [mesh_expansion,meshChange]
    exact dvd_add (dvd_add (from_differences content.1.1 content.1.2 i)
      (from_differences content.2.1.1 content.2.1.2 j))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left content.2.2 i) j)

private theorem factor_grid (D m x y : ℤ) :
    (∀ i j : ℤ, D∣(x+m*i)*(y+m*j)-x*y) ↔
      D∣(Int.gcd (m*x) (Int.gcd (m*y) (m*m)):ℤ) := by
  rw [gcd_iff,gcd_iff]
  constructor
  · intro all
    have mx : D∣m*x := by convert all 0 1 using 1; ring
    have my : D∣m*y := by convert all 1 0 using 1; ring
    have mm : D∣m*m := by convert dvd_sub (dvd_sub (all 1 1) mx) my using 1; ring
    exact ⟨mx,my,mm⟩
  · rintro ⟨mx,my,mm⟩ i j
    have eqn : (x+m*i)*(y+m*j)-x*y=(m*x)*j+(m*y)*i+(m*m)*(i*j) := by ring
    exact eqn ▸ dvd_add (dvd_add (dvd_mul_of_dvd_left mx _) (dvd_mul_of_dvd_left my _))
      (dvd_mul_of_dvd_left mm _)

private theorem grid_transform {a b u v : ℤ} (unit : (a*v-b*u)^2=1) (D m x y : ℤ) :
    (∀ i j : ℤ, D∣form (u*v) (a*b) (a*v+b*u) (a*x+b*y+m*i) (u*x+v*y+m*j)-
      form (u*v) (a*b) (a*v+b*u) (a*x+b*y) (u*x+v*y)) ↔
      ∀ r s : ℤ, D∣(x+m*r)*(y+m*s)-x*y := by
  have atPair (c d : ℤ) : form (u*v) (a*b) (a*v+b*u) (a*c+b*d) (u*c+v*d)=c*d := by
    unfold form
    linear_combination (c*d)*unit
  have shifted (r s : ℤ) :
      form (u*v) (a*b) (a*v+b*u) (a*x+b*y+m*(a*r+b*s)) (u*x+v*y+m*(u*r+v*s))
        =(x+m*r)*(y+m*s) := by
    convert atPair (x+m*r) (y+m*s) using 2 <;> ring
  rw [atPair]
  constructor
  · intro all r s
    simpa only [shifted] using all (a*r+b*s) (u*r+v*s)
  · intro all i j
    let r := coordX a b u v i j
    let s := coordY a b u v i j
    obtain ⟨left,right⟩ := inverse unit i j
    have eqn := shifted r s
    change a*r+b*s=i at left
    change u*r+v*s=j at right
    rw [left,right] at eqn
    exact eqn ▸ all r s

/-- On at least a three-by-three integer mesh a unimodular coordinate change
leaves exactly |m| gcd(x,y,m) as the fixed divisor. The base factor coordinates
x,y are obtained by inverting the two base traces. -/
theorem unimodular_content {a b u v : ℤ} (unit : (a*v-b*u)^2=1) (m x y : ℤ)
    {I J : ℕ} (wideX : 2≤I) (wideY : 2≤J) :
    traceContent (u*v) (a*b) (a*v+b*u) (a*x+b*y) (u*x+v*y) m I J =
      m.natAbs * Nat.gcd x.natAbs (Nat.gcd y.natAbs m.natAbs) := by
  let c := traceContent (u*v) (a*b) (a*v+b*u) (a*x+b*y) (u*x+v*y) m I J
  let g := Int.gcd (m*x) (Int.gcd (m*y) (m*m))
  have criterion (d : ℕ) : d∣c ↔ d∣g := by
    rw [←Int.natCast_dvd_natCast,←Int.natCast_dvd_natCast (m:=d) (n:=g)]
    exact ((all_indices _ _ _ _ _ _ _ wideX wideY).symm.trans
      (grid_transform unit d m x y)).trans (factor_grid d m x y)
  have eqn : c=g := Nat.dvd_antisymm ((criterion c).mp (dvd_refl c)) ((criterion g).mpr (dvd_refl g))
  calc
    c = g := eqn
    _ = _ := by simp only [g,Int.gcd,Int.natAbs_natCast,Int.natAbs_mul,Nat.gcd_mul_left]

/-- If the base product is already correct modulo m and is coprime to m,
the full two-dimensional fixed divisor yields exactly the original modulus. -/
theorem coprime_content {a b u v : ℤ} (unit : (a*v-b*u)^2=1) {m x y N : ℤ}
    (agree : m∣N-x*y) (cop : Int.gcd m N=1) {I J : ℕ} (wideX : 2≤I) (wideY : 2≤J) :
    traceContent (u*v) (a*b) (a*v+b*u) (a*x+b*y) (u*x+v*y) m I J=m.natAbs := by
  let d := Nat.gcd x.natAbs (Nat.gcd y.natAbs m.natAbs)
  have dx : (d:ℤ)∣x := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left ..))
  have dm : (d:ℤ)∣m := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
    ((Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..)))
  have dn : (d:ℤ)∣N := by simpa using dvd_add (dm.trans agree) (dvd_mul_of_dvd_left dx y)
  have one : d=1 := Nat.dvd_one.mp (cop ▸ Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd dm dn))
  rw [unimodular_content unit m x y wideX wideY]
  change m.natAbs*d=m.natAbs
  simp [one]

open QuotientStripResidueRectangle

/-- Last nonnegative index in a nonempty lane. Use only after establishing
nonemptiness when the exact support is needed. -/
def lastIndex (m r lo hi : ℤ) : ℕ := ((last m r hi-first m r lo)/m).toNat

/-- A closed interval with at least 3m integers contains the first three
aligned representatives for every residue. -/
theorem three_representatives {m lo hi : ℤ} (mp : 0<m) (wide : 3*m-1≤hi-lo) (r : ℤ) :
    first m r lo∈lane m r lo hi ∧ first m r lo+m∈lane m r lo hi ∧
    first m r lo+2*m∈lane m r lo hi := by
  have rem := Int.emod_lt_of_pos (r-lo) mp
  have pos := Int.emod_nonneg (r-lo) mp.ne'
  have lower : lo≤first m r lo := by unfold first; omega
  have upper : first m r lo+2*m≤hi := by unfold first; omega
  have base := (endpoint_residues m r lo hi).1
  have step (k : ℤ) : first m r lo+k*m ≡ r [ZMOD m] := by
    apply Int.ModEq.trans _ base
    exact Int.modEq_iff_dvd.mpr ⟨-k,by ring⟩
  exact ⟨mem_lane.mpr ⟨lower,by omega,base⟩,
    mem_lane.mpr ⟨by omega,by omega,by simpa using step 1⟩,
    mem_lane.mpr ⟨by omega,upper,step 2⟩⟩

theorem two_steps {m lo hi : ℤ} (mp : 0<m) (wide : 3*m-1≤hi-lo) (r : ℤ) :
    2≤lastIndex m r lo hi := by
  have mem := (three_representatives mp wide r).2.2
  have bound := ((aligned_mem mp).mp mem).2.1
  have count : 2≤(last m r hi-first m r lo)/m := (Int.le_ediv_iff_mul_le mp).mpr (by omega)
  unfold lastIndex
  omega

/-- The uniform interval length is sharp. The residue immediately before
the lower endpoint is the last to acquire its third representative. -/
theorem three_in_every_lane_iff {m lo hi : ℤ} (mp : 0<m) :
    (∀ r : ℤ, 3≤(lane m r lo hi).card) ↔ 3*m-1≤hi-lo := by
  constructor
  · intro all
    have count := all (lo-1)
    rw [lane_card mp] at count
    have neg : (-1:ℤ)%m=m-1 := by
      have eqn : (-1:ℤ) ≡ m-1 [ZMOD m] := Int.modEq_iff_dvd.mpr ⟨1,by ring⟩
      exact eqn.eq.trans (Int.emod_eq_of_lt (by omega) (by omega))
    have start : first m (lo-1) lo=lo+(m-1) := by
      unfold first
      rw [show lo-1-lo=-1 by ring,neg]
    have steps : 2≤(last m (lo-1) hi-first m (lo-1) lo)/m := by omega
    have diff := (Int.le_ediv_iff_mul_le mp).mp steps
    rw [start] at diff
    have tail := Int.emod_nonneg (hi-(lo-1)) mp.ne'
    unfold last at diff
    omega
  · intro wide r
    have bound := two_steps mp wide r
    unfold lastIndex at bound
    rw [lane_card mp]
    omega

/-- The finite content of the complete residue rectangle formed by aligning
the two lower endpoints and indexing both lanes through their upper endpoints. -/
def alignedContent (a b u v m rz rw zl zh wl wh : ℤ) : ℕ :=
  traceContent (u*v) (a*b) (a*v+b*u) (first m rz zl) (first m rw wl) m
    (lastIndex m rz zl zh) (lastIndex m rw wl wh)

/-- Once both original intervals contain 3m consecutive integers, every
factor-residue choice compatible with a target coprime to m passes the
full two-dimensional content test. -/
theorem wide_lanes {a b u v m N x₀ y₀ zl zh wl wh : ℤ} (unit : (a*v-b*u)^2=1)
    (mp : 0<m) (cop : Int.gcd m N=1) (compatible : x₀*y₀ ≡ N [ZMOD m])
    (zwide : 3*m-1≤zh-zl) (wwide : 3*m-1≤wh-wl) :
    let rz := a*x₀+b*y₀
    let rw := u*x₀+v*y₀
    let z := first m rz zl
    let w := first m rw wl
    let g := alignedContent a b u v m rz rw zl zh wl wh
    g=m.natAbs ∧ (g:ℤ)∣N-form (u*v) (a*b) (a*v+b*u) z w := by
  intro rz rw z w g
  let x := coordX a b u v z w
  let y := coordY a b u v z w
  have agree : m∣N-x*y := (inverse_product_residue unit compatible
    (endpoint_residues m rz zl zh).1 (endpoint_residues m rw wl wh).1).dvd
  have size := coprime_content (x:=x) (y:=y) unit agree cop
    (two_steps mp zwide rz) (two_steps mp wwide rw)
  obtain ⟨left,right⟩ := inverse unit z w
  change a*x+b*y=z at left
  change u*x+v*y=w at right
  rw [left,right] at size
  have base : x*y=form (u*v) (a*b) (a*v+b*u) z w := coord_product unit z w
  refine ⟨size,?_⟩
  change (g:ℤ)∣N-form (u*v) (a*b) (a*v+b*u) z w
  rw [show g=m.natAbs from size,←base,Int.natAbs_dvd]
  exact agree

/-- Both endpoints pass the modulo-eight condition. Their product interval
contains the target, but their finite difference rules the entire lane out. -/
theorem false_lane :
    form 1 42 13 111761 17296=74348335 ∧
    form 1 42 13 111761 (17296+8)=74345879 ∧
    (74345879:ℤ)<74346719 ∧ (74346719:ℤ)<74348335 ∧
    ((74346719:ℤ) ≡ 74345879 [ZMOD 8]) ∧ ((74346719:ℤ) ≡ 74348335 [ZMOD 8]) ∧
    traceContent 1 42 13 111761 17296 8 0 1=2456 ∧
    (74346719:ℤ)-74345879=840 ∧ ¬(2456:ℤ)∣840 ∧
    ¬∃ j : ℕ, j≤1 ∧ coordX 7 6 1 1 111761 (17296+8*j)*
      coordY 7 6 1 1 111761 (17296+8*j)=74346719 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,?_⟩
  rintro ⟨j,hj,hit⟩
  have miss := reject (A:=1) (B:=42) (S:=13) (z:=111761) (w:=17296) (m:=8)
    (N:=74346719) (I:=0) (J:=1) (by decide)
  rw [coord_product (by decide : ((7:ℤ)*1-6*1)^2=1)] at hit
  exact miss ⟨0,j,by decide,hj,by simpa using hit⟩

end PrimeFactors.QuotientStripTraceContent
