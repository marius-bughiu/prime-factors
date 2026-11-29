import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-! # The support level of a lattice disk in one primitive integer direction

The two rotated coordinates form one arithmetic progression on each fixed
level. The centered representative gives the shortest vector on that level.
For a short normal the outer two possible levels suffice for membership in
the disk. Equality of squared norm is a separate test.

Har-Peled treats the construction of entire discrete convex hulls in
[An output sensitive algorithm for discrete convex hulls](https://sarielhp.org/p/97/dhull/).
-/

namespace PrimeFactors.DiskDirectionalSupport

/-- Squared length of the integer normal. -/
def normSq (u v : ℤ) : ℕ := (u^2+v^2).toNat

/-- Bézout gives a point (A,B) on the unit level. Its transverse
coordinate determines the residue on every level. -/
def phase (u v : ℤ) : ℤ := v*Int.gcdA u v-u*Int.gcdB u v

/-- The nearest residue to zero. At half an even modulus, choose the positive tie. -/
def centered (m : ℕ) (z : ℤ) : ℤ :=
  let r := z%(m:ℤ)
  if 2*r≤m then r else r-m

def transverse (u v k : ℤ) := centered (normSq u v) (phase u v*k)

/-- An integer point in the closed disk with the specified first coordinate
after applying the two linear forms. -/
def HasLevel (D : ℕ) (u v k : ℤ) : Prop :=
  ∃ x y : ℤ, u*x+v*y=k ∧ x^2+y^2≤D

private theorem cast_norm (u v : ℤ) : ((normSq u v:ℕ):ℤ)=u^2+v^2 :=
  Int.toNat_of_nonneg (by positivity)

private theorem bezout {u v : ℤ} (prim : Int.gcd u v=1) :
    u*Int.gcdA u v+v*Int.gcdB u v=1 := by
  rw [←Int.gcd_eq_gcd_ab,prim,Int.natCast_one]

private theorem positive {u v : ℤ} (prim : Int.gcd u v=1) : 0<normSq u v := by
  have h := bezout prim
  by_contra! no
  have z : normSq u v=0 := by omega
  have sq := cast_norm u v
  rw [z, Nat.cast_zero] at sq
  have uv : u=0 ∧ v=0 := by
    constructor <;> by_contra! ne
    · nlinarith only [sq,sq_nonneg v,sq_pos_of_ne_zero ne]
    · nlinarith only [sq,sq_nonneg u,sq_pos_of_ne_zero ne]
  simp [uv.1,uv.2] at h

private theorem center_spec {m : ℕ} (pos : 0<m) (z : ℤ) :
    centered m z ≡ z [ZMOD (m:ℤ)] ∧ 2*|centered m z|≤m := by
  have mp : (0:ℤ)<m := by exact_mod_cast pos
  have nn := Int.emod_nonneg z mp.ne'
  have lt := Int.emod_lt_of_pos z mp
  simp only [centered]
  split_ifs with half
  · exact ⟨Int.mod_modEq ..,by rw [abs_of_nonneg nn]; exact half⟩
  · constructor
    · exact (Int.modEq_iff_dvd.mpr ⟨1,by ring⟩ : z%(m:ℤ)-m ≡ z%(m:ℤ) [ZMOD (m:ℤ)]).trans
        (Int.mod_modEq ..)
    · rw [abs_of_nonpos (by omega)]
      omega

private theorem absolute_min {m c j : ℤ} (mp : 0<m) (bound : 2*|c|≤m) (same : c≡j [ZMOD m]) :
    |c| ≤ |j| := by
  obtain ⟨t,eq⟩ := Int.modEq_iff_dvd.mp same
  rcases lt_trichotomy t 0 with neg | zero | pos
  · have mul := mul_le_mul_of_nonneg_left (by omega : t≤ -1) mp.le
    have : |c|≤ -j := by linarith only [bound,le_abs_self c,mul,eq]
    exact this.trans (neg_le_abs j)
  · rw [zero,mul_zero] at eq
    have : c=j := by omega
    rw [this]
  · have mul := mul_le_mul_of_nonneg_left (by omega : 1≤t) mp.le
    have : |c|≤j := by linarith only [bound,neg_le_abs c,mul,eq]
    exact this.trans (le_abs_self j)

/-- The first and transverse coordinates determine membership in the rotated
integer lattice. The transverse values on level k differ by multiples of m. -/
theorem lattice_iff {u v : ℤ} (prim : Int.gcd u v=1) (k j : ℤ) :
    (∃ x y : ℤ, u*x+v*y=k ∧ v*x-u*y=j) ↔ j ≡ phase u v*k [ZMOD (normSq u v:ℤ)] := by
  have bez := bezout prim
  rw [cast_norm]
  constructor
  · rintro ⟨x,y,rfl,rfl⟩
    apply Int.modEq_iff_dvd.mpr
    refine ⟨Int.gcdA u v*y-Int.gcdB u v*x,?_⟩
    unfold phase
    linear_combination (v*x-u*y)*bez
  · intro h
    obtain ⟨t,eq⟩ := Int.modEq_iff_dvd.mp h.symm
    refine ⟨Int.gcdA u v*k+v*t,Int.gcdB u v*k-u*t,?_,?_⟩
    · linear_combination k*bez
    · unfold phase at eq
      linear_combination -eq

private theorem rotation (u v x y : ℤ) :
    (u*x+v*y)^2+(v*x-u*y)^2=(normSq u v:ℤ)*(x^2+y^2) := by rw [cast_norm]; ring

/-- The disk intersects a level exactly when the nearest transverse
representative fits its remaining squared-radius budget. -/
theorem level_test {u v : ℤ} (prim : Int.gcd u v=1) (D : ℕ) (k : ℤ) :
    HasLevel D u v k ↔ k^2+(transverse u v k)^2 ≤ (normSq u v:ℤ)*D := by
  let m := normSq u v
  let c := transverse u v k
  have mp := positive prim
  have mpi : (0:ℤ)<m := by exact_mod_cast mp
  obtain ⟨cls,half⟩ := center_spec mp (phase u v*k)
  constructor
  · rintro ⟨x,y,eq,inDisk⟩
    let j := v*x-u*y
    have residue := (lattice_iff prim k j).mp ⟨x,y,eq,rfl⟩
    have minimal : |c|≤|j| := absolute_min mpi half (cls.trans residue.symm)
    have squares := sq_le_sq.mpr minimal
    have rot := rotation u v x y
    rw [eq] at rot
    change k^2+c^2 ≤ (m:ℤ)*D
    change k^2+j^2 = (m:ℤ)*(x^2+y^2) at rot
    linarith only [rot,squares,mul_le_mul_of_nonneg_left inDisk mpi.le]
  · intro enough
    obtain ⟨x,y,eq,ej⟩ := (lattice_iff prim k c).mpr cls
    refine ⟨x,y,eq,(mul_le_mul_left mpi).mp ?_⟩
    have rot := rotation u v x y
    rw [eq,ej] at rot
    exact rot ▸ enough

/-- An exact shell point requires equality at one transverse translate. -/
theorem shell_test {u v : ℤ} (prim : Int.gcd u v=1) (D : ℕ) (k : ℤ) :
    (∃ x y : ℤ, u*x+v*y=k ∧ x^2+y^2=D) ↔
      ∃ t : ℤ, k^2+(transverse u v k+(normSq u v:ℤ)*t)^2=(normSq u v:ℤ)*D := by
  let m := normSq u v
  let c := transverse u v k
  obtain ⟨cls,_⟩ := center_spec (positive prim) (phase u v*k)
  constructor
  · rintro ⟨x,y,eq,shell⟩
    have h := (lattice_iff prim k (v*x-u*y)).mp ⟨x,y,eq,rfl⟩
    obtain ⟨t,et⟩ := Int.modEq_iff_dvd.mp (cls.trans h.symm)
    have ej : v*x-u*y=c+(m:ℤ)*t := by change v*x-u*y-c=(m:ℤ)*t at et; omega
    have hs := rotation u v x y
    rw [eq,ej,shell] at hs
    exact ⟨t,hs⟩
  · rintro ⟨t,ht⟩
    have residue : c+(m:ℤ)*t ≡ c [ZMOD (m:ℤ)] := Int.modEq_iff_dvd.mpr ⟨-t,by ring⟩
    obtain ⟨x,y,eq,ej⟩ := (lattice_iff prim k _).mpr (residue.trans cls)
    have hs := rotation u v x y
    rw [eq,ej] at hs
    have mpi : (0:ℤ)<m := by exact_mod_cast positive prim
    exact ⟨x,y,eq,mul_left_cancel₀ mpi.ne' (hs.symm.trans ht)⟩

/-- Continuous upper bound rounded down to the next integer support level. -/
def outer (D : ℕ) (u v : ℤ) : ℕ := (normSq u v * D).sqrt

/-- The outer level if feasible, otherwise its predecessor. -/
def support (D : ℕ) (u v : ℤ) : ℤ :=
  let h : ℤ := outer D u v
  if h^2+(transverse u v h)^2 ≤ (normSq u v:ℤ)*D then h else h-1

private theorem outer_lower (D : ℕ) (u v : ℤ) :
    (outer D u v:ℤ)^2 ≤ (normSq u v:ℤ)*D := by
  exact_mod_cast Nat.sqrt_le' (normSq u v * D)

private theorem outer_upper (D : ℕ) (u v : ℤ) :
    (normSq u v:ℤ)*D < ((outer D u v:ℤ)+1)^2 := by
  exact_mod_cast Nat.lt_succ_sqrt' (normSq u v * D)

theorem level_le_outer {u v : ℤ} (prim : Int.gcd u v=1) {D : ℕ} {k : ℤ}
    (hit : HasLevel D u v k) : k ≤ outer D u v := by
  have enough := (level_test prim D k).mp hit
  by_contra! above
  have next : (outer D u v:ℤ)+1≤k := by omega
  have sq := (sq_le_sq₀ (by positivity : (0:ℤ)≤(outer D u v:ℤ)+1)
    ((by positivity : (0:ℤ)≤(outer D u v:ℤ)+1).trans next)).mpr next
  linarith only [sq,outer_upper D u v,enough,sq_nonneg (transverse u v k)]

/-- The centered transverse residue costs at most m²/4 at the preceding level. -/
theorem predecessor_mem {u v : ℤ} (prim : Int.gcd u v=1) {D : ℕ}
    (short : (normSq u v:ℤ)^2 ≤ 4*(2*(outer D u v:ℤ)-1)) :
    HasLevel D u v ((outer D u v:ℤ)-1) := by
  let k := (outer D u v:ℤ)-1
  let c := transverse u v k
  have half : 2*|c|≤(normSq u v:ℤ) :=
    (center_spec (positive prim) (phase u v*k)).2
  have sq := (sq_le_sq₀ (by positivity : (0:ℤ)≤2*|c|) (by positivity : (0:ℤ)≤normSq u v)).mpr half
  rw [mul_pow,sq_abs] at sq
  apply (level_test prim D k).mpr
  change ((outer D u v:ℤ)-1)^2+c^2≤_
  nlinarith only [sq,short,outer_lower D u v]

/-- Exact directional maximum on the entire closed lattice disk for short normals. -/
theorem maximum {u v : ℤ} (prim : Int.gcd u v=1) {D : ℕ}
    (short : (normSq u v:ℤ)^2 ≤ 4*(2*(outer D u v:ℤ)-1)) :
    HasLevel D u v (support D u v) ∧
      ∀ k, HasLevel D u v k → k ≤ support D u v := by
  simp only [support]
  split_ifs with top
  · exact ⟨(level_test prim D _).mpr top,fun _ hk => level_le_outer prim hk⟩
  · refine ⟨predecessor_mem prim short,fun k hk => ?_⟩
    have upper := level_le_outer prim hk
    have ne : k≠(outer D u v:ℤ) := by
      rintro rfl
      exact top ((level_test prim D _).mp hk)
    omega

/-- An input-scale sufficient condition expressed directly in the disk cutoff. -/
theorem short_of_cube {D : ℕ} {u v : ℤ} (radius : 5≤outer D u v)
    (cube : (normSq u v)^3≤32*D) :
    (normSq u v:ℤ)^2 ≤ 4*(2*(outer D u v:ℤ)-1) := by
  let m : ℤ := normSq u v
  let h : ℤ := outer D u v
  have cm : m^3≤32*(D:ℤ) := by dsimp [m]; exact_mod_cast cube
  have hp : 5≤h := by dsimp [h]; exact_mod_cast radius
  have mn : 0≤m := by dsimp [m]; positivity
  have hn : 0≤h := by omega
  have prod := mul_le_mul_of_nonneg_right cm mn
  have hs := mul_le_mul_of_nonneg_right hp hn
  have high : m*(D:ℤ)<(h+1)^2 := outer_upper D u v
  have diff : 32*(h+1)^2≤(8*h-4)^2 := by nlinarith only [hs,hp]
  have sq : (m^2)^2≤(8*h-4)^2 := by nlinarith only [diff,prod,high]
  have several := (sq_le_sq₀ (sq_nonneg m) (by omega : 0≤8*h-4)).mp sq
  change m^2 ≤ 4*(2*h-1)
  omega

/-- For cutoffs of at least 2^2047, all primitive normals with squared length
at most 2^684 have the two-level guarantee. -/
theorem maximum_large {u v : ℤ} (prim : Int.gcd u v=1) {D : ℕ} (big : 2^2047≤D)
    (small : normSq u v≤2^684) :
    HasLevel D u v (support D u v) ∧ ∀ k, HasLevel D u v k → k≤support D u v := by
  apply maximum prim
  apply short_of_cube
  · apply Nat.le_sqrt'.mpr
    have dp : 5^2≤D := (by decide +kernel : (5:ℕ)^2≤2^2047).trans big
    exact dp.trans (Nat.le_mul_of_pos_left D (positive prim))
  · exact (Nat.pow_le_pow_left small 3).trans
      ((by decide +kernel : ((2:ℕ)^684)^3≤32*2^2047).trans (Nat.mul_le_mul_left 32 big))

/-- The outer level can be empty. Here the maximum 14 is attained at (4,2). -/
theorem predecessor_example : outer 23 3 1 = 15 ∧ support 23 3 1 = 14 ∧
    HasLevel 23 3 1 14 := by
  have h : outer 23 3 1=15 := by decide +kernel
  have impossible : ¬HasLevel 23 3 1 15 := by
    rintro ⟨x,y,level,inside⟩
    have val : y=15-3*x := by omega
    rw [val] at inside
    change x^2+(15-3*x)^2≤(23:ℤ) at inside
    have gap : 0≤(x-4)*(x-5) := by
      by_cases below : x≤4
      · apply mul_nonneg_of_nonpos_of_nonpos <;> omega
      · apply mul_nonneg <;> omega
    nlinarith only [inside,gap]
  have failure := mt (level_test (by decide : Int.gcd 3 1=1) 23 15).mpr impossible
  refine ⟨h,?_,4,2,by decide,by decide⟩
  unfold support
  rw [h]
  exact if_neg failure

/-- At the same direction the outermost level can also be attained. -/
theorem outer_example : outer 27 3 1 = 16 ∧ support 27 3 1 = 16 ∧
    HasLevel 27 3 1 16 := by
  have h : outer 27 3 1=16 := by decide +kernel
  have hit : HasLevel 27 3 1 16 := ⟨5,1,by decide,by decide⟩
  have fits := (level_test (by decide : Int.gcd 3 1=1) 27 16).mp hit
  refine ⟨h,?_,hit⟩
  unfold support
  rw [h]
  exact if_pos fits

/-- The disk attaining the preceding example at cutoff 23 has an empty exact shell. -/
theorem empty_shell_example : ¬∃ x y : ℤ, x^2+y^2=23 := by
  rintro ⟨x,y,sq⟩
  have parity : ∀ a b : ZMod 4, a^2+b^2≠3 := by decide +kernel
  apply parity x y
  have modEq := congrArg (fun t : ℤ => (t:ZMod 4)) sq
  push_cast at modEq
  convert modEq using 1

end PrimeFactors.DiskDirectionalSupport
