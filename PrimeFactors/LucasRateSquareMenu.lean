import PrimeFactors.LucasRateSquareTests
import Mathlib.Tactic.NormNum.NatSqrt

/-! A finite square test depending only on the product can certify that a
high density of passing Lucas norms is impossible for this input. -/
namespace PrimeFactors.LucasRateSquareMenu

open LucasNeighborConcentration LucasNeighborRateGap UniformLucasNormCount UniformLucasNormExact
open private width_bounds from PrimeFactors.LucasNeighborRateGap

/-- Every listed integer has failed the ordinary square test. Common
cofactors may be tested repeatedly without affecting the criterion. -/
def Misses (N k : ℕ) : Prop := ∀ u v : ℕ, 0<u → u≤k → u≤v → v≤2*u →
    ¬IsSquare (4*u*v*N+(u+v)^2) ∧ ¬IsSquare (4*u*v*N+(v-u)^2)

private theorem detect {a b h u v : ℕ} (i j : Bool) (uv : u≤v)
    (row : a+i.toNat=h*u) (col : b+j.toNat=h*v) :
    IsSquare (4*u*v*((2*a+1)*(2*b+1))+(u+v)^2) ∨
    IsSquare (4*u*v*((2*a+1)*(2*b+1))+(v-u)^2) := by
  have lin (k : ℕ) (s : Bool) {w : ℕ} (eq : k+s.toNat=h*w) :
      ((2*k+1:ℕ):ℤ)=2*h*w+(if s then -1 else 1) := by
    cases s with
    | false =>
      have cast : (k:ℤ)=(h:ℤ)*w := by exact_mod_cast (show k=h*w by simpa using eq)
      simp only [Bool.false_eq_true,if_false,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
      linear_combination 2*cast
    | true =>
      have cast : (k:ℤ)+1=(h:ℤ)*w := by exact_mod_cast (show k+1=h*w from eq)
      simp only [if_true,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
      linear_combination 2*cast
  have signs (s : Bool) : (if s then (-1:ℤ) else 1)=1 ∨ (if s then (-1:ℤ) else 1)= -1 := by cases s <;> decide
  obtain yes|yes:=LucasRateSquareTests.weighted_square (lin a i row) (lin b j col) (signs i) (signs j)
  · exact Or.inl ⟨_,by simpa only [sq] using yes.symm⟩
  · right
    have e : ((u*(2*b+1)+v*(2*a+1):ℕ):ℤ)^2=4*(u:ℤ)*v*((2*a+1)*(2*b+1))+((v-u:ℕ):ℤ)^2 := by
      push_cast at yes
      push_cast [uv]
      linear_combination yes
    have en : (u*(2*b+1)+v*(2*a+1))^2=4*u*v*((2*a+1)*(2*b+1))+(v-u)^2 := by exact_mod_cast e
    exact ⟨_,by simpa only [sq] using en.symm⟩

private theorem coordinate {a b k : ℕ} (ap : 0<a) (lt : a<b) (band : b+1≤2*a) (i j : Bool)
    (miss : Misses ((2*a+1)*(2*b+1)) k) :
    (k+1)*(cell a b i j-1)≤a := by
  let h:=cell a b i j
  let u:=(a+i.toNat)/h
  let v:=(b+j.toNat)/h
  have hp : 0<h:=Nat.gcd_pos_of_pos_left _ (by omega : 0<a+i.toNat)
  have row : a+i.toNat=h*u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)).symm
  have col : b+j.toNat=h*v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)).symm
  have il : i.toNat≤1 := by cases i <;> decide
  have jl : j.toNat≤1 := by cases j <;> decide
  have up : 0<u := Nat.pos_of_ne_zero (fun eq=>by rw [eq,mul_zero] at row; omega)
  have uv : u≤v := Nat.le_of_mul_le_mul_left (by omega : h*u≤h*v) hp
  have vu : v≤2*u := Nat.le_of_mul_le_mul_left (by calc h*v ≤ 2*(h*u) := by omega
                                                           _ = h*(2*u) := by ring) hp
  have lower : k<u := by
    apply lt_of_not_ge
    intro low
    exact (detect i j uv row col).elim (miss u v up low uv vu).1 (miss u v up low uv vu).2
  have prod : (k+1)*h≤u*h := Nat.mul_le_mul_right h lower
  have e : (k+1)*(h-1)+(k+1)=(k+1)*h := by
    rw [←Nat.mul_succ,show (h-1).succ=h by omega]
  change (k+1)*(h-1)≤a
  rw [Nat.mul_comm u h] at prod
  omega

theorem arithmetic {a b k : ℕ} (ap : 0<a) (lt : a<b) (band : b+1≤2*a)
    (miss : Misses ((2*a+1)*(2*b+1)) k) :
    (k+1)^2*mass a b≤4*a^2 := by
  have one (i j : Bool) : (k+1)^2*(cell a b i j-1)^2≤a^2 := by
    rw [←mul_pow]
    exact Nat.pow_le_pow_left (coordinate ap lt band i j miss) 2
  simp only [mass,Nat.mul_add]
  linarith only [one false false,one false true,one true false,one true true]

/-- The probability inequality only needs the indicated band for the half-neighbors. -/
theorem arithmetic_rate {a b k : ℕ} (ap : 0<a) (order : a<b) (band : b+1≤2*a)
    (kp : 0<k) (miss : Misses ((2*a+1)*(2*b+1)) k) :
    (k+1)^2*mass a b < denominator a b := by
  have below := arithmetic ap order band miss
  by_cases close : b=a+1
  · subst b
    have no := (miss 1 1 (by decide) kp (by decide) (by decide)).1
    exact False.elim (no ⟨4*a+4,by ring⟩)
  have den : 4*a^2<denominator a b := by
    unfold denominator
    have ap : 2*a-1+1=2*a:=Nat.sub_add_cancel (by omega)
    have upper : 2*a+3≤2*b-1:=by omega
    have est := Nat.mul_le_mul_left (2*a-1) upper
    nlinarith only [ap,est,congrArg (·*a) ap,show 0<a by omega]
  exact below.trans_lt den

/-- For a fixed pair of 1024-bit primes, the product-only certificate bounds
the fraction among valid norms for every unit trace. -/
theorem certified (P : ℤ) {p q k : ℕ} (pp : p.Prime) (qp : q.Prime) (lt : p<q)
    (lo : 2^1023≤p) (hi : q<2^1024) (unit : P.natAbs.Coprime (p*q)) (kp : 0<k)
    (miss : Misses (p*q) k) : (k+1)^2*(passing P (p*q)).card<(valid P (p*q)).card := by
  obtain ⟨a,b,rfl,rfl,low,order,band⟩:=width_bounds pp qp lt lo hi
  obtain ⟨pa,va⟩:=counts P (by omega) order pp qp unit
  rw [pa,va]
  exact arithmetic_rate (by omega) order band.le kp miss

private def nonsquare (m : ℕ) : Bool := decide (m.sqrt^2≠m)

private theorem nonsquare_spec (m : ℕ) : nonsquare m=true ↔ ¬IsSquare m := by
  simp only [nonsquare,decide_eq_true_eq]
  apply not_congr
  constructor
  · intro eq
    exact ⟨m.sqrt, by simpa [sq] using eq.symm⟩
  · rintro ⟨w,rfl⟩
    rw [←sq,Nat.sqrt_eq']

/-- Check each row in order, and stop once a square is found. -/
def check (N : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => check N k && (List.range (k+2)).all fun d =>
      let u := k+1
      let v := u+d
      nonsquare (4*u*v*N+(u+v)^2) && nonsquare (4*u*v*N+(v-u)^2)

theorem check_spec (N k : ℕ) : check N k=true ↔ Misses N k := by
  induction k with
  | zero =>
    constructor
    · intro _ u v pos bound
      omega
    · intro _
      rfl
  | succ k ih =>
    simp only [check,Bool.and_eq_true,List.all_eq_true,List.mem_range,nonsquare_spec,ih]
    constructor
    · rintro ⟨past,row⟩ u v up maxU uv vu
      by_cases last : u=k+1
      · subst u
        simpa only [Nat.add_sub_of_le uv] using row (v-(k+1)) (by omega)
      · exact past u v up (by omega) uv vu
    · intro h
      exact ⟨fun u v up uk uv vu=>h u v up (by omega) uv vu,
        fun d bound=>h (k+1) (k+1+d) (by omega) (by omega) (by omega) (by omega)⟩

/-- Count both candidate squares in every row, including duplicate tests. -/
def testBudget : ℕ → ℕ
  | 0 => 0
  | k+1 => testBudget k + 2*(k+2)

theorem budget (k : ℕ) : testBudget k=k*(k+3) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [testBudget,ih];ring

/-- Independent factor-side check and the public scan budget for the example. -/
theorem example_620021 : testBudget 16=304 ∧
    (739:ℕ).Prime ∧ (839:ℕ).Prime ∧ 739*839=620021 ∧
    mass 369 419=85 ∧ denominator 369 419=616869 := by decide +kernel

set_option maxHeartbeats 6000000 in
/-- The scan on the example is certified by checking each floor square root. -/
theorem public_misses_620021 : check 620021 16=true := by
  apply (check_spec ..).mpr
  intro u v up top low high
  interval_cases u <;> interval_cases v <;> constructor <;> apply (nonsquare_spec _).mp <;> norm_num [nonsquare]

end PrimeFactors.LucasRateSquareMenu
