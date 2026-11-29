import Mathlib.Tactic

/-! # Three moments of a signed affine floor sequence

For j=0,…,n−1 the Euclidean step strips the affine quotient, then exchanges
the two coordinates below the reduced floor graph. The transpose records the
first row reaching each positive height. All endpoints and moments are exact.
-/

namespace PrimeFactors.ReciprocalFloorMoments
open Finset

@[ext] structure Moments where
  total : ℤ
  weighted : ℤ
  squares : ℤ
  deriving Repr

noncomputable def moments (n : ℕ) (f : ℕ → ℤ) : Moments :=
  ⟨∑ j ∈ range n, f j, ∑ j ∈ range n, j*f j, ∑ j ∈ range n, (f j)^2⟩

noncomputable def floors (n : ℕ) (a b : ℤ) (m : ℕ) : Moments :=
  moments n (fun j => (a*j+b)/m)

def linearSum (n : ℕ) : ℤ := (n:ℤ)*(n-1)/2
def squareSum (n : ℕ) : ℤ := (n:ℤ)*(n-1)*(2*n-1)/6

private theorem twice_linear (n : ℕ) : 2*(∑ j ∈ range n, (j:ℤ)) = (n:ℤ)*(n-1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ]; push_cast; linarith only [ih]

private theorem six_square (n : ℕ) : 6*(∑ j ∈ range n, (j:ℤ)^2) = (n:ℤ)*(n-1)*(2*n-1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ]; push_cast; linarith only [ih]

theorem linear_eq (n : ℕ) : (∑ j ∈ range n, (j:ℤ)) = linearSum n :=
  (Int.ediv_eq_of_eq_mul_right (by decide : (2:ℤ)≠0) (twice_linear n).symm).symm

theorem square_eq (n : ℕ) : (∑ j ∈ range n, (j:ℤ)^2) = squareSum n :=
  (Int.ediv_eq_of_eq_mul_right (by decide : (6:ℤ)≠0) (six_square n).symm).symm

private theorem sum_odd (y : ℕ) : (∑ k ∈ range y, (2*(k:ℤ)+1)) = (y:ℤ)^2 := by
  rw [sum_add_distrib, ←mul_sum, twice_linear, sum_const, card_range, nsmul_eq_mul]
  ring

/-- Restoring a removed affine function A j+B requires the three input
moments and closed sums of j and j² only. -/
def restore (n : ℕ) (A B : ℤ) (g : Moments) : Moments :=
  ⟨g.total + A*linearSum n + B*n,
    g.weighted + A*squareSum n + B*linearSum n,
    g.squares + A^2*squareSum n + B^2*n + 2*A*B*linearSum n +
      2*A*g.weighted + 2*B*g.total⟩

theorem affine (n : ℕ) (A B : ℤ) (g : ℕ → ℤ) :
    moments n (fun j => g j+A*j+B) = restore n A B (moments n g) := by
  have w (j : ℕ) : (j:ℤ)*(g j + A*j + B) = j*g j+A*(j:ℤ)^2+B*j := by ring
  have sqr (j : ℕ) : (g j + A*j + B)^2 =
      (g j)^2 + A^2*(j:ℤ)^2+B^2+2*A*B*j+2*A*(j*g j)+2*B*g j := by ring
  ext <;> simp only [moments,restore,w,sqr,sum_add_distrib,←mul_sum,linear_eq,square_eq,
    sum_const,card_range,nsmul_eq_mul] <;> ring

/-- An arbitrary array of row heights bounded by Y can be summed in the
transposed order when h k is the first row reaching level k+1. -/
theorem layer_sum {n Y : ℕ} (y h : ℕ → ℕ) (bound : ∀ j<n, y j ≤ Y)
    (cut : ∀ j<n, ∀ k<Y, k<y j ↔ h k ≤ j) (W : ℕ → ℕ → ℤ) :
    (∑ j ∈ range n, ∑ k ∈ range (y j), W j k) =
      ∑ k ∈ range Y, ∑ j ∈ Ico (h k) n, W j k := by
  calc
    _ = ∑ j ∈ range n, ∑ k ∈ range Y, if k<y j then W j k else 0 := by
      apply sum_congr rfl
      intro j hj
      rw [←sum_filter]
      congr 1
      ext k
      simp only [mem_filter,mem_range]
      have top := bound j (mem_range.mp hj)
      omega
    _ = ∑ k ∈ range Y, ∑ j ∈ range n, if k<y j then W j k else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      rw [←sum_filter]
      congr 1
      ext j
      simp only [mem_filter,mem_range,mem_Ico]
      constructor
      · rintro ⟨jn, ky⟩; exact ⟨(cut j jn k (mem_range.mp hk)).mp ky, jn⟩
      · rintro ⟨hj,jn⟩; exact ⟨jn,(cut j jn k (mem_range.mp hk)).mpr hj⟩

/-- From the three moments of h obtain the three moments of the original
rows. The numerator of the halved term is always even for genuine heights. -/
def transpose (n Y : ℕ) (H : Moments) : Moments :=
  ⟨(n:ℤ)*Y-H.total, (Y:ℤ)*linearSum n - (H.squares-H.total)/2,
    (n:ℤ)*Y^2 - 2*H.weighted-H.total⟩

theorem transpose_moments {n Y : ℕ} (y h : ℕ → ℕ) (bound : ∀ j<n, y j ≤ Y)
    (cap : ∀ k<Y, h k ≤ n) (cut : ∀ j<n, ∀ k<Y, k<y j ↔ h k ≤ j) :
    moments n (fun j => (y j:ℤ)) = transpose n Y (moments Y (fun k => (h k:ℤ))) := by
  have width (k : ℕ) (hk : k<Y) : ((n-h k:ℕ):ℤ) = (n:ℤ) - h k := Int.ofNat_sub (cap k hk)
  have size := layer_sum y h bound cut (fun _ _ => 1)
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one,Nat.card_Ico] at size
  have sizeR : (∑ k ∈ range Y, ((n-h k:ℕ):ℤ)) = (Y:ℤ)*n - ∑ k ∈ range Y, (h k:ℤ) := by
    rw [sum_congr rfl (fun k hk => width k (mem_range.mp hk)),sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  have lin := layer_sum y h bound cut (fun j _ => 2*(j:ℤ))
  have cell (k : ℕ) (hk : k∈range Y) : (∑ j ∈ Ico (h k) n, 2*(j:ℤ)) =
      2*linearSum n - (h k:ℤ)^2 + h k := by
    rw [sum_Ico_eq_sub _ (cap k (mem_range.mp hk)),←mul_sum,←mul_sum,linear_eq,twice_linear]
    ring
  rw [sum_congr rfl cell,sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at lin
  have rowLin (j : ℕ) : (∑ _k ∈ range (y j), 2*(j:ℤ)) = 2*((j:ℤ)*y j) := by simp; ring
  rw [sum_congr rfl (fun j _ => rowLin j),←mul_sum] at lin
  have sq := layer_sum y h bound cut (fun _ k => 2*(k:ℤ)+1)
  simp_rw [sum_odd] at sq
  have cellSq (k : ℕ) (hk : k∈range Y) :
      (∑ _j ∈ Ico (h k) n, (2*(k:ℤ)+1)) =
        (n:ℤ)*(2*(k:ℤ)+1) - 2*((k:ℤ)*(h k:ℤ)) - (h k:ℤ) := by
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico,width k (mem_range.mp hk)]
    ring
  rw [sum_congr rfl cellSq,sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,sum_odd] at sq
  rw [show (Y:ℤ)*(2*linearSum n)=2*((Y:ℤ)*linearSum n) by ring] at lin
  exact Moments.ext (size.trans (by rw [sizeR]; dsimp only [transpose,moments]; ring)) (by
    dsimp only [moments,transpose]
    omega) sq

/-- Last attained nonnegative height of the residual series on [0,n). -/
def height (n a b m : ℕ) := (a*(n-1)+b)/m

/-- Numerator offset of the reciprocal threshold floor. -/
def intercept (m b a : ℕ) := (m-b)+(a-1)

theorem threshold {a b m : ℕ} (ap : 0<a) (mp : 0<m) (br : b<m) (j k : ℕ) :
    k < (a*j+b)/m ↔ (m*k+intercept m b a)/a ≤ j := by
  calc
    _ ↔ (k+1)*m ≤ a*j+b := Nat.succ_le_iff.symm.trans (Nat.le_div_iff_mul_le mp)
    _ ↔ m*k+intercept m b a < (j+1)*a := by
      rw [Nat.succ_mul,Nat.succ_mul,Nat.mul_comm k m,Nat.mul_comm j a]
      unfold intercept
      omega
    _ ↔ _ := (Nat.div_lt_iff_lt_mul ap).symm.trans Nat.lt_succ_iff

theorem reduced {a b m : ℕ} (ap : 0<a) (mp : 0<m) (br : b<m) (n : ℕ) :
    floors n a b m = transpose n (height n a b m)
      (floors (height n a b m) m (intercept m b a) a) := by
  let y (j : ℕ) := (a*j+b)/m
  let h (k : ℕ) := (m*k+intercept m b a)/a
  let Y := height n a b m
  have bound (j : ℕ) (jn : j<n) : y j ≤ Y := by
    apply Nat.div_le_div_right
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega : j≤n-1)) _
  have cap (k : ℕ) (ky : k<Y) : h k ≤ n :=
    ((threshold ap mp br (n-1) k).mp ky).trans (Nat.sub_le ..)
  have transposeEq := transpose_moments y h bound cap
    (fun j _ k _ => threshold ap mp br j k)
  simpa only [y,h,Y,Int.natCast_ediv,Nat.cast_add,Nat.cast_mul,floors] using transposeEq

private theorem quotient_split {m : ℕ} (mp : 0<m) (a b : ℤ) (j : ℕ) :
    (a*j+b)/m = (a%m*j+b%m)/m+(a/m)*j+b/m := by
  have A := congrArg (fun x : ℤ => x*j) (Int.ediv_add_emod a m)
  have B := Int.ediv_add_emod b m
  have split : a*j+b = (a%m*j+b%m) + ((a/m)*j+b/m)*m := by
    dsimp only at A
    linarith only [A,B]
  rw [split,Int.add_mul_ediv_right _ _ (by exact_mod_cast mp.ne')]
  ring

/-- Strip the signed affine quotient using Euclidean division with a positive
denominator. This works for negative slopes and negative intercepts. -/
theorem reduce_signed {m : ℕ} (mp : 0<m) (n : ℕ) (a b : ℤ) :
    floors n a b m = restore n (a/m) (b/m) (floors n (a%m) (b%m) m) := by
  unfold floors
  simp_rw [quotient_split mp a b]
  exact affine ..

private theorem below_zero {a b m : ℕ} (height0 : height n a b m = 0) :
    floors n a b m = ⟨0,0,0⟩ := by
  have rows (j : ℕ) (hj : j∈range n) : ((a:ℤ)*j+b)/m = 0 := by
    have small : (a*j+b)/m ≤ height n a b m :=
      Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left a (by have := mem_range.mp hj; omega)) _)
    have eq : (a*j+b)/m = 0 := Nat.eq_zero_of_le_zero (small.trans_eq height0)
    exact_mod_cast eq
  ext <;> simp only [floors,moments] <;> apply sum_eq_zero <;> intro j hj <;> simp [rows j hj]

/-- The same Euclidean traversal computes moments and measures recursive depth.
The callbacks restore the affine part and transpose across a positive height. -/
private def traverse {α : Type} (zero : α) (aff : ℕ → ℤ → ℤ → α → α)
    (trans : ℕ → ℕ → α → α) (n : ℕ) (a b : ℤ) (m : ℕ) : α :=
  if _mp : 0<m then
    let r := (a%m).toNat
    let s := (b%m).toNat
    let Y := height n r s m
    let rest := if Y=0 then zero else
      trans n Y (traverse zero aff trans Y m (intercept m s r) r)
    aff n (a/m) (b/m) rest
  else zero
termination_by m
decreasing_by
  exact (Int.toNat_lt (Int.emod_nonneg _ (by exact_mod_cast _mp.ne'))).mpr
    (Int.emod_lt_of_pos _ (by exact_mod_cast _mp))

/-- All three signed floor moments, obtained by Euclidean denominator exchange. -/
def evaluate := traverse (⟨0,0,0⟩ : Moments) restore transpose

/-- Expose one call for certificate replay with numerical arguments. -/
theorem evaluate_step (n : ℕ) (a b : ℤ) {m : ℕ} (mp : 0<m) :
    evaluate n a b m =
      let r := (a%m).toNat
      let s := (b%m).toNat
      let Y := height n r s m
      restore n (a/m) (b/m) (if Y=0 then ⟨0,0,0⟩ else
        transpose n Y (evaluate Y m (intercept m s r) r)) := by
  unfold evaluate
  rw [traverse, dif_pos mp]

theorem evaluate_correct (n : ℕ) (a b : ℤ) (m : ℕ) : evaluate n a b m = floors n a b m := by
  induction m using Nat.strong_induction_on generalizing n a b with
  | h m ih =>
    rw [evaluate,traverse]
    by_cases mp : 0<m
    · rw [dif_pos mp, reduce_signed mp n a b]
      let a₀ := (a%m).toNat
      let b₀ := (b%m).toNat
      have mz : (m:ℤ)≠0 := by exact_mod_cast mp.ne'
      have ma : (0:ℤ)<m := by exact_mod_cast mp
      have ca : (a₀:ℤ)=a%m := Int.toNat_of_nonneg (Int.emod_nonneg _ mz)
      have cb : (b₀:ℤ)=b%m := Int.toNat_of_nonneg (Int.emod_nonneg _ mz)
      have ar : a₀<m := (Int.toNat_lt (Int.emod_nonneg _ mz)).mpr (Int.emod_lt_of_pos _ ma)
      have br : b₀<m := (Int.toNat_lt (Int.emod_nonneg _ mz)).mpr (Int.emod_lt_of_pos _ ma)
      apply congrArg (restore n (a/m) (b/m))
      change (if height n a₀ b₀ m = 0 then _ else _) = floors n (a%m) (b%m) m
      rw [←ca,←cb]
      split_ifs with zero
      · exact (below_zero zero).symm
      · have ap : 0<a₀ := by
          by_contra! bad
          have z := Nat.eq_zero_of_le_zero bad
          exact zero (by simp [height,z,Nat.div_eq_of_lt br])
        simp only [Int.toNat_natCast]
        change transpose n _ (evaluate _ _ _ _) = _
        rw [ih a₀ ar,←reduced ap mp br n]
    · rw [dif_neg mp]
      have z := Nat.eq_zero_of_not_pos mp
      subst m
      simp only [lt_irrefl,dif_neg,floors,moments,Int.natCast_zero,Int.ediv_zero,mul_zero,
        zero_pow (by decide : 2≠0),sum_const_zero]


/-- Independent of the length and intercept, two exchanges take the denominator
below half its former value. -/
theorem two_steps {m r : ℕ} (rp : 0<r) (lt : r<m) : 2*(m%r)<m := by
  by_cases small : 2*r≤m
  · have := Nat.mod_lt m rp
    omega
  · rw [Nat.mod_eq_sub_mod lt.le, Nat.mod_eq_of_lt (by omega : m-r<r)]
    omega

/-- Number of calls in the Euclidean chain with no early height-0 stop. -/
def euclidLevels (m r : ℕ) : ℕ :=
  if z : r=0 then 1 else 1+euclidLevels r (m%r)
termination_by r
decreasing_by exact Nat.mod_lt m (Nat.pos_of_ne_zero z)

theorem euclidLevels_bits (bits : ℕ) {m r : ℕ}
    (width : m<2^bits) (lt : r<m) : euclidLevels m r ≤ 2*bits+1 := by
  induction bits generalizing m r with
  | zero => norm_num at width; omega
  | succ k ih =>
    by_cases z : r=0
    · rw [euclidLevels, dif_pos z]; omega
    · have half := two_steps (Nat.pos_of_ne_zero z) lt
      rw [pow_succ] at width
      have fit : m%r<2^k := by omega
      by_cases done_ : m%r=0
      · rw [euclidLevels, dif_neg z, euclidLevels, dif_pos done_]; omega
      · have next := ih fit (Nat.mod_lt r (Nat.pos_of_ne_zero done_))
        rw [euclidLevels, dif_neg z, euclidLevels, dif_neg done_]
        omega

/-- The exact number of invocations of the moment evaluator's traversal. One
initial call is made and each transposition makes one additional call. -/
def levels := traverse (1 : ℕ) (fun _ _ _ t => t) (fun _ _ t => 1+t)

theorem levels_le_euclid (n : ℕ) (a b : ℤ) {m : ℕ} (mp : 0<m) :
    levels n a b m ≤ euclidLevels m (a%m).toNat := by
  induction m using Nat.strong_induction_on generalizing n a b with
  | h m ih =>
    rw [levels, traverse, dif_pos mp]
    let r := (a%m).toNat
    let s := (b%m).toNat
    let Y := height n r s m
    have res (t : ℤ) : (t%m).toNat<m :=
      (Int.toNat_lt (Int.emod_nonneg _ (by exact_mod_cast mp.ne'))).mpr
        (Int.emod_lt_of_pos _ (by exact_mod_cast mp))
    change (if Y=0 then 1 else 1+levels Y m (intercept m s r) r) ≤ euclidLevels m r
    by_cases y0 : Y=0
    · rw [if_pos y0, euclidLevels]
      split <;> omega
    · have rp : 0<r := by
        by_contra! hn
        have zero : r=0 := by omega
        exact y0 (by simp only [Y,height,zero,zero_mul,zero_add]; exact Nat.div_eq_of_lt (res b))
      have next := ih r (res a) Y m (intercept m s r) rp
      rw [←Int.natCast_emod, Int.toNat_natCast] at next
      rw [if_neg y0, euclidLevels, dif_neg rp.ne']
      omega

/-- A denominator with at most `bits` binary digits uses at most
`2*bits+1` calls even for arbitrary signed slopes and intercepts. -/
theorem levels_bits (n : ℕ) (a b : ℤ) {m bits : ℕ} (width : m<2^bits) :
    levels n a b m ≤ 2*bits+1 := by
  by_cases mp : 0<m
  · exact (levels_le_euclid n a b mp).trans (euclidLevels_bits bits width
      ((Int.toNat_lt (Int.emod_nonneg _ (by exact_mod_cast mp.ne'))).mpr
        (Int.emod_lt_of_pos _ (by exact_mod_cast mp))))
  · rw [levels, traverse, dif_neg mp]
    omega

theorem levels_log (n : ℕ) (a b : ℤ) (m : ℕ) :
    levels n a b m ≤ 2*Nat.log 2 m+3 := by
  have bound := levels_bits n a b (Nat.lt_pow_succ_log_self (by decide : 1<2) m)
  omega

/-- Twice the folded row with first coordinate x, diagonal included and
off-diagonal partners x+1 through q. Used when x ≤ q. -/
def twiceRow (x q : ℤ) : ℤ := 2*x + 4*x*(q-x) + (q-x)*(q-x+1)

/-- Doubled mass of a consecutive block from its three moments. -/
def blockMass (left n : ℕ) (s : Moments) : ℤ :=
  2*((left:ℤ)*s.total+s.weighted) + s.squares + s.total -
    3*((n:ℤ)*left^2+2*(left:ℤ)*linearSum n+squareSum n) + (n:ℤ)*left+linearSum n

theorem folded_mass (left n : ℕ) (f : ℕ → ℤ) :
    (∑ j ∈ range n, twiceRow ((left:ℤ)+j) (f j)) = blockMass left n (moments n f) := by
  have expand (j : ℕ) : twiceRow ((left:ℤ)+j) (f j) =
      2*(left:ℤ)*f j+2*((j:ℤ)*f j)+(f j)^2+f j-
        (3*(left:ℤ)^2+6*(left:ℤ)*j+3*(j:ℤ)^2) + left + j := by unfold twiceRow; ring
  simp only [expand,blockMass,moments,sum_add_distrib,sum_sub_distrib,←mul_sum,
    sum_const,card_range,nsmul_eq_mul,linear_eq,square_eq]
  ring

theorem folded_evaluation (left n : ℕ) (a b : ℤ) (m : ℕ) :
    blockMass left n (evaluate n a b m) =
      ∑ j ∈ range n, twiceRow ((left:ℤ)+j) ((a*j+b)/m) := by
  rw [evaluate_correct]
  exact (folded_mass ..).symm

/-- Signed quotient and nontrivial transposition checks, including negative
floor values where truncating toward zero would change all three moments. -/
theorem examples : evaluate 5 (-3) 4 5 = ⟨-4,-13,6⟩ ∧
    evaluate 7 3 5 4 = ⟨22,86,84⟩ ∧ evaluate 0 11 (-4) 7 = ⟨0,0,0⟩ := by
  simp only [evaluate_correct]
  refine ⟨Moments.ext ?_ ?_ ?_, Moments.ext ?_ ?_ ?_, Moments.ext ?_ ?_ ?_⟩ <;> decide +kernel

end PrimeFactors.ReciprocalFloorMoments
