import PrimeFactors.BinaryCarryLocalization
import PrimeFactors.SignedBandQuadratic
import PrimeFactors.ThetaResidues
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.EvenOddRec

/-! The minimum number of binary splits needed to expose an ordinary
positive two-part sum. Applied with a public unit digit, this gives every
nontrivial factorization a certificate, with its exact redundancy cost. -/
namespace PrimeFactors.BinarySplitSquare
open BinaryCarryLocalization Finset
open private PrimeFactors.BinaryCarryLocalization.carry from PrimeFactors.BinaryCarryLocalization
open private PrimeFactors.mem_semiprime_divisors from PrimeFactors.ThetaResidues

/-- Split one coin of value 2^(e+1) into two coins of value 2^e. -/
inductive Splits : ℕ → Multiset ℕ → Multiset ℕ → Prop where
  | start (s) : Splits 0 s s
  | step {k a rest origin} : Splits k origin ((a+1)::ₘrest) →
      Splits (k+1) origin (a::ₘa::ₘrest)

theorem length {k : ℕ} {u v : Multiset ℕ} (h : Splits k u v) : v.card=u.card+k := by
  induction h with
  | start => simp
  | step _ ih => simp only [Multiset.card_cons] at ih ⊢; omega

private theorem reach (s : Multiset ℕ) : ∃ k, Splits k (bits (value s)).val s := by
  classical
  by_cases unique : s.Nodup
  · let t : Finset ℕ := ⟨s,unique⟩
    have eq : bits (value s)=t := Finset.toFinset_bitIndices_twoPowSum t
    rw [eq]; exact ⟨0,.start _⟩
  · rw [Multiset.nodup_iff_ne_cons_cons] at unique
    push_neg at unique
    obtain ⟨a,r,rfl⟩ := unique
    obtain ⟨k,path⟩ := reach ((a+1)::ₘr)
    rw [PrimeFactors.BinaryCarryLocalization.carry]
    exact ⟨k+1,path.step⟩
termination_by s.card
decreasing_by subst s; simp

private theorem bits_value (n : ℕ) : value (bits n).val=n :=
  Finset.twoPowSum_toFinset_bitIndices n

private theorem digit_count (n : ℕ) : ((2:ℕ).digits n).sum=(bits n).card := by
  have count (k : ℕ) : (bits k).card=k.bitIndices.length := by
    exact List.toFinset_card_of_nodup (Nat.bitIndices_sorted.nodup)
  rw [count]
  induction n using Nat.evenOddRec with
  | h0 => simp
  | h_even n ih =>
    by_cases zero : n=0
    · simp [zero]
    · have eq := Nat.digits_add 2 (by decide) 0 n (by decide) (Or.inr zero)
      simpa [eq,ih] using congrArg List.sum eq
  | h_odd n ih =>
    have eq := Nat.digits_add 2 (by decide) 1 n (by decide) (Or.inl (by decide))
    rw [show 2*n+1=1+2*n by omega,eq,List.sum_cons,ih]
    rw [show 1+2*n=2*n+1 by omega,Nat.bitIndices_two_mul_add_one]
    simp [Nat.add_comm]

/-- At most k splits of the public binary powers expose two groups with
prescribed sums. The two groups may use redundant representations. -/
def Exposes (n r t k : ℕ) : Prop := ∃ j≤k, ∃ u v : Multiset ℕ,
  Splits j (bits n).val (u+v) ∧ value u=r ∧ value v=t

noncomputable def cost (n r t : ℕ) := (bits r).card+(bits t).card-(bits n).card

/-- Exact optimum over all splitting schedules and all choices of groups. -/
theorem exposes_iff {n r t k : ℕ} (sum : r+t=n) : Exposes n r t k ↔ cost n r t≤k := by
  constructor
  · rintro ⟨j,hj,u,v,path,rfl,rfl⟩
    have parts := length path
    have left := (locate u).1
    have right := (locate v).1
    simp only [Multiset.card_add,←Finset.card_def] at parts
    dsimp [cost]; omega
  · intro budget
    let u := (bits r).val
    let v := (bits t).val
    have ru : value u=r := bits_value r
    have tv : value v=t := bits_value t
    have nv : value (u+v)=n := by simpa [value,Multiset.map_add,Multiset.sum_add] using
      (show value u+value v=n by rw [ru,tv,sum])
    obtain ⟨j,path⟩ := reach (u+v)
    rw [nv] at path
    have len := length path
    change (u+v).card=(bits n).val.card+j at len
    simp only [Multiset.card_add,u,v,←Finset.card_def] at len
    refine ⟨j,?_,u,v,path,ru,tv⟩
    dsimp only [cost] at budget
    omega

/-- Kummer's binomial valuation is the exact minimum split count. -/
theorem cost_eq_valuation {n r t : ℕ} (sum : r+t=n) :
    cost n r t=padicValNat 2 (n.choose r) := by
  have eq := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p:=2) (k:=r) (n:=n) (by omega)
  simpa only [show 2-1=1 by decide,one_mul,digit_count,show n-r=t by omega,cost] using eq.symm

/-- Subtracting a proposed residual from the public amount borrows across
level i precisely when the proposed low i bits exceed the available ones. -/
noncomputable def borrows (n r h : ℕ) :=
  ((Ico 1 h).filter fun i=>n%2^i<r%2^i).card

theorem cost_eq_borrows {n r t h : ℕ} (sum : r+t=n) (width : Nat.log 2 n<h) :
    cost n r t=borrows n r h := by
  rw [cost_eq_valuation sum,padicValNat_choose (p:=2) (by omega : r≤n) width]
  unfold borrows
  congr 1
  apply Finset.filter_congr
  intro i _
  let m := 2^i
  have pos : 0<m := by dsimp [m]; positivity
  have ar := Nat.mod_lt r pos
  have at' := Nat.mod_lt t pos
  have balance : n%m=(r%m+t%m)%m := sum ▸ Nat.add_mod r t m
  change m≤r%m+(n-r)%m ↔ n%m<r%m
  rw [show n-r=t by omega,balance]
  by_cases small : r%m+t%m<m
  · rw [Nat.mod_eq_of_lt small]; omega
  · have wrap : (r%m+t%m)%m=r%m+t%m-m :=
      (Nat.mod_eq_sub_mod (by omega : m≤r%m+t%m)).trans
        (Nat.mod_eq_of_lt (by omega : r%m+t%m-m<m))
    rw [wrap]; omega

theorem borrow_at_next (n r h : ℕ) (low : 0<h) :
    borrows n r (h+1)=borrows n r h+(if n%2^h<r%2^h then 1 else 0) := by
  have next : Ico 1 (h+1)=insert h (Ico 1 h) := by
    ext i
    simp only [Finset.mem_Ico,Finset.mem_insert]
    omega
  rw [borrows,borrows,next]
  split_ifs with new
  · rw [Finset.filter_insert,if_pos new,Finset.card_insert_of_not_mem]
    simp
  · rw [Finset.filter_insert,if_neg new,Nat.add_zero]

/-- Once a public low block of n can pay the whole proposed amount,
no higher boundary can borrow. Its length is a sufficient budget for
every proposed residual up to the same limit. -/
theorem low_block_cap {n r t b : ℕ} (sum : r+t=n) (pays : r≤n%2^b) :
    cost n r t≤b-1 := by
  have sub : ((Ico 1 (Nat.log 2 n+1)).filter fun i=>n%2^i<r%2^i)⊆Ico 1 b := by
    intro i hi
    obtain ⟨inside,live⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp inside).1,?_⟩
    apply lt_of_not_ge
    intro later
    have eq := Nat.mod_mod_of_dvd n (pow_dvd_pow 2 later)
    have upper : n%2^b≤n%2^i := eq ▸ Nat.mod_le (n%2^i) (2^b)
    exact (not_lt_of_ge ((Nat.mod_le r _).trans (pays.trans upper))) live
  rw [cost_eq_borrows sum (Nat.lt_succ_self _),borrows]
  simpa only [Nat.card_Ico] using Finset.card_le_card sub

/-- Reserving one public unit, the true residual R=p+q−2 and the other
group T=(p−1)(q−1) can always be exposed. Both gcds recover the factors. -/
theorem complete (a b : ℕ) :
    let n := (a+1)*(b+1)
    let r := a+b
    let t := a*b
    Exposes (n-1) r t (padicValNat 2 ((n-1).choose r)) ∧
      SignedBandQuadratic.readouts n 1 t={a+1,b+1} := by
  dsimp only
  have sum : a+b+a*b=(a+1)*(b+1)-1 := by
    have eq : (a+1)*(b+1)=(a+b+a*b)+1 := by ring
    omega
  constructor
  · exact (exposes_iff sum).mpr (cost_eq_valuation sum).le
  · have eq := SignedBandQuadratic.gcd_table (p:=a+1) (q:=b+1) (A:=(a:ℤ)) (a:=1)
      (B:=1) (b:=(b:ℤ)) (by simp) (by push_cast; ring)
    simpa [mul_comm] using eq

/-- No cheaper unit witness is hidden at a different residual on a
semiprime: positivity makes the shifted roots its two nontrivial factors. -/
theorem unique_residual {p q r t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (total : 1+r+t=p*q) (positive : 0<t)
    (square : ∃ w : ℤ, SignedBandQuadratic.discriminant ((p:ℤ)*q) 1 t=w^2) :
    r+2=p+q := by
  obtain ⟨w,hw⟩ := square
  let D := SignedBandQuadratic.discriminant ((p:ℤ)*q) 1 t
  have root : (Int.sqrt D)^2=D := by
    change D=w^2 at hw
    rw [hw,pow_two w,Int.sqrt_eq,Int.natCast_natAbs,sq_abs,pow_two]
  have rr : (p:ℤ)*q-1-t=r := by
    have cast : (1:ℤ)+r+t=(p:ℤ)*q := by exact_mod_cast total
    linarith
  have form : D=(r:ℤ)^2-4*t := by simp [D,SignedBandQuadratic.discriminant,rr]
  have lo : 0<(r:ℤ)-Int.sqrt D := by
    have bigger : (Int.sqrt D)^2<(r:ℤ)^2 := by rw [root,form]; exact sub_lt_self _ (by positivity)
    nlinarith [Int.sqrt_nonneg D,Int.natCast_nonneg r]
  have halves := SignedBandQuadratic.square_halves root
  rw [rr] at halves
  change 2*_= (r:ℤ)+Int.sqrt D ∧ 2*_= (r:ℤ)-Int.sqrt D at halves
  let X := SignedBandQuadratic.high ((p:ℤ)*q) 1 t + 1
  let Y := SignedBandQuadratic.low ((p:ℤ)*q) 1 t + 1
  have hx : 1<X := by
    dsimp only [X]
    linarith only [halves.1,lo,Int.sqrt_nonneg D]
  have hy : 1<Y := by dsimp only [Y]; linarith only [halves.2,lo]
  have eq : X*Y=(p:ℤ)*q := by simpa only [mul_one] using SignedBandQuadratic.square_shifted_product root
  have sum : X+Y=(r:ℤ)+2 := by dsimp only [X,Y]; linarith only [halves.1,halves.2]
  let x := X.toNat
  let y := Y.toNat
  have cx : (x:ℤ)=X := Int.toNat_of_nonneg (by omega)
  have cy : (y:ℤ)=Y := Int.toNat_of_nonneg (by omega)
  rw [←cx,←cy] at eq sum
  rw [←cx] at hx
  rw [←cy] at hy
  have xy : x*y=p*q := by exact_mod_cast eq
  have px : x∣p*q := ⟨y,xy.symm⟩
  have small : x<p*q := xy ▸ (by
    have yp : 1<y := by exact_mod_cast hy
    simpa using Nat.mul_lt_mul_of_pos_left yp (show 0<x by omega))
  have en := (PrimeFactors.mem_semiprime_divisors hp hq).mp
    (Nat.mem_divisors.mpr ⟨px,mul_ne_zero hp.ne_zero hq.ne_zero⟩)
  have answer : x+y=p+q := by
    rcases en with one|prime|prime|whole
    · omega
    · rw [prime] at xy ⊢
      rw [Nat.mul_left_cancel hp.pos xy]
    · rw [prime,Nat.mul_comm p q] at xy
      rw [prime,Nat.mul_left_cancel hq.pos xy,Nat.add_comm]
    · omega
  omega

end PrimeFactors.BinarySplitSquare
