import PrimeFactors.PositiveTwoNormDecision
import PrimeFactors.PositiveTwoChartBudget
import PrimeFactors.DyadicSquareDecisionControls

/-! # Testing only the admitted coordinates of each norm chart

Each visit computes one integer square root. The three traversals use increasing
coordinates, with an early exit on a hit. Their common endpoints use three setup
roots altogether.
-/

namespace PrimeFactors.PositiveTwoNormScan

open SingleSquareSumModSixteen PositiveTwoNormDecision PositiveTwoChartBudget
open private PrimeFactors.PositiveTwoChartBudget.lanes from PrimeFactors.PositiveTwoChartBudget

def evenTest (n y : ℕ) : Bool := decide ((2*y^2-n).sqrt^2+n=2*y^2)
def oddTest (n u : ℕ) : Bool := decide (u^2=n+2*((u^2-n)/2).sqrt^2)

private theorem even_checked {n y : ℕ} : evenTest n y=true ↔ ∃ x : ℕ, x^2+n=2*y^2 := by
  simp only [evenTest,decide_eq_true_eq]
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨x,h⟩
    have rem : 2*y^2-n=x^2 := by omega
    rwa [rem,Nat.sqrt_eq']

private theorem odd_checked {n u : ℕ} : oddTest n u=true ↔ ∃ v : ℕ, u^2=n+2*v^2 := by
  simp only [oddTest,decide_eq_true_eq]
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨v,h⟩
    have rem : (u^2-n)/2=v^2 := by omega
    rwa [rem,Nat.sqrt_eq']

private def walk (test : ℕ → Bool) (start len : ℕ) : Bool :=
  match len with
  | 0 => false
  | k+1 => test start || walk test (start+1) k

private theorem walked (test : ℕ → Bool) (start len : ℕ) :
    walk test start len=true ↔ ∃ i, start ≤ i ∧ i < start+len ∧ test i=true := by
  induction len generalizing start with
  | zero => simp only [walk,Bool.false_eq_true,false_iff]; omega
  | succ k ih =>
    rw [walk,Bool.or_eq_true,ih]
    constructor
    · rintro (h | ⟨i,l,u,h⟩)
      · exact ⟨start,le_rfl,by omega,h⟩
      · exact ⟨i,by omega,by omega,h⟩
    · rintro ⟨i,l,u,h⟩
      by_cases eq : i=start
      · exact Or.inl (eq ▸ h)
      · exact Or.inr ⟨i,by omega,by omega,h⟩

/-- Visit coordinates z in (lo,hi] for which z+shift is divisible by m. -/
private def visit (test : ℕ → Bool) (lo hi m shift : ℕ) : Bool :=
  let j := (lo+shift)/m
  walk (fun i => test (m*i-shift)) (j+1) ((hi+shift)/m-j)

private theorem visited (test : ℕ → Bool) (lo hi shift m : ℕ) (mp : 0<m) :
    visit test lo hi m shift=true ↔ ∃ z, lo<z ∧ z≤hi ∧ (z+shift)%m=0 ∧ test z=true := by
  rw [visit,walked]
  constructor
  · rintro ⟨i,lower,upper,h⟩
    have il : (lo+shift)/m < i := by omega
    have iu : i≤(hi+shift)/m := by omega
    have l := (Nat.div_lt_iff_lt_mul mp).mp il
    have u := (Nat.le_div_iff_mul_le mp).mp iu
    rw [mul_comm i m] at l u
    have eq : m*i-shift+shift=m*i := by omega
    exact ⟨_,by omega,by omega,by rw [eq]; simp,h⟩
  · rintro ⟨z,l,u,tag,hit⟩
    let i := (z+shift)/m
    have eq : m*i=z+shift := by
      dsimp only [i]
      simpa only [tag,Nat.add_zero] using Nat.div_add_mod (z+shift) m
    have il : (lo+shift)/m < i := (Nat.div_lt_iff_lt_mul mp).mpr (by rw [mul_comm]; omega)
    have iu : i≤(hi+shift)/m := Nat.div_le_div_right (by omega)
    exact ⟨i,by omega,by omega,by rwa [eq,Nat.add_sub_cancel]⟩

/-- The positive even y chart is followed by the two odd u residue classes.
The shared root sets both upper endpoints. -/
def scan (n : ℕ) : Bool :=
  let g := (36*n/7).sqrt
  let l := (n/2).sqrt
  let r := n.sqrt
  let s := offset n
  visit (evenTest n) l (g/3) 2 0 ||
    visit (oddTest n) r (g/2) 8 (8-s) || visit (oddTest n) r (g/2) 8 s

theorem scan_iff {n : ℕ} (br : n%8=7) : scan n=true ↔ EvenChart n ∨ OddChart n := by
  obtain ⟨bounds₁,bounds₂⟩ := shared_upper n
  simp only [scan,←bounds₁,←bounds₂,evenUpper,oddUpper,Bool.or_eq_true,
    visited _ _ _ _ _ (by decide : 0<2),visited _ _ _ _ _ (by decide : 0<8),Nat.add_zero,
    even_checked,odd_checked,EvenChart,OddChart]
  constructor
  · rintro ((⟨y,l,u,tag,x,eq⟩|⟨v,l,u,tag,w,eq⟩)|⟨v,l,u,tag,w,eq⟩)
    · exact Or.inl ⟨y,x,l,u,tag,eq⟩
    · exact Or.inr ⟨v,w,l,u,(PrimeFactors.PositiveTwoChartBudget.lanes br v).mpr (Or.inr tag),eq⟩
    · exact Or.inr ⟨v,w,l,u,(PrimeFactors.PositiveTwoChartBudget.lanes br v).mpr (Or.inl tag),eq⟩
  · rintro (⟨y,x,l,u,t,e⟩ | ⟨v,w,l,u,t,e⟩)
    · exact Or.inl (Or.inl ⟨y,l,u,t,x,e⟩)
    · rcases (PrimeFactors.PositiveTwoChartBudget.lanes br v).mp t with t|t
      · exact Or.inr ⟨v,l,u,t,w,e⟩
      · exact Or.inl (Or.inr ⟨v,l,u,t,w,e⟩)

/-- On the 7 modulo 8 branch this reading gives the true factor sum modulo 16. -/
theorem sum_decision {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : p≠2) (qo : q≠2) (branch : (p*q)%8=7) :
    p+q≡(if scan (p*q) then p*q+1 else p*q+9) [MOD 16] := by
  have sf := (Nat.squarefree_mul ((Nat.coprime_primes pp qp).mpr ne)).mpr ⟨pp.squarefree,qp.squarefree⟩
  have four : (p*q)%4≠1 := by omega
  have three : (p*q)%8≠3 := by omega
  have measured : scan (p*q)=true ↔ SquareAnswer (p*q) := by
    simpa only [SquareAnswer,radicand,if_neg four,if_neg three,Int.cast_ofNat] using
      (scan_iff branch).trans (square_iff sf branch).symm
  have sum := (sum_residue pp qp ne po qo (scan (p*q)) measured).1
  apply Int.natCast_modEq_iff.mp
  cases h : scan (p*q) <;> simp only [h,target,Bool.false_eq_true,if_false,if_true,four,
    Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at sum ⊢ <;> exact sum

private theorem scan_false {n : ℕ} (sf : Squarefree n) (branch : n%8=7)
    (no : ¬IsSquare (2:ZMod n)) : scan n=false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  exact no ((square_iff sf branch).mpr ((scan_iff branch).mp hit))

attribute [local irreducible] scan evenTest oddTest

/-- The two benchmark products have different outcomes. On the first input
both chart families find a witness. The second uses its complete schedule. -/
theorem controls : evenTest 568759 542=true ∧ oddTest 568759 803=true ∧
    scan 568759=true ∧ scan 830903=false := by
  have yes := (even_checked (n:=568759) (y:=542)).mpr ⟨137,by decide +kernel⟩
  have both := (odd_checked (n:=568759) (u:=803)).mpr ⟨195,by decide +kernel⟩
  have positive : EvenChart 568759 :=
    ⟨542,137,Nat.sqrt_lt'.mpr (by decide +kernel),Nat.le_sqrt'.mpr (by decide +kernel),
      by decide,by decide +kernel⟩
  obtain ⟨_,prod,_,_,d,_,_,negative,_,_⟩ := DyadicSquareDecisionControls.positive_two
  have pp : Nat.Prime 883 := by norm_num
  have qp : Nat.Prime 941 := by norm_num
  have sf : Squarefree 830903 := prod ▸
    (Nat.squarefree_mul ((Nat.coprime_primes pp qp).mpr (by decide))).mpr
      ⟨pp.squarefree,qp.squarefree⟩
  have no : ¬IsSquare (2:ZMod 830903) := by simpa only [SquareAnswer,d,Int.cast_ofNat] using negative
  exact ⟨yes,both,(scan_iff (n:=568759) (by decide)).mpr (Or.inl positive),
    scan_false sf (by decide) no⟩

end PrimeFactors.PositiveTwoNormScan
