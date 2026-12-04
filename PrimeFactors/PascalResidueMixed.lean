import PrimeFactors.PascalResidueSuffix

/-! # Mixing a prefix and suffix of the reduced Pascal entry

The suffix fixes an arithmetic progression for the larger prime. The
prefix restricts a monotone rational expression on that progression.
All trial values satisfying these two necessary conditions are counted,
including integers which do not divide the product. -/
namespace PrimeFactors.PascalResidueMixed
open FactorSumPascalCoefficient Finset
set_option exponentiation.threshold 4096

def polynomial (n x : ℤ) := x*(x-1)*(x-2)-2*n

/-- The arithmetic comparison uses only products of integers. -/
def Band (n z w x : ℤ) := 2*z*x≤polynomial n x ∧ polynomial n x<2*(z+w)*x

/-- Every solution of the low-bit cubic fixes a stride of admissible
odd values, even if its chosen integer representative is not minimal. -/
theorem actual_stride {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p) {c u : ℤ} {b : ℕ}
    (reading : c ≡ raw (p*q) [ZMOD (2:ℤ)^b])
    (root : PascalResidueSuffix.equation (p*q) c u ≡ 0 [ZMOD (2:ℤ)^b]) :
    2*u+1 ≡ q [ZMOD (2:ℤ)^(b+1)] := by
  have h := (PascalResidueSuffix.characterizes hp hq lt op oq bal c u b reading).mp root
  obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp h
  have half : (q:ℤ)=2*((q/2:ℕ):ℤ)+1 := by
    exact_mod_cast (show q=2*(q/2)+1 by obtain ⟨v,hv⟩:=oq; omega)
  refine Int.modEq_iff_dvd.mpr ⟨j,?_⟩
  rw [half,pow_succ]
  linear_combination 2*hj

theorem actual_band {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p) {z w : ℕ}
    (low : z≤raw (p*q)) (high : raw (p*q)<z+w) : Band (p*q) z w q := by
  have H := congrArg (fun x : ℕ => (x:ℤ)) (raw_identity hp hq lt op oq bal)
  push_cast at H
  have eq : polynomial (p*q) q=2*(raw (p*q):ℤ)*q := by
    unfold polynomial
    linear_combination -(q:ℤ)*H
  have l : (z:ℤ)≤raw (p*q) := by exact_mod_cast low
  have h : (raw (p*q):ℤ)<z+w := by exact_mod_cast high
  have qp : (0:ℤ)<q := by exact_mod_cast hq.pos
  exact ⟨eq ▸ (by nlinarith only [mul_le_mul_of_nonneg_right l qp.le]),
    eq ▸ (by nlinarith only [mul_lt_mul_of_pos_right h qp])⟩

/-- A bound for the span of *any* two surviving positive trial values. -/
theorem span {n z w x y : ℤ} (nn : 0≤n) (pos : 0<x) (order : x≤y)
    (left : Band n z w x) (right : Band n z w y) : (y-x)*(x+y-3)<2*w := by
  have yp : 0<y := pos.trans_le order
  have l := mul_le_mul_of_nonneg_left left.1 yp.le
  have h := mul_lt_mul_of_pos_left right.2 pos
  unfold polynomial at l h
  have separated : ((y-x)*(x+y-3))*(x*y)<(2*w)*(x*y) := by
    nlinarith only [l,h,mul_nonneg nn (sub_nonneg.mpr order)]
  exact Int.lt_of_mul_lt_mul_right separated (mul_pos pos yp).le

private theorem floor_width {h n x : ℤ} (hpos : 0<h) (pos : 0<x)
    (full : 2*h^2≤n) (upper : n≤x^2) : 4*h≤3*x := by
  by_contra! less
  have sq := mul_self_le_mul_self (show (0:ℤ)≤3*x by omega) less.le
  nlinarith only [sq,full,upper,sq_pos_of_pos hpos]

/-- The two endpoint square roots give a short public interval even
before applying the more accurate cubic filter. -/
theorem actual_roots {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p) {z w : ℕ}
    (low : z≤raw (p*q)) (high : raw (p*q)<z+w) :
    (2*z).sqrt+3≤q ∧ q≤(2*(z+w-1)).sqrt+3 := by
  have sq : 0<(p*q).sqrt := Nat.sqrt_pos.mpr (Nat.mul_pos hp.pos hq.pos)
  have eq := raw_root hp hq lt op oq bal (le_refl (raw (p*q))) (by simpa only [Nat.sub_self,
    Nat.mul_zero] using sq)
  rw [←eq]
  exact ⟨Nat.add_le_add_right (Nat.sqrt_le_sqrt (Nat.mul_le_mul_left 2 low)) _,
    Nat.add_le_add_right (Nat.sqrt_le_sqrt (Nat.mul_le_mul_left 2 (show raw (p*q)≤z+w-1 by omega))) _⟩

/-- A progression with stride at least two has at most four successive
possibilities in the coarse square-root bracket when w=4Hd. -/
theorem four_steps {h n d x y z : ℤ} (hpos : 0<h) (stride : 2≤d) (pos : 0<x)
    (full : 2*h^2≤n) (above : n≤x^2) (apart : x+4*d≤y)
    (bottom : 2*z<(x-2)^2) (top : (y-3)^2<2*(z+4*h*d)) : False := by
  have lower := floor_width hpos pos full above
  have short : (y-x-1)*(x+y-5)<8*h*d := by nlinarith only [bottom,top]
  have h₁ := mul_le_mul_of_nonneg_left (show 2*x≤x+y-5 by omega) (show 0≤y-x-1 by omega)
  have h₂ := mul_le_mul_of_nonneg_right (show 3*d≤y-x-1 by omega) (show 0≤2*x by omega)
  have h₃ := mul_le_mul_of_nonneg_left lower (show 0≤2*d by omega)
  nlinarith only [short,h₁,h₂,h₃]

/-- At bucket width 4Hd the first and fourth values of a stride-d
progression cannot both pass above the public square-root bound. -/
theorem three_steps {n z h d x y : ℤ} (hpos : 0<h) (dpos : 0<d)
    (pos : 0<x) (full : 2*h^2≤n) (above : n≤x^2) (apart : x+3*d≤y)
    (left : Band n z (4*h*d) x) (right : Band n z (4*h*d) y) : False := by
  have nn : 0≤n := (show (0:ℤ)≤2*h^2 by positivity).trans full
  have short := span nn pos (by omega) left right
  have lower := floor_width hpos pos full above
  have h₁ := mul_le_mul_of_nonneg_left (show 2*x≤x+y-3 by omega) (show 0≤y-x by omega)
  have h₂ := mul_le_mul_of_nonneg_right (show 3*d≤y-x by omega) (show 0≤2*x by omega)
  have h₃ := mul_le_mul_of_nonneg_left lower (show 0≤2*d by omega)
  nlinarith only [short,h₁,h₂,h₃]

/-- This counts all candidate progression indices in any finite interval.
No primality or divisibility restrictions are used on the guesses. -/
theorem count_three {n z h d r : ℤ} (hpos : 0<h) (dpos : 0<d) (full : 2*h^2≤n)
    (s : Finset ℕ) (qualifies : ∀ i∈s, 0<r+d*i ∧ n≤(r+d*i)^2 ∧ Band n z (4*h*d) (r+d*i)) :
    s.card≤3 := by
  rcases s.eq_empty_or_nonempty with nil|ne
  · simp [nil]
  let i := s.min' ne
  have hi := qualifies i (s.min'_mem ne)
  have incl : s⊆Icc i (i+2) := by
    intro j hj
    refine mem_Icc.mpr ⟨s.min'_le j hj,?_⟩
    by_contra! far
    have sep : (i:ℤ)+3≤j := by exact_mod_cast far
    have gap : (r+d*i)+3*d≤r+d*j := by nlinarith only [mul_le_mul_of_nonneg_left sep dpos.le]
    exact three_steps hpos dpos hi.1 full hi.2.1 gap hi.2.2 (qualifies j hj).2.2
  exact (card_le_card incl).trans (by rw [Nat.card_Icc]; omega)

/-- For a 2w-bit input, keeping a leading bits and b trailing bits
with a+b=w−2 yields exactly the bucket width 4Hd. -/
theorem width_identity (a b : ℕ) :
    (2:ℤ)^(2*(a+b+2)-a) = 4*2^(a+b+1)*2^(b+1) := by
  rw [show 2*(a+b+2)-a=(a+b+1)+(b+1)+2 by omega,pow_add,pow_add]
  ring

/-- The concrete full-width count for every division of 1,022 measured
bits between the leading and trailing ends. -/
theorem full_width_count {n z r : ℤ} (wide : (2:ℤ)^2047≤n) {a b : ℕ}
    (width : a+b=1022) (s : Finset ℕ)
    (qualifies : ∀ i∈s, let x := r+(2:ℤ)^(b+1)*i
      0<x ∧ n≤x^2 ∧ Band n z (2^(2048-a)) x) : s.card≤3 := by
  have eq := width_identity a b
  rw [width] at eq
  have lo : 2*((2:ℤ)^1023)^2≤n := by
    rw [show 2*((2:ℤ)^1023)^2=(2:ℤ)^2047 by norm_num1]; exact wide
  apply count_three (h:=2^1023) (d:=2^(b+1)) (r:=r) (by positivity) (by positivity) lo s
  intro i hi
  simpa only [←eq] using qualifies i hi

end PrimeFactors.PascalResidueMixed
