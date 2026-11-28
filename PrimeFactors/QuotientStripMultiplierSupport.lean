import PrimeFactors.QuotientStripAllocationRange

/-!
# Multiplier support of narrow Lehman square hits

The ascending-multiplier scan uses the integer cube root r and denominator
8k(r+1). Its upper endpoint bounds the gap between the two half-traces. On
a balanced semiprime that gap forces the factors of the multiplier into a
short multiplication table.
-/

namespace PrimeFactors.QuotientStripMultiplierSupport

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

open QuotientStripGlobalSquare

def denominator (r k : ℕ) : ℕ := 8*k*(r+1)

/-- Squared comparisons for the two integer endpoints in lehman_first. -/
def Window (N r k z : ℕ) : Prop :=
  0 < k ∧ k ≤ r ∧ 4*k*N ≤ z^2 ∧
    (z*denominator r k)^2 ≤ 4*k*N*(denominator r k+1)^2

/-- The two step-and-residue branches used by the reference scan. -/
def Congruence (N k z : ℕ) : Prop :=
  if k % 2 = 0 then z % 2 = 1 else z % 4 = (k+N) % 4

def Hit (N r k z d : ℕ) : Prop := Window N r k z ∧ Congruence N k z ∧ Row N k z d

/-- Ordinary integer multiplication table with positive entries at most R. -/
noncomputable def table (R : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R)).image (fun ab => ab.1*ab.2)

theorem table_mem {k R : ℕ} : k ∈ table R ↔
    ∃ a b : ℕ, 1 ≤ a ∧ a ≤ R ∧ 1 ≤ b ∧ b ≤ R ∧ a*b = k := by
  simp only [table,Finset.mem_image,Finset.mem_product,Finset.mem_Icc,Prod.exists]
  aesop

/-- Positive multipliers up to K admitting an allocation of ratio at most two. -/
noncomputable def supported (K : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 K).filter (fun k => ∃ a b : ℕ, a*b=k ∧ b≤a ∧ a≤2*b)

theorem mem_supported {k K : ℕ} : k ∈ supported K ↔
    1 ≤ k ∧ k ≤ K ∧ ∃ a b : ℕ, a*b=k ∧ b≤a ∧ a≤2*b := by
  simp only [supported,Finset.mem_filter,Finset.mem_Icc,and_assoc]

/-- The corresponding product set when each prime power is assigned entirely
to one side of the multiplier allocation. -/
noncomputable def primitiveSupport (K : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 K).filter
    (fun k => ∃ a b : ℕ, a*b=k ∧ b≤a ∧ a≤2*b ∧ a.Coprime b)

theorem mem_primitiveSupport {k K : ℕ} : k ∈ primitiveSupport K ↔
    1 ≤ k ∧ k ≤ K ∧ ∃ a b : ℕ, a*b=k ∧ b≤a ∧ a≤2*b ∧ a.Coprime b := by
  simp only [primitiveSupport,Finset.mem_filter,Finset.mem_Icc,and_assoc]

theorem primitiveSupport_subset_supported (K : ℕ) : primitiveSupport K ⊆ supported K := by
  intro k hk
  obtain ⟨kp,cap,a,b,wt,ba,ratio,_⟩ := mem_primitiveSupport.mp hk
  exact mem_supported.mpr ⟨kp,cap,a,b,wt,ba,ratio⟩

theorem supported_subset_table (K : ℕ) : supported K ⊆ table (2*K).sqrt := by
  intro k hk
  obtain ⟨kp,cap,a,b,wt,ba,ratio⟩ := mem_supported.mp hk
  have ap := Nat.pos_of_mul_pos_right (wt ▸ kp)
  have bp := Nat.pos_of_mul_pos_left (wt ▸ kp)
  have bound : a ≤ (2*K).sqrt := by
    apply Nat.le_sqrt.mpr
    calc
      a*a ≤ a*(2*b) := Nat.mul_le_mul_left a ratio
      _ = 2*k := by rw [← wt]; ring
      _ ≤ 2*K := Nat.mul_le_mul_left 2 cap
  exact table_mem.mpr ⟨a,b,ap,bound,bp,ba.trans bound,wt⟩

theorem supported_card_le (K : ℕ) : (supported K).card ≤ (table (2*K).sqrt).card :=
  Finset.card_le_card (supported_subset_table K)

/-- Exact floor and ceiling endpoints, including either endpoint when integral. -/
theorem integer_endpoints {N r k z : ℕ} (Np : 0 < N) (kp : 0 < k) (kr : k ≤ r) :
    Window N r k z ↔
      (4*k*N-1).sqrt+1 ≤ z ∧
      z ≤ (4*k*N*(denominator r k+1)^2).sqrt / denominator r k := by
  have dp : 0 < denominator r k := by unfold denominator; positivity
  have rad : 0 < 4*k*N := by positivity
  simp only [Window,kp,kr,true_and]
  constructor
  · rintro ⟨lo,hi⟩
    have l := Nat.sqrt_lt'.mpr (show 4*k*N-1 < z^2 by omega)
    exact ⟨by omega,(Nat.le_div_iff_mul_le dp).mpr (Nat.le_sqrt'.mpr hi)⟩
  · rintro ⟨lo,hi⟩
    have l := Nat.sqrt_lt'.mp (show (4*k*N-1).sqrt < z by omega)
    exact ⟨by omega,Nat.le_sqrt'.mp ((Nat.le_div_iff_mul_le dp).mp hi)⟩

/-- A compact form of the upper endpoint, with no rounded square roots. -/
theorem gap_cap {N r k z d : ℕ} (win : Window N r k z) (row : Row N k z d) :
    16*k*(r+1)^2*d^2 ≤ N*(16*k*(r+1)+1) := by
  obtain ⟨kp,_,_,upper⟩ := win
  change z^2 = d^2+4*k*N at row
  rw [mul_pow,row] at upper
  unfold denominator at upper
  apply Nat.le_of_mul_le_mul_left (c := 4*k) _ (by positivity)
  nlinarith only [upper]

theorem balanced_gap {p q r k z d : ℕ} (Np : 0 < p*q) (ratio : q ≤ 2*p) (rp : 2 ≤ r)
    (win : Window (p*q) r k z) (row : Row (p*q) k z d) : d < p := by
  have kp := win.1
  have gc := gap_cap win row
  have rp' : 3 ≤ r+1 := by omega
  have W : 1 < 8*k*(r+1) := by nlinarith [Nat.one_le_iff_ne_zero.mpr kp.ne',rp']
  have cap : 2*(r+1)*d^2 < 3*(p*q) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 8*k*(r+1))
    have strict := Nat.mul_lt_mul_of_pos_left (show 16*k*(r+1)+1 < 24*k*(r+1) by nlinarith only [W]) Np
    nlinarith only [gc,strict]
  have bal := Nat.mul_le_mul_left p ratio
  apply lt_of_not_ge
  intro large
  have := Nat.mul_le_mul (show 6 ≤ 2*(r+1) by omega) (Nat.pow_le_pow_left large 2)
  nlinarith only [this,bal,cap]

/-- At the actual integer cube root the gap never exceeds r+1. -/
theorem cuberoot_gap {N r k z d : ℕ} (top : N < (r+1)^3)
    (win : Window N r k z) (row : Row N k z d) : d ≤ r+1 := by
  have gc := gap_cap win row
  have kp := win.1
  have strict := Nat.mul_lt_mul_of_pos_right top (show 0 < 16*k*(r+1)+1 by omega)
  by_contra! big
  have w : r+1+1 ≤ d := by omega
  have low := Nat.mul_le_mul_left (16*k*(r+1)^2) (Nat.pow_le_pow_left w 2)
  have tail := Nat.mul_le_mul_right ((r+1)^3) (show 1 ≤ 32*k by omega)
  nlinarith only [low,gc,strict,tail]

/-- At r≥5 the range of the schedule makes both linear factors small enough
for a proper gcd and keeps k below the smallest prime factor. -/
theorem small_coordinates {p q r k z d : ℕ} (pp : 0 < p) (order : p ≤ q)
    (ratio : q ≤ 2*p) (rlo : 5 ≤ r) (cube : r^3 ≤ p*q)
    (win : Window (p*q) r k z) (row : Row (p*q) k z d) :
    k < p ∧ z+d < p*q := by
  have kr := win.2.1
  have gap := balanced_gap (Nat.mul_pos pp (pp.trans_le order)) ratio (by omega) win row
  have bal := Nat.mul_le_mul_left p ratio
  have rp : r < p := by
    by_contra! fail
    have le := Nat.mul_le_mul (Nat.mul_le_mul_left 2 fail) fail
    have strict := Nat.mul_lt_mul_of_pos_right (show 2 < r by omega) (show 0 < r^2 by positivity)
    nlinarith only [cube,bal,le,strict]
  refine ⟨kr.trans_lt rp,?_⟩
  have Np := Nat.mul_pos pp (pp.trans_le order)
  have g2 : d^2 < p*q := calc
    _ < p^2 := Nat.pow_lt_pow_left gap (by decide)
    _ ≤ p*q := by simpa only [pow_two] using Nat.mul_le_mul_left p order
  have rg : 4*(4*k+1) ≤ r^3 := by
    have sq := Nat.pow_le_pow_left rlo 2
    have lift := Nat.mul_le_mul_right r sq
    nlinarith only [lift,kr,rlo]
  change z^2 = d^2+4*k*(p*q) at row
  have scaled := Nat.mul_le_mul_right (p*q) (rg.trans cube)
  have square : (2*z)^2 < (p*q)^2 := by nlinarith only [row,g2,scaled]
  have zl := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp square
  have dz : d ≤ z := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (by omega : d^2 ≤ z^2)
  omega

/-- Algebraic gap between the two actual scaled prime factors. -/
theorem allocation_gap {p q k z d a b : ℕ} (wt : a*b=k) (trace : z=a*p+b*q)
    (row : Row (p*q) k z d) : a*p ≤ b*q+d ∧ b*q ≤ a*p+d := by
  change z^2 = d^2+4*k*(p*q) at row
  rw [trace,← wt] at row
  have h : ((a:ℤ)*p+b*q)^2 = (d:ℤ)^2+4*(a*b)*(p*q) := by exact_mod_cast row
  have sq : ((a:ℤ)*p-b*q)^2 = (d:ℤ)^2 := by nlinarith only [h]
  have both : -(d:ℤ) ≤ (a:ℤ)*p-b*q ∧ (a:ℤ)*p-b*q ≤ d := by
    rw [← abs_le]; exact (sq_le_sq.mp sq.le).trans_eq (abs_of_nonneg (by positivity))
  exact ⟨by exact_mod_cast (show (a:ℤ)*p ≤ b*q+d by linarith),
    by exact_mod_cast (show (b:ℤ)*q ≤ a*p+d by linarith)⟩

/-- Every narrow hit, scaled or primitive, has an ordered allocation with
both coefficients within a factor of two. The label identity fixes the
orientation of the allocation. -/
theorem narrow_allocation {p q k z d : ℕ} (pp : p.Prime) (qp : q.Prime) (order : p < q)
    (ratio : q ≤ 2*p) (kp : 0 < k) (small : z < p*q) (gap : d < p)
    (row : Row (p*q) k z d) :
    ∃ a b : ℕ, a*b=k ∧ z=a*p+b*q ∧ b≤a ∧ a≤2*b := by
  obtain ⟨X,Y,xp,yp,sum,prod⟩ := positive_pair (Nat.mul_pos pp.pos qp.pos) kp row
  have xsmall : X < p*q := by omega
  have ysmall : Y < p*q := by omega
  have nontrivial : 1 < (p*q).gcd X := by
    have gp := Nat.gcd_pos_of_pos_right (p*q) xp
    apply lt_of_not_ge
    intro low
    have cop : (p*q).Coprime X := by change (p*q).gcd X=1; omega
    have divides : p*q ∣ X*Y := prod ▸ dvd_mul_left _ _
    exact (Nat.not_dvd_of_pos_of_lt yp ysmall) (cop.dvd_of_dvd_mul_left divides)
  have proper := (Nat.le_of_dvd xp (Nat.gcd_dvd_right (p*q) X)).trans_lt xsmall
  obtain ⟨b,a,coeff,label⟩ := ShiftedEndpointPopulation.allocation pp qp order.ne prod nontrivial proper
  rw [sum] at label
  have wt : a*b=k := (Nat.mul_comm a b).trans coeff.symm
  obtain ⟨left,right⟩ := allocation_gap wt label row
  refine ⟨a,b,wt,label,?_,?_⟩
  · apply le_of_not_gt
    intro bad
    have := Nat.mul_le_mul (show a+1 ≤ b by omega) order.le
    nlinarith only [this,right,gap]
  · apply le_of_not_gt
    intro bad
    have h := Nat.mul_le_mul_right p (show 2*b+1 ≤ a by omega)
    have bnd := Nat.mul_le_mul_left b ratio
    nlinarith only [h,bnd,gap,left]

/-- Endpoints for searching the larger weight at a fixed smaller weight.
They can use any public bounds on the smaller prime. -/
theorem column_bounds {N a b p q z k d L U w : ℕ} (prod : p*q=N)
    (wt : a*b=k) (trace : z=a*p+b*q) (lp : L≤p) (pu : p≤U) (dw : d≤w)
    (row : Row N k z d) : a*L^2 ≤ b*N+w*L ∧ b*N ≤ a*U^2+w*U := by
  subst N
  obtain ⟨left,right⟩ := allocation_gap wt trace row
  have lo := Nat.mul_le_mul_left L (left.trans (Nat.add_le_add_left dw _))
  have lowA := Nat.mul_le_mul_left (a*L) lp
  have lowB := Nat.mul_le_mul_left (b*q) lp
  have hi := Nat.mul_le_mul_left p (right.trans (Nat.add_le_add_left dw _))
  have hiA := Nat.mul_le_mul_left a (Nat.pow_le_pow_left pu 2)
  have hiW := Nat.mul_le_mul_left w pu
  constructor <;> nlinarith only [lo,lowA,lowB,hi,hiA,hiW]

/-- Ordinary support for every qualifying square and coprime support whenever
the global label is primitive. -/
theorem hit_support {p q k z d r : ℕ} (pp : p.Prime) (qp : q.Prime) (order : p < q)
    (ratio : q ≤ 2*p) (rlo : 5 ≤ r) (cube : r^3 ≤ p*q)
    (win : Window (p*q) r k z) (row : Row (p*q) k z d) :
    k ∈ supported r ∧ ((z^2).Coprime k → k ∈ primitiveSupport r) := by
  have sm := (small_coordinates pp.pos order.le ratio rlo cube win row).2
  have dz := balanced_gap (Nat.mul_pos pp.pos qp.pos) ratio (by omega) win row
  obtain ⟨a,b,wt,tr,ord,ratio'⟩ := narrow_allocation pp qp order ratio win.1 (by omega) dz row
  exact ⟨mem_supported.mpr ⟨win.1,win.2.1,a,b,wt,ord,ratio'⟩,
    fun cop => mem_primitiveSupport.mpr ⟨win.1,win.2.1,a,b,wt,ord,ratio',
      QuotientStripAllocationRange.primitive_allocation cop wt.symm tr⟩⟩

/-- The exact Lehman endpoints, cube-root limits, and public factor interval
together yield an admissible multiplier column for each true square. -/
theorem lehman_allocation {p q k z d r L U : ℕ} (pp : p.Prime) (qp : q.Prime)
    (order : p < q) (ratio : q ≤ 2*p) (rlo : 5 ≤ r)
    (cube : r^3 ≤ p*q) (top : p*q < (r+1)^3) (lp : L ≤ p) (pu : p ≤ U)
    (win : Window (p*q) r k z) (row : Row (p*q) k z d) :
    ∃ a b : ℕ, a*b=k ∧ z=a*p+b*q ∧ b≤a ∧ a≤2*b ∧
      a*L^2 ≤ b*(p*q)+(r+1)*L ∧ b*(p*q) ≤ a*U^2+(r+1)*U ∧
      ((z^2).Coprime k → a.Coprime b) := by
  have sm := (small_coordinates pp.pos order.le ratio rlo cube win row).2
  have gap := balanced_gap (Nat.mul_pos pp.pos qp.pos) ratio (by omega) win row
  obtain ⟨a,b,wt,tr,ba,ab⟩ := narrow_allocation pp qp order ratio win.1 (by omega) gap row
  obtain ⟨left,right⟩ := column_bounds rfl wt tr lp pu (cuberoot_gap top win row) row
  exact ⟨a,b,wt,tr,ba,ab,left,right,
    fun cop => QuotientStripAllocationRange.primitive_allocation cop wt.symm tr⟩

/-- Finite bound for any set of multipliers witnessed by square hits, allowing
repeated traces and scaled hits at the same multiplier. -/
theorem hits_card_le {p q r : ℕ} {S : Finset ℕ} (pp : p.Prime) (qp : q.Prime)
    (order : p < q) (ratio : q ≤ 2*p) (rlo : 5 ≤ r) (cube : r^3 ≤ p*q)
    (hits : ∀ k ∈ S, ∃ z d : ℕ, Hit (p*q) r k z d) :
    S.card ≤ (table (2*r).sqrt).card := by
  apply le_trans _ (supported_card_le r)
  apply Finset.card_le_card
  intro k hk
  obtain ⟨z,d,win,_,row⟩ := hits k hk
  exact (hit_support pp qp order ratio rlo cube win row).1

/-- A primitive square at an odd product automatically passes both branches
of the Lehman congruence filter. -/
theorem primitive_congruence {N k z d : ℕ} (odd : N % 2 = 1)
    (prim : (z^2).Coprime k) (row : Row N k z d) : Congruence N k z := by
  unfold Congruence
  split_ifs with even
  · apply Nat.mod_two_ne_zero.mp
    intro hz
    have zd := Nat.dvd_of_mod_eq_zero hz
    have kd := Nat.dvd_of_mod_eq_zero even
    have both := Nat.dvd_gcd (zd.trans (dvd_pow_self z (by decide : 2 ≠ 0))) kd
    exact (by decide : ¬ (2:ℕ) ∣ 1) (prim.gcd_eq_one ▸ both)
  · obtain ⟨sum,prod,_⟩ := halves row
    let x := (z-d)/2
    let y := (z+d)/2
    change x+y=z at sum
    change x*y=k*N at prod
    have xy : (x%4)*(y%4)%4=(k%4)*(N%4)%4 := by
      rw [← Nat.mul_mod,prod,Nat.mul_mod]
    have label : z%4=(x%4+y%4)%4 := by rw [←sum,Nat.add_mod]
    rw [label,Nat.add_mod k N]
    have cases4 (w : ℕ) : w%4=0 ∨ w%4=1 ∨ w%4=2 ∨ w%4=3 := by omega
    rcases (show k%4=1 ∨ k%4=3 by omega) with ko|ko <;>
      rcases (show N%4=1 ∨ N%4=3 by omega) with po|po <;>
      rcases cases4 x with hx|hx|hx|hx <;> rcases cases4 y with hy|hy|hy|hy <;>
      norm_num [ko,po,hx,hy] at xy ⊢

/-- A scaled candidate fits a narrower relative height cap than its lower
multiplier. Both original integer endpoint bounds therefore descend. -/
theorem shrink_window {N r h s c : ℕ} (cp : 0 < c) (win : Window N r (c^2*h) (c*s)) :
    Window N r h s := by
  obtain ⟨pos,cap,lo,hi⟩ := win
  have hpos := Nat.pos_of_mul_pos_left pos
  have cpos := pow_pos cp 2
  have c2 : 1 ≤ c^2 := cpos
  have weight := Nat.mul_le_mul_right h c2
  have den : denominator r (c^2*h) = c^2*denominator r h := by unfold denominator; ring
  rw [den] at hi
  refine ⟨hpos,by omega,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left (c := c^2) _ cpos
    nlinarith only [lo]
  · let D := denominator r h
    have widen : c^2*D+1 ≤ c^2*(D+1) := by nlinarith only [c2]
    have upper := Nat.mul_le_mul_left (4*(c^2*h)*N) (Nat.pow_le_pow_left widen 2)
    apply Nat.le_of_mul_le_mul_left (c := c^6) _ (pow_pos cp 6)
    change ((c*s)*(c^2*D))^2 ≤ 4*(c^2*h)*N*(c^2*D+1)^2 at hi
    change c^6*(s*D)^2 ≤ c^6*(4*h*N*(D+1)^2)
    nlinarith only [hi,upper]

/-- Every scaled hit contracts to a primitive hit in the same search, and
any scale greater than one strictly decreases the multiplier. -/
theorem primitive_descent {N r k z d : ℕ} (odd : N%2 = 1) (cop : k.Coprime N)
    (win : Window N r k z) (row : Row N k z d) :
    ∃ c h s e : ℕ, 0 < c ∧ k=c^2*h ∧ z=c*s ∧ d=c*e ∧
      (s^2).Coprime h ∧ Hit N r h s e ∧ (1<c → h<k) := by
  let c := content z k
  have square : (z^2).gcd k = c^2 := content_square cop row
  have positive := Nat.gcd_pos_of_pos_right (z^2) win.1
  rw [square] at positive
  have cp : 0 < c := Nat.pos_of_ne_zero (by intro zero; simp [zero] at positive)
  obtain ⟨cz,ck,primitive,contract⟩ := normalize (N := N) cp square
  obtain ⟨e,de,reduced⟩ := (contract d).mp row
  let h := k/c^2
  let s := z/c
  have wz : c*s = z := Nat.mul_div_cancel' cz
  have wk : c^2*h = k := Nat.mul_div_cancel' ck
  have lower := shrink_window (N := N) (r := r) (h := h) (s := s) cp (by rwa [wk,wz])
  refine ⟨c,h,s,e,cp,wk.symm,wz.symm,de,primitive,
    ⟨lower,primitive_congruence odd primitive reduced,reduced⟩,?_⟩
  intro strict
  have mult := Nat.mul_lt_mul_of_pos_right
    (show 1 < c^2 by nlinarith only [Nat.pow_le_pow_left (show 2 ≤ c by omega) 2]) lower.1
  simpa only [one_mul,wk] using mult

/-- Every nonprimitive square in this search produces a strictly earlier
primitive square. The lower row occurs at an allowed sum and supplies the
same search with a proper gcd. -/
theorem earlier_of_nonprimitive {p q r k z d : ℕ} (pp : p.Prime) (qp : q.Prime)
    (order : p < q) (ratio : q ≤ 2*p) (rlo : 5 ≤ r) (cube : r^3 ≤ p*q)
    (odd : (p*q)%2=1) (hit : Hit (p*q) r k z d) (improper : ¬ (z^2).Coprime k) :
    ∃ c h s e : ℕ, 1<c ∧ k=c^2*h ∧ z=c*s ∧ d=c*e ∧ h<k ∧
      (s^2).Coprime h ∧ h ∈ primitiveSupport r ∧ Hit (p*q) r h s e ∧
      1 < (s+e).gcd (p*q) ∧ (s+e).gcd (p*q)<p*q := by
  obtain ⟨win,_,row⟩ := hit
  obtain ⟨small,_⟩ := small_coordinates pp.pos order.le ratio rlo cube win row
  have prime_unit {v : ℕ} (vp : v.Prime) (kv : k<v) : k.Coprime v :=
    (vp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt win.1 kv)).symm
  have cop := Nat.coprime_mul_iff_right.mpr ⟨prime_unit pp small,prime_unit qp (small.trans order)⟩
  obtain ⟨c,h,s,e,cp,wk,wz,de,primitive,lower,earlier⟩ := primitive_descent odd cop win row
  have big : 1 < c := by
    apply lt_of_not_ge
    intro le
    have one : c=1 := by omega
    simp only [one,one_pow,one_mul] at wk wz
    exact improper (wz ▸ wk ▸ primitive)
  have tiny := (small_coordinates pp.pos order.le ratio rlo cube lower.1 lower.2.2).2
  obtain ⟨_,_,_,glo,ghi,_⟩ := proper_gcds lower.1.1 tiny lower.2.2
  have supp := (hit_support pp qp order ratio rlo cube lower.1 lower.2.2).2 primitive
  exact ⟨c,h,s,e,big,wk,wz,de,earlier big,primitive,supp,lower,glo,ghi⟩

/-- The ascending search stops at a primitive supported multiplier. Earlier
hits are excluded only when their actual upper linear gcd is proper. -/
theorem first_hit {p q r k z d : ℕ} (pp : p.Prime) (qp : q.Prime) (order : p < q)
    (ratio : q ≤ 2*p) (rlo : 5 ≤ r) (cube : r^3 ≤ p*q) (odd : (p*q)%2=1)
    (hit : Hit (p*q) r k z d)
    (first : ∀ h s e : ℕ, h<k → Hit (p*q) r h s e →
      1 < (s+e).gcd (p*q) → (s+e).gcd (p*q)<p*q → False) :
    (z^2).Coprime k ∧ k ∈ primitiveSupport r := by
  have pr : (z^2).Coprime k := by
    by_contra bad
    obtain ⟨_,h,s,e,_,_,_,_,step,_,_,lower,glo,ghi⟩ :=
      earlier_of_nonprimitive pp qp order ratio rlo cube odd hit bad
    exact first h s e step lower glo ghi
  exact ⟨pr,(hit_support pp qp order ratio rlo cube hit.1 hit.2.2).2 pr⟩

/-- At 2048 bits, the integer cube-root upper inequality alone gives the
small r guard used above. -/
theorem full_width_root {N r : ℕ} (bits : 2^2047 ≤ N) (top : N < (r+1)^3) : 5 ≤ r := by
  by_contra! small
  have ub := Nat.pow_le_pow_left (show r+1 ≤ 5 by omega) 3
  have lb : 5^3 ≤ (2:ℕ)^2047 := calc
    _ ≤ 2^7 := by decide
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by decide)
  exact (not_le_of_gt top) ((ub.trans lb).trans bits)

/-- The full-width specialization needs only the balanced prime promise, the
integer cube-root specification, and the scan's genuine gcd stopping rule. -/
theorem first_hit_full_width {p q r k z d : ℕ} (pp : p.Prime) (qp : q.Prime)
    (order : p < q) (ratio : q ≤ 2*p) (bits : 2^2047 ≤ p*q)
    (cube : r^3 ≤ p*q) (top : p*q < (r+1)^3) (hit : Hit (p*q) r k z d)
    (first : ∀ h s e : ℕ, h<k → Hit (p*q) r h s e →
      1 < (s+e).gcd (p*q) → (s+e).gcd (p*q)<p*q → False) :
    (z^2).Coprime k ∧ k ∈ primitiveSupport r := by
  have rlo := full_width_root bits top
  have pbig : 2 < p := by
    apply lt_of_not_ge
    intro short
    have ub := Nat.mul_le_mul short (show q ≤ 4 by omega)
    have lb := (Nat.pow_le_pow_left rlo 3).trans cube
    omega
  have po := pp.odd_of_ne_two pbig.ne'
  have qo := qp.odd_of_ne_two (pbig.trans order).ne'
  exact first_hit pp qp order ratio rlo cube (Nat.odd_iff.mp (po.mul qo)) hit first

end PrimeFactors.QuotientStripMultiplierSupport
