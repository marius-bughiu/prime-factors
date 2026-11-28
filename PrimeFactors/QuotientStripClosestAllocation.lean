import PrimeFactors.QuotientStripAllocationRange
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Find

/-!
# A cutoff from the closest coprime factor pair of the multiplier

Among all coprime allocations of a positive multiplier `k`, choose the pair
`A ≥ B` with greatest smaller member. Every larger member is then at least
`A`. If `A L² ≥ BN`, assigning that larger member to a factor at least `L`
already puts it beyond the stationary point. A single product comparison
can exclude an entire prefix of primitive traces.
-/

namespace PrimeFactors.QuotientStripClosestAllocation

/-- Certificate for an implementation which finds the nearest pair by any method. -/
structure BestPair (k A B : ℕ) : Prop where
  product : A*B = k
  coprime : A.Coprime B
  ordered : B ≤ A
  greatest : ∀ c d : ℕ, c*d = k → c.Coprime d → d ≤ c → d ≤ B

private def unitaryTest (k b : ℕ) : Bool :=
  (k % b == 0) && (b.gcd (k/b) == 1)

private def greatestBelow (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => match unitaryTest k (n+1) with
    | true => n+1
    | false => greatestBelow k n

private theorem greatestBelow_eq (k n : ℕ) :
    greatestBelow k n = Nat.findGreatest (fun b => b ∣ k ∧ b.Coprime (k/b)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [greatestBelow,Nat.findGreatest_succ]
    have spec : unitaryTest k (n+1) = true ↔ (n+1) ∣ k ∧ (n+1).Coprime (k/(n+1)) := by
      simp [unitaryTest,Nat.dvd_iff_mod_eq_zero,Nat.Coprime]
    cases t : unitaryTest k (n+1) with
    | true => rw [if_pos (spec.mp t)]
    | false =>
      have no : ¬ ((n+1) ∣ k ∧ (n+1).Coprime (k/(n+1))) :=
        fun h => Bool.noConfusion (t.symm.trans (spec.mpr h))
      rw [if_neg no,ih]

/-- Reference computation. Search only the smaller coefficient, up to √k. -/
def closestSmall (k : ℕ) : ℕ := greatestBelow k k.sqrt

theorem computed_pair {k : ℕ} (kp : 0 < k) :
    BestPair k (k / closestSmall k) (closestSmall k) := by
  rw [closestSmall,greatestBelow_eq]
  let P := fun b : ℕ => b ∣ k ∧ b.Coprime (k/b)
  have one : 1 ≤ k.sqrt := Nat.le_sqrt.mpr (by omega)
  have witness : P 1 := ⟨one_dvd _,Nat.coprime_one_left _⟩
  have spec := Nat.findGreatest_spec (P := P) one witness
  have bp := Nat.le_findGreatest (P := P) one witness
  have bound := Nat.findGreatest_le (P := P) k.sqrt
  refine ⟨Nat.div_mul_cancel spec.1,spec.2.symm,
    (Nat.le_div_iff_mul_le bp).mpr (Nat.le_sqrt.mp bound),?_⟩
  intro c d coeff cop sorted
  have dpos : 0 < d := Nat.pos_of_mul_pos_left (coeff ▸ kp)
  apply Nat.le_findGreatest (P := P)
  · apply Nat.le_sqrt.mpr
    exact (Nat.mul_le_mul_right d sorted).trans_eq coeff
  · refine ⟨coeff ▸ dvd_mul_left ..,?_⟩
    simpa only [← coeff,Nat.mul_div_cancel _ dpos] using cop.symm

/-- A certified prime power at least as large as its coprime cofactor must
be wholly on one side of every allocation. No search over divisors is needed. -/
theorem dominant_prime_power {A B : ℕ} (pp : IsPrimePow A) (cop : A.Coprime B)
    (order : B ≤ A) : BestPair (A*B) A B := by
  refine ⟨rfl,cop,order,?_⟩
  intro c d weights unit dc
  have dvd : A ∣ c*d := weights ▸ dvd_mul_right ..
  rcases (unit.isPrimePow_dvd_mul pp).mp dvd with ac | ad
  · by_cases cp : c = 0
    · omega
    have ac' := Nat.le_of_dvd (Nat.pos_of_ne_zero cp) ac
    have ap := pp.pos
    apply Nat.le_of_mul_le_mul_left (c := A) _ ap
    exact (Nat.mul_le_mul_right d ac').trans_eq weights
  · by_cases dp : d = 0
    · omega
    have ac' := (Nat.le_of_dvd (Nat.pos_of_ne_zero dp) ad).trans dc
    apply Nat.le_of_mul_le_mul_left (c := A) _ pp.pos
    exact (Nat.mul_le_mul_right d ac').trans_eq weights

private theorem positive_pair {k A B : ℕ} (best : BestPair k A B) (kp : 0 < k) :
    0 < A ∧ 0 < B := by
  have prod := best.product ▸ kp
  exact ⟨Nat.pos_of_mul_pos_right prod,Nat.pos_of_mul_pos_left prod⟩

private theorem large_member {k A B c d : ℕ} (best : BestPair k A B) (kp : 0 < k)
    (coeff : c*d = k) (unit : c.Coprime d) (sorted : d ≤ c) : A ≤ c := by
  have dB := best.greatest c d coeff unit sorted
  have bp := (positive_pair best kp).2
  by_contra! short
  have smaller := (Nat.mul_le_mul_left c dB).trans_lt (Nat.mul_lt_mul_of_pos_right short bp)
  exact (ne_of_lt smaller) (coeff.trans best.product.symm)

/-- With fixed positive product, the sum increases with its larger coordinate. -/
private theorem larger_sum {x y r t : ℝ} (xp : 0 < x) (tr : t ≤ r) (rx : r ≤ x)
    (prod : x*y = r*t) : r+t ≤ x+y := by
  by_contra! short
  nlinarith only [prod,mul_pos xp (sub_pos.mpr short),
    mul_nonneg (sub_nonneg.mpr rx) (sub_nonneg.mpr (tr.trans rx))]

/-- Real version of the cutoff. The larger weight may be attached to either
coordinate, and both coordinates are bounded below by L. -/
theorem relaxation_cutoff {k A B a b : ℕ} {p q N L : ℝ}
    (best : BestPair k A B) (kp : 0 < k) (coeff : a*b = k) (unit : a.Coprime b)
    (Lp : 0 < L) (lp : L ≤ p) (lq : L ≤ q) (prod : p*q = N)
    (active : B*N ≤ A*L^2) :
    A*L^2 + B*N ≤ L*(a*p + b*q) := by
  have bound (c d : ℕ) (x y : ℝ) (cd : c*d = k) (cop : c.Coprime d)
      (sort : d ≤ c) (xl : L ≤ x) (xy : x*y = N) :
      A*L^2 + B*N ≤ L*(c*x + d*y) := by
    have Ac : (A:ℝ) ≤ c := by exact_mod_cast large_member best kp cd cop sort
    have cp : 0 < (c:ℝ) := lt_of_lt_of_le (by exact_mod_cast (positive_pair best kp).1) Ac
    have xp : 0 < x := Lp.trans_le xl
    have lower := mul_le_mul Ac xl Lp.le cp.le
    have rx : A*L^2 ≤ (c:ℝ)*x*L := by nlinarith only [mul_le_mul_of_nonneg_right lower Lp.le]
    have wt : (c:ℝ)*d = (A:ℝ)*B := by exact_mod_cast (cd.trans best.product.symm)
    have same : ((c:ℝ)*x*L)*(d*y*L) = (A*L^2)*(B*N) := by
      calc
        _ = ((c:ℝ)*d)*(x*y)*L^2 := by ring
        _ = _ := by rw [wt,xy]; ring
    have sum := larger_sum (by positivity : 0 < (c:ℝ)*x*L) active rx same
    linarith only [sum]
  rcases le_total b a with sort | sort
  · exact bound a b p q coeff unit sort lp prod
  · simpa only [add_comm] using bound b a q p
      ((Nat.mul_comm b a).trans coeff) unit.symm sort lq ((mul_comm q p).trans prod)

/-- Heights admitted when the only information about the unknown real factors
is their product, order and common lower bound. Integrality is imposed on the
weights and their allocation is primitive. -/
def heights (k : ℕ) (N L : ℝ) : Set ℝ :=
  {z | ∃ (a b : ℕ) (p q : ℝ), a*b = k ∧ a.Coprime b ∧
    L ≤ p ∧ p ≤ q ∧ p*q = N ∧ z = a*p + b*q}

/-- When the cutoff is active, its endpoint is the exact least height in the
relaxation. The closest allocation attains it at p=L. -/
theorem least_active {k A B : ℕ} {N L : ℝ} (best : BestPair k A B) (kp : 0 < k)
    (Lp : 0 < L) (feasible : L^2 ≤ N) (active : B*N ≤ A*L^2) :
    IsLeast (heights k N L) ((A*L^2+B*N)/L) := by
  constructor
  · refine ⟨A,B,L,N/L,best.product,best.coprime,le_rfl,?_,?_,?_⟩
    · apply (le_div_iff₀ Lp).mpr
      simpa only [pow_two] using feasible
    · field_simp
    · field_simp; ring
  · rintro _ ⟨a,b,p,q,wt,unit,lp,order,prod,rfl⟩
    apply (div_le_iff₀ Lp).mpr
    simpa only [mul_comm L] using
      relaxation_cutoff best kp wt unit Lp lp (lp.trans order) prod active

/-- When the cutoff is inactive, the closest allocation attains the ordinary
square threshold. No stronger lower bound follows from this real relaxation. -/
theorem least_stationary {k A B : ℕ} {N L : ℝ} (best : BestPair k A B) (kp : 0 < k)
    (Lp : 0 < L) (Np : 0 < N) (inactive : A*L^2 ≤ B*N) :
    IsLeast (heights k N L) (2*Real.sqrt (k*N)) := by
  let r := Real.sqrt ((k:ℝ)*N)
  have Kpos : 0 < (k:ℝ) := by exact_mod_cast kp
  have rp : 0 < r := Real.sqrt_pos.mpr (mul_pos Kpos Np)
  have rs : r^2 = (k:ℝ)*N := Real.sq_sqrt (mul_pos Kpos Np).le
  obtain ⟨apos,bpos⟩ := positive_pair best kp
  have ap : 0 < (A:ℝ) := by exact_mod_cast apos
  have bp : 0 < (B:ℝ) := by exact_mod_cast bpos
  have wt : (A:ℝ)*B = k := by exact_mod_cast best.product
  constructor
  · refine ⟨A,B,r/A,r/B,best.product,best.coprime,?_,?_,?_,?_⟩
    · apply (le_div_iff₀ ap).mpr
      apply (sq_le_sq₀ (mul_nonneg Lp.le ap.le) rp.le).mp
      calc
        _ = (A:ℝ)*(A*L^2) := by ring
        _ ≤ (A:ℝ)*(B*N) := mul_le_mul_of_nonneg_left inactive ap.le
        _ = r^2 := by rw [rs,←wt]; ring
    · exact div_le_div_of_nonneg_left rp.le bp (by exact_mod_cast best.ordered)
    · rw [div_mul_div_comm, div_eq_iff (mul_pos ap bp).ne',wt]
      nlinarith only [rs]
    · change 2*r = _
      field_simp; ring
  · rintro _ ⟨a,b,p,q,coeff,_,lp,pq,prod,rfl⟩
    have coeff' : (a:ℝ)*b = k := by exact_mod_cast coeff
    have p0 := (Lp.trans_le lp).le
    have q0 := p0.trans pq
    change 2*r ≤ _
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have same : ((a:ℝ)*p)*((b:ℝ)*q) = r^2 := by
      calc
        _ = ((a:ℝ)*b)*(p*q) := by ring
        _ = r^2 := by rw [coeff',prod,rs]
    nlinarith only [same,sq_nonneg ((a:ℝ)*p-b*q)]

private theorem repeated_allocation {p k z d : ℕ} (pp : p.Prime) (kp : 0 < k)
    (small : z < p*p) (prim : (z^2).Coprime k)
    (row : QuotientStripGlobalSquare.Row (p*p) k z d) :
    ∃ a b : ℕ, a*b = k ∧ a.Coprime b ∧ z = a*p+b*p := by
  obtain ⟨x,y,xp,yp,sum,prod⟩ :=
    QuotientStripGlobalSquare.positive_pair (Nat.mul_pos pp.pos pp.pos) kp row
  have alloc {X Y : ℕ} (pos : 0 < Y) (cap : Y < p*p) (mult : X*Y = k*(p*p)) :
      p ∣ X := by
    by_contra bad
    have cop := (pp.coprime_iff_not_dvd.mpr bad).pow_left 2
    have power : p^2 ∣ X*Y := by rw [mult,pow_two]; exact dvd_mul_left ..
    have within : Y < p^2 := by simpa [pow_two] using cap
    exact (Nat.not_dvd_of_pos_of_lt pos within) (cop.dvd_of_dvd_mul_left power)
  obtain ⟨a,rfl⟩ := alloc yp (by omega) prod
  obtain ⟨b,rfl⟩ := alloc xp (by omega) ((Nat.mul_comm ..).trans prod)
  have wt : a*b = k := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos pp.pos pp.pos)
    calc
      (p*p)*(a*b) = (p*a)*(p*b) := by ring
      _ = k*(p*p) := prod
      _ = (p*p)*k := Nat.mul_comm ..
  have tr : z = a*p+b*p := by rw [←sum]; ring
  exact ⟨a,b,wt,QuotientStripAllocationRange.primitive_allocation prim wt.symm tr,tr⟩

/-- One cutoff for every primitive global square below N, independent of
which weights and block emitted its label. -/
theorem square_cutoff {p q k A B L z d : ℕ} (best : BestPair k A B)
    (pp : p.Prime) (qp : q.Prime) (order : p ≤ q) (kp : 0 < k)
    (Lp : 0 < L) (lp : L ≤ p) (small : z < p*q) (primitive : (z^2).Coprime k)
    (active : B*(p*q) ≤ A*L^2) (row : QuotientStripGlobalSquare.Row (p*q) k z d) :
    A*L^2 + B*(p*q) ≤ L*z := by
  have alloc : ∃ a b : ℕ, a*b = k ∧ a.Coprime b ∧ z = a*p+b*q := by
    rcases order.lt_or_eq with lt | rfl
    · obtain ⟨a,b,wt,cop,trace,_,_⟩ := QuotientStripAllocationRange.eligible_allocation
        (U := p) (s := z) (h := z) (C := z) pp qp lt.ne kp small primitive lp le_rfl
        le_rfl le_rfl (by omega) row
      exact ⟨a,b,wt.symm,cop,trace⟩
    · exact repeated_allocation pp kp small primitive row
  obtain ⟨a,b,wt,cop,trace⟩ := alloc
  rw [trace]
  exact_mod_cast relaxation_cutoff (p := (p:ℝ)) (q := (q:ℝ)) (N := (p:ℝ)*q)
    (L := (L:ℝ)) best kp wt cop (by exact_mod_cast Lp) (by exact_mod_cast lp)
    (by exact_mod_cast lp.trans order) rfl (by exact_mod_cast active)

/-- After normalization the 24-bit control has multiplier 3. The public
lower bound 2851 on the smaller factor excludes every primitive trace below
12648, including 11836, which came from raw trace 23672 at multiplier 12. -/
theorem control_prefix {p q z d : ℕ} (pp : p.Prime) (qp : q.Prime) (order : p < q)
    (prod : p*q = 11673331) (partner : q ≤ 4095) (low : z < 12648)
    (prim : (z^2).Coprime 3) : ¬ QuotientStripGlobalSquare.Row 11673331 3 z d := by
  have lp : 2851 ≤ p := by
    by_contra! short
    have := Nat.mul_le_mul (show p ≤ 2850 by omega) partner
    omega
  intro row
  rw [←prod] at row
  have best : BestPair 3 3 1 := computed_pair (k := 3) (by decide)
  have cutoff := square_cutoff best pp qp order.le (by decide) (L := 2851) (by decide) lp
    (by omega) prim (by rw [prod]; decide) row
  rw [prod] at cutoff
  omega

theorem control_raw (d : ℕ) : ¬ QuotientStripGlobalSquare.Row 11673331 12 23672 d := by
  intro row
  obtain ⟨e,_,reduced⟩ := (QuotientStripGlobalSquare.normalize (N := 11673331)
    (k := 12) (z := 23672) (c := 2) (by decide) (by decide)).2.2.2 d |>.mp row
  exact control_prefix (z := 11836) (d := e) (p := 3089) (q := 3779) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) reduced

end PrimeFactors.QuotientStripClosestAllocation
