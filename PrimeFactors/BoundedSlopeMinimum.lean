import PrimeFactors.ProjectedResidualOrdering

/-! Check a best approximation of the second kind for a rational `s/m`,
using two consecutive denominator/remainder pairs. Membership modulo `m`,
the determinant, signs and denominator cutoff form the entire certificate.
One can supply the certificate without trusting its continued-fraction generator. -/
namespace PrimeFactors.BoundedSlopeMinimum

/-- The first row is admissible. A zero first remainder already certifies a
minimum; otherwise a second lattice row must straddle the cutoff, have
opposite error sign, and span a fundamental parallelogram with the first. -/
def check (m s K a t b u : ℤ) : Bool :=
  decide (0<m ∧ 0<a ∧ a≤K ∧ m ∣ a*s-t ∧ (t=0 ∨
    (K<b ∧ m ∣ b*s-u ∧ t*u≤0 ∧ (a*u-b*t=m ∨ a*u-b*t= -m))))

/-- Determinant `±m` gives integral coordinates for every congruent row. -/
theorem coordinates {m s a t b u c v : ℤ} (mp : 0<m)
    (first : m ∣ a*s-t) (next : m ∣ b*s-u) (row : m ∣ c*s-v)
    (unit : a*u-b*t=m ∨ a*u-b*t= -m) :
    ∃ x y : ℤ, c=x*a+y*b ∧ v=x*t+y*u := by
  obtain ⟨A,hA⟩ := first
  obtain ⟨B,hB⟩ := next
  obtain ⟨C,hC⟩ := row
  have d₁ : m ∣ c*u-b*v := ⟨b*C-c*B,by linear_combination b*hC-c*hB⟩
  have d₂ : m ∣ a*v-c*t := ⟨c*A-a*C,by linear_combination c*hA-a*hC⟩
  have lift (z : ℤ) (hz : m ∣ z) : a*u-b*t ∣ z := by
    rcases unit with eq|eq <;> simpa only [eq,neg_dvd] using hz
  obtain ⟨x,hx⟩ := lift _ d₁
  obtain ⟨y,hy⟩ := lift _ d₂
  have dn : a*u-b*t ≠ 0 := by rcases unit with eq|eq <;> omega
  have cEq : (a*u-b*t)*(c-(x*a+y*b))=0 := by linear_combination a*hx+b*hy
  have vEq : (a*u-b*t)*(v-(x*t+y*u))=0 := by linear_combination t*hx+u*hy
  exact ⟨x,y,sub_eq_zero.mp ((mul_eq_zero.mp cEq).resolve_left dn),
    sub_eq_zero.mp ((mul_eq_zero.mp vEq).resolve_left dn)⟩

/-- A positive first coordinate strictly below `b` cannot be a multiple of
`b`, and the two basis coefficients cannot have the same strict sign. -/
private theorem coefficient_signs {a b c x y : ℤ} (ap : 0<a) (cp : 0<c) (cap : c<b)
    (eq : c=x*a+y*b) : x≠0 ∧ x*y≤0 := by
  have bp := cp.trans cap
  constructor
  · rintro rfl
    simp only [zero_mul,zero_add] at eq
    rcases le_or_gt y 0 with yn|yp
    · have h := mul_nonpos_of_nonpos_of_nonneg yn bp.le
      omega
    · have h := mul_le_mul_of_nonneg_right (by omega : 1≤y) bp.le
      linarith only [h,eq,cap]
  · by_contra! h
    rcases mul_pos_iff.mp h with ⟨xp,yp⟩|⟨xn,yn⟩
    · have first := mul_nonneg xp.le ap.le
      have next := mul_le_mul_of_nonneg_right (by omega : 1≤y) bp.le
      linarith only [first,next,eq,cap]
    · have first := mul_nonpos_of_nonpos_of_nonneg xn.le ap.le
      have next := mul_nonpos_of_nonpos_of_nonneg yn.le bp.le
      linarith only [first,next,eq,cp]

/-- A checked certificate proves a global minimum over all allowed denominators
and every signed representative of each remainder. The minimum may be tied. -/
theorem minimum {m s K a t b u : ℤ} (ok : check m s K a t b u=true) {c v : ℤ}
    (cp : 0<c) (cap : c≤K) (row : m ∣ c*s-v) : |t|≤|v| := by
  simp only [check,decide_eq_true_eq] at ok
  obtain ⟨mp,ap,_,first,zero|⟨nextCap,next,opposite,unit⟩⟩ := ok
  · simp [zero]
  obtain ⟨x,y,cEq,vEq⟩ := coordinates mp first next row unit
  obtain ⟨xn,different⟩ := coefficient_signs ap cp (cap.trans_lt nextCap) cEq
  have same : 0≤(x*t)*(y*u) := by
    have h := mul_nonneg_of_nonpos_of_nonpos different opposite
    nlinarith only [h]
  have survive : (x*t)^2≤v^2 := by rw [vEq]; nlinarith only [same,sq_nonneg (y*u)]
  have lx : 1≤|x| := by have := abs_pos.mpr xn; omega
  calc
    |t| ≤ |x*t| := by rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right lx (abs_nonneg t)
    _ ≤ |v| := sq_le_sq.mp survive

private theorem congruent_iff {m a : ℕ} {s t : ℤ} :
    (m:ℤ) ∣ a*s-t ↔ (t:ZMod m)=(a:ZMod m)*(s:ZMod m) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [sub_eq_zero,eq_comm]

/-- A checked first row is admissible and attains the least projected level. -/
theorem checked_minimum {K m a : ℕ} {s t b u : ℤ} (ok : check m s K a t b u=true) :
    ProjectedResidualOrdering.Admissible K (s:ZMod m) (a,t) ∧
      ∀ r, ProjectedResidualOrdering.Admissible K (s:ZMod m) r → t.natAbs≤r.2.natAbs := by
  have passed := ok
  simp only [check,decide_eq_true_eq] at passed
  obtain ⟨_,ap,ac,cong,_⟩ := passed
  refine ⟨⟨by omega,by exact_mod_cast ac,congruent_iff.mp cong⟩,?_⟩
  rintro ⟨c,v⟩ ⟨cp,cap,member⟩
  dsimp only at cp cap member ⊢
  rw [← Nat.cast_le (α:=ℤ),Int.natCast_natAbs,Int.natCast_natAbs]
  exact minimum ok (by omega : 0<(c:ℤ)) (by exact_mod_cast cap) (congruent_iff.mpr member)

/-- The certificate supplies the least attained level to the two-row comparison
for the actual residual `|Nv−cj²|`. Its minimizer is global over admissible rows. -/
theorem checked_level {N j K m a : ℕ} {s t b u : ℤ}
    (ok : check m s K a t b u=true) (large : 2*K*j^2<N) (short : K<m)
    (unit : IsUnit (s:ZMod m)) :
    ∃ r∈ProjectedResidualOrdering.level K (s:ZMod m) t.natAbs, ∀ v,
      ProjectedResidualOrdering.Admissible K (s:ZMod m) v →
        ProjectedResidualOrdering.residual N j r≤ProjectedResidualOrdering.residual N j v := by
  obtain ⟨ad,least⟩ := checked_minimum ok
  exact ProjectedResidualOrdering.shortest_level large short unit
    ⟨(a,t),(ProjectedResidualOrdering.mem_level short unit).mpr ⟨ad,rfl⟩⟩ least

/-- For `2K<m` the certified row itself is the unique minimum of the true residual. -/
theorem checked_unique {N j K m a : ℕ} {s t b u : ℤ}
    (ok : check m s K a t b u=true) (large : 2*K*j^2<N) (narrow : 2*K<m)
    (unit : IsUnit (s:ZMod m)) {v : ProjectedResidualOrdering.Row}
    (ad : ProjectedResidualOrdering.Admissible K (s:ZMod m) v) (ne : (a,t)≠v) :
    ProjectedResidualOrdering.residual N j (a,t) < ProjectedResidualOrdering.residual N j v := by
  obtain ⟨first,least⟩ := checked_minimum ok
  exact ProjectedResidualOrdering.unique_shortest large narrow unit first least ad ne

/-- The Euclidean algorithm for `17/43` gives `(3,8)`, `(5,−1)`, `(43,0)`.
The last certificate needs only the zero-error row. -/
theorem controls : check 43 17 4 3 8 5 (-1)=true ∧
    check 43 17 12 5 (-1) 43 0=true ∧ check 43 17 43 43 0 0 0=true ∧
    check 43 17 5 3 8 5 (-1)=false := by decide

end PrimeFactors.BoundedSlopeMinimum
