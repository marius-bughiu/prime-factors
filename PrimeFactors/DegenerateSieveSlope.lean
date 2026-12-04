import PrimeFactors.CollisionVertexLift

/-! A stationary slope `s=1+Mc` at modulus `rM` can force all short rows
to have leading coefficient zero modulo `r`. For primitive approximants, at
any such prime component the baby-label polynomial is a bijective affine map.
This bounds what the quadratic-image sieve can exclude on that component for
this choice of slope and denominator cap. -/
namespace PrimeFactors.DegenerateSieveSlope
open QuadraticCollisionRows

/-- The row's signed error is an integer representative of `as mod rM`. -/
def Row (r M c a t : ℤ) := r*M ∣ a*(1+M*c)-t

/-- On the `j=1` lane the public input forces the structured slope if `N≡1`
modulo `M`, fails that congruence at `r`, and `s` is an inverse modulo `rM`. -/
theorem inverse_shape {r : ℕ} [Fact r.Prime] {N M s : ℤ} (companion : M ∣ N-1)
    (different : ¬(r:ℤ) ∣ N-1) (inverse : (r:ℤ)*M ∣ N*s-1) :
    ∃ c : ℤ, s=1+M*c ∧ IsCoprime (r:ℤ) c := by
  obtain ⟨v,hv⟩ := companion
  obtain ⟨u,hu⟩ := inverse
  let c := (r:ℤ)*u-v*s
  have eq : s=1+M*c := by dsimp [c]; linear_combination hu-s*hv
  refine ⟨c,eq,?_⟩
  apply ((Nat.prime_iff_prime_int.mp (Fact.out : r.Prime)).irreducible.isCoprime_or_dvd c).resolve_right
  rintro ⟨d,hd⟩
  exact different ⟨M*u-N*M*d,by linear_combination hu-N*eq-N*M*hd⟩

/-- The possible errors are exactly `a+Mh`, with `h≡ac mod r`. -/
theorem parameter {r M c a t : ℤ} : Row r M c a t ↔ ∃ h : ℤ, t=a+M*h ∧ r ∣ a*c-h := by
  constructor
  · rintro ⟨e,he⟩
    exact ⟨a*c-r*e,by linear_combination -he,e,by ring⟩
  · rintro ⟨h,hh,e,he⟩
    exact ⟨e,by linear_combination M*he-hh⟩

private theorem far {M a t h K : ℤ} (mp : 0<M) (ap : 0<a) (cap : a≤K)
    (eq : t=a+M*h) (nz : h≠0) : M-K≤|t| := by
  rcases lt_or_gt_of_ne nz with hn|hp
  · have mul := mul_le_mul_of_nonneg_left (by omega : h≤ -1) mp.le
    have bound := neg_abs_le t
    linarith only [mul,eq,cap,bound]
  · have mul := mul_le_mul_of_nonneg_left (by omega : 1≤h) mp.le
    have bound := le_abs_self t
    linarith only [mul,eq,ap,cap,bound]

/-- A nonzero leading coefficient at `r` costs at least `M−K` in projected error. -/
theorem nondegenerate_bound {r M c a t K : ℤ} (mp : 0<M) (unit : IsCoprime r c)
    (ap : 0<a) (cap : a≤K) (usable : ¬r ∣ a) (row : Row r M c a t) : M-K≤|t| := by
  obtain ⟨h,eq,cong⟩ := parameter.mp row
  apply far mp ap cap eq
  rintro rfl
  exact usable (unit.dvd_of_dvd_mul_right (by simpa using cong))

/-- Inside the short interval the full menu consists of multiples of `(r,r)`. -/
theorem short_iff {r M c a t K : ℤ} (mp : 0<M) (unit : IsCoprime r c)
    (ap : 0<a) (cap : a≤K) (short : |t|<M-K) : Row r M c a t ↔ t=a ∧ r ∣ a := by
  constructor
  · intro row
    obtain ⟨h,eq,cong⟩ := parameter.mp row
    have zero : h=0 := by_contra fun nz => (not_le_of_gt short) (far mp ap cap eq nz)
    subst h
    exact ⟨by simpa using eq,unit.dvd_of_dvd_mul_right (by simpa using cong)⟩
  · rintro ⟨rfl,dvd⟩
    exact parameter.mpr ⟨0,by ring,by simpa using dvd.mul_right c⟩

/-- When `r≤K` and `r<M−K`, the unique row with `|t|≤r` is `(r,r)`. -/
theorem unique_minimum {r M c K : ℤ} (rp : 0<r) (cap : r≤K) (gap : r<M-K)
    (unit : IsCoprime r c) : r≤K ∧ Row r M c r r ∧
      ∀ a t : ℤ, 0<a → a≤K → Row r M c a t → |t|≤r → a=r ∧ t=r := by
  refine ⟨cap,⟨c,by ring⟩,?_⟩
  intro a t ap ac row size
  obtain ⟨same,dvd⟩ := (short_iff (by omega) unit ap ac (size.trans_lt gap)).mp row
  have low := Int.le_of_dvd ap dvd
  rw [same,abs_of_pos ap] at size
  omega

/-- The best row with nonzero leading coefficient at `r` is obtained on the
line `h=−1`, by taking the last allowed `a` in the class `ac≡−1 mod r`. -/
theorem usable_minimum {r M c K A : ℤ} (rp : 1<r) (cap : K<M) (unit : IsCoprime r c)
    (ap : 0<A) (ac : A≤K) (classA : r ∣ A*c+1)
    (last : ∀ a : ℤ, 0<a → a≤K → r ∣ a*c+1 → a≤A) :
    Row r M c A (A-M) ∧ ¬r ∣ A ∧ |A-M|=M-A ∧
      ∀ a t : ℤ, 0<a → a≤K → ¬r ∣ a → Row r M c a t → M-A≤|t| := by
  refine ⟨parameter.mpr ⟨-1,by ring,by simpa using classA⟩,?_,by rw [abs_of_neg (by omega)]; ring,?_⟩
  · intro div
    have one : r ∣ 1 := (dvd_add_right (div.mul_right c)).mp classA
    have := Int.le_of_dvd (by decide : (0:ℤ)<1) one
    omega
  · intro a t aPos aCap usable row
    obtain ⟨h,eq,cong⟩ := parameter.mp row
    have mp : 0<M := by omega
    obtain neg|zero|pos := lt_trichotomy h 0
    · by_cases edge : h= -1
      · subst h
        have lim := last a aPos aCap (by simpa using cong)
        have bound := neg_abs_le t
        linarith only [lim,eq,bound]
      · have mul := mul_le_mul_of_nonneg_left (by omega : h≤ -2) mp.le
        have bound := neg_abs_le t
        linarith only [mul,eq,bound,cap,aCap,ap]
    · subst h
      exact (usable (unit.dvd_of_dvd_mul_right (by simpa using cong))).elim
    · have mul := mul_le_mul_of_nonneg_left (by omega : 1≤h) mp.le
      have bound := le_abs_self t
      linarith only [mul,eq,aPos,ap,bound]

/-- Consecutive denominator/error pairs with determinant `±m` certify
coprimality of the first denominator with its approximation numerator. -/
theorem primitive_of_neighbors {m s a t b u e f : ℤ} (mn : m≠0)
    (first : m*e=a*s-t) (next : m*f=b*s-u) (det : a*u-b*t=m ∨ a*u-b*t= -m) : IsCoprime a e := by
  rcases det with d|d
  · refine ⟨-f,b,mul_left_cancel₀ mn ?_⟩
    linear_combination b*first-a*next+d
  · refine ⟨f,-b,mul_left_cancel₀ mn ?_⟩
    linear_combination a*next-b*first-d

/-- Express `w` through the public slope lift and the approximation numerator. -/
theorem projected_identity {N m j s k a t e w : ℤ} (mn : m≠0) (slope : m*k=N*s-j^2)
    (error : m*e=a*s-t) (proj : m*w=N*t-a*j^2) : w=a*k-N*e := by
  apply mul_left_cancel₀ mn
  linear_combination proj-a*slope+N*error

/-- The selected row `(r,r)` on `j=1` has `Mw=N−1`. If `N≠1 (mod r)`
then `w` is nonzero at `r`, and the linear coefficient is `−w` there. -/
theorem selected_linear {r : ℕ} [Fact r.Prime] {N M b c : ℤ} (different : ¬(r:ℤ) ∣ N-1)
    (row : Encodes N (r*M) 1 r b c r) :
    let w := (r:ℤ)*M*c-b
    M*w=N-1 ∧ (w:ZMod r)≠0 ∧ (b:ZMod r)= -(w:ZMod r) := by
  intro w
  have rn : (r:ℤ)≠0 := by exact_mod_cast (Fact.out : r.Prime).ne_zero
  have proj := QuadraticCollisionRows.projected_coordinate row
  have eq : M*w=N-1 := by
    apply mul_left_cancel₀ rn
    dsimp [w]; linear_combination proj
  refine ⟨eq,?_,?_⟩
  · intro wz
    obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp wz
    exact different ⟨M*u,by linear_combination -eq+M*hu⟩
  · simp [w]

/-- At every prime `r|m` dividing a primitive row's leading coefficient,
its linear coefficient satisfies `j b = N e` modulo `r` and is a unit. -/
theorem linear_unit {r : ℕ} [Fact r.Prime] {N m j s k a b c t e : ℤ}
    (mn : m≠0) (rm : (r:ℤ) ∣ m) (ra : (r:ℤ) ∣ a) (Nunit : (N:ZMod r)≠0)
    (prim : IsCoprime a e) (slope : m*k=N*s-j^2) (error : m*e=a*s-t)
    (row : Encodes N m j a b c t) :
    (j:ZMod r)*b=(N:ZMod r)*e ∧ (b:ZMod r)≠0 := by
  have mz := (ZMod.intCast_zmod_eq_zero_iff_dvd m r).mpr rm
  have az := (ZMod.intCast_zmod_eq_zero_iff_dvd a r).mpr ra
  have proj := QuadraticCollisionRows.projected_coordinate row
  have w := projected_identity mn slope error proj
  have f := congrArg (fun z : ℤ => (z:ZMod r)) w
  push_cast at f; rw [mz,az,zero_mul,zero_mul] at f
  have eq : (j:ZMod r)*b=(N:ZMod r)*e := by linear_combination -f
  refine ⟨eq,?_⟩
  obtain ⟨v,u,bez⟩ := prim
  have en : (e:ZMod r)≠0 := by
    intro ez
    have h := congrArg (fun z : ℤ => (z:ZMod r)) bez
    simp [az,ez] at h
  intro bz
  exact mul_ne_zero Nunit en (by rwa [bz,mul_zero,eq_comm] at eq)

/-- All residues occur for the local quadratic-label function on a primitive
degenerate row, because its surviving affine coefficient is invertible. -/
theorem affine_bijective {r : ℕ} [Fact r.Prime] {N m j s k a b c t e : ℤ}
    (mn : m≠0) (rm : (r:ℤ) ∣ m) (ra : (r:ℤ) ∣ a) (Nunit : (N:ZMod r)≠0)
    (junit : (j:ZMod r)≠0) (prim : IsCoprime a e) (slope : m*k=N*s-j^2)
    (error : m*e=a*s-t) (row : Encodes N m j a b c t) : Function.Bijective
      (fun x : ZMod r => ((a:ZMod r)*x^2+b*x+c)/j) := by
  have bn := (linear_unit mn rm ra Nunit prim slope error row).2
  have az := (ZMod.intCast_zmod_eq_zero_iff_dvd a r).mpr ra
  simp only [az,zero_mul,zero_add]
  constructor
  · intro x y eq
    exact mul_left_cancel₀ bn (add_right_cancel ((div_left_inj' junit).mp eq))
  · intro y
    refine ⟨(y*j-c)/b,?_⟩
    dsimp; field_simp [bn,junit]

/-- The supplied 50-bit product is on the `j=1` lane at its factor 30011801.
At `r=7,M=221,K=39`, the best usable denominator 36 has signed remainder −185. -/
theorem control : (30011801:ℕ)*30089593=903042877286993 ∧ (30011801:ℕ)%1547=1 ∧
    (903042877286993:ℤ)*1327%1547=1 ∧ 1327=(1:ℤ)+221*6 ∧ Row 7 221 6 7 7 ∧
    Row 7 221 6 36 (-185) ∧ (320:ℤ)%7=5 ∧ Encodes 903042877286993 1547 1 7 320 2641348976 7 ∧
    (∀ a t : ℤ, 0<a → a≤39 → ¬(7:ℤ) ∣ a → Row 7 221 6 a t → 185≤|t|) := by
  refine ⟨by decide,by decide,by decide,by decide,⟨6,by decide⟩,⟨31,by decide⟩,by decide,by norm_num [Encodes],?_⟩
  exact (usable_minimum (r:=7) (M:=221) (c:=6) (K:=39) (A:=36) (by decide) (by decide)
    ⟨1,-1,by decide⟩ (by decide) (by decide) (by decide) (by intro a pos cap dv; omega)).2.2.2

/-- The selected row fits the usual Dirichlet bound and every usable row
exceeds it. At the actual factor coordinate the integer label is 176. -/
theorem control_label : ((39:ℤ)+1)*7≤1547 ∧ 1547<((39:ℤ)+1)*185 ∧
    (1:ℤ)+1547*19400=30011801 ∧ 7*(19400:ℤ)^2+320*19400+2641348976=176*30011801 ∧
    (∀ a t : ℤ, 0<a → a≤39 → Row 7 221 6 a t → |t|≤7 → a=7 ∧ t=7) ∧
    ∀ x : ZMod 7, 7*x^2+320*x+2641348976=5*x := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_⟩
  · exact (unique_minimum (r:=7) (M:=221) (K:=39) (c:=6) (by decide) (by decide) (by decide)
      ⟨1,-1,by decide⟩).2.2
  · intro x
    rw [show (7:ZMod 7)=0 by decide,show (320:ZMod 7)=5 by decide,
      show (2641348976:ZMod 7)=0 by decide]; ring

end PrimeFactors.DegenerateSieveSlope
