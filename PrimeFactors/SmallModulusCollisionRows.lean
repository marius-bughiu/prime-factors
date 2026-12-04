import PrimeFactors.ProjectedCollisionRowBound

/-! Choose a nontrivial projected row by approximating `s/m`, where the canonical
public residue is `s = j²/N (mod m)`. The tie argument uses at most two Dirichlet
witnesses for this same rational. Computing the residue, converting its signed
error back into a coefficient, and evaluating the collision labels still use `N`. -/
namespace PrimeFactors.SmallModulusCollisionRows
open QuadraticCollisionRows ProjectedCollisionRowBound

/-- The approximation numerator can be chosen in `[0,m)`. -/
theorem residue_exists {N m : ℤ} (j : ℤ) (mp : 0<m) (unit : IsCoprime N m) :
    ∃ s : ℤ, 0≤s ∧ s<m ∧ m ∣ N*s-j^2 := by
  obtain ⟨u,v,bez⟩ := unit
  let r := u*j^2
  refine ⟨r%m,Int.emod_nonneg _ mp.ne',Int.emod_lt_of_pos _ mp, -v*j^2-N*(r/m),?_⟩
  have div := Int.emod_add_ediv r m
  dsimp [r] at *
  linear_combination N*div+j^2*bez

/-- A signed modular remainder of the small numerator. -/
private theorem approximation {m : ℤ} (s : ℤ) {K : ℕ} (mp : 0<m) (kp : 0<K) :
    ∃ a t : ℤ, 0<a ∧ a≤K ∧ m ∣ a*s-t ∧ ((K:ℤ)+1)*|t|≤m := by
  obtain ⟨a,e,ap,cap,approx⟩ := MixedPrefixLine.weights_exist ((s:ℚ)/m) kp
  let t := a*s-e*m
  have mr : (0:ℚ)<m := by exact_mod_cast mp
  have kr : (0:ℚ)<(K:ℚ)+1 := by positivity
  have eq : ((t:ℤ):ℚ)/m = a*((s:ℚ)/m)-e := by
    dsimp [t]; push_cast; field_simp; ring
  rw [←eq,abs_div,abs_of_pos mr] at approx
  have bound := (div_le_div_iff₀ mr kr).mp approx
  refine ⟨a,t,ap,cap,⟨e,by dsimp [t]; ring⟩,?_⟩
  rw [mul_comm,one_mul] at bound
  exact_mod_cast bound

/-- In the exact equality case a positive remainder can always be chosen.
The upper endpoint of the Dirichlet interval is closed, the lower one is open. -/
theorem one_sided_tie {m : ℤ} (s : ℤ) {K : ℕ} (mp : 0<m) (kp : 0<K) :
    ∃ a t : ℤ, 0<a ∧ a≤K ∧ m ∣ a*s-t ∧ ((K:ℤ)+1)*|t|≤m ∧
      (0≤t ∨ ((K:ℤ)+1)*|t|<m) := by
  obtain ⟨a,t,ap,ac,ha,ta⟩ := approximation s mp kp
  by_cases good : 0≤t ∨ ((K:ℤ)+1)*|t|<m
  · exact ⟨a,t,ap,ac,ha,ta,good⟩
  push_neg at good
  have edge : (K+1:ℤ)*t= -m := by rw [abs_of_neg good.1] at ta good; linarith only [ta,good.2]
  obtain ⟨b,u,bp,bc,hb,ub⟩ := approximation s mp (Nat.zero_lt_succ K)
  push_cast at bc ub
  have slack : ((K:ℤ)+1)*|u|<m := by
    by_cases zero : u=0
    · simpa [zero] using mp
    · have h := abs_pos.mpr zero
      linarith only [ub,h]
  by_cases cap : b≤K
  · exact ⟨b,u,bp,cap,hb,slack.le,Or.inr slack⟩
  have beq : b=(K:ℤ)+1 := by omega
  subst b
  obtain ⟨e,he⟩ := ha
  obtain ⟨f,hf⟩ := hb
  have van : m ∣ a*u := ⟨((K:ℤ)+1)*e-a*f-1,by
    linear_combination ((K:ℤ)+1)*he-a*hf+edge⟩
  have below : |a*u|<m := by
    rw [abs_mul,abs_of_pos ap]
    exact (mul_le_mul_of_nonneg_right (by omega : a≤(K:ℤ)+1) (abs_nonneg u)).trans_lt slack
  have zeroProd : a*u=0 := by
    by_contra hn
    have div : m ∣ |a*u| := (dvd_abs ..).mpr van
    exact (not_le_of_gt below) (Int.le_of_dvd (abs_pos.mpr hn) div)
  have zu := (mul_eq_zero.mp zeroProd).resolve_left ap.ne'
  subst u
  refine ⟨(K:ℤ)+1-a,-t,by omega,by omega,⟨f-e,by linear_combination hf-he⟩,?_,Or.inl (by omega)⟩
  simpa only [abs_neg] using ta

/-- All signed approximants give a projected coordinate, with the displayed
additive error budget even outside the range where it can be absorbed. -/
theorem lift_fallback {N m j s a t : ℤ} {K : ℕ} (np : 0<N) (mp : 0<m)
    (sr : m ∣ N*s-j^2) (ar : m ∣ a*s-t) (ap : 0<a) (ac : a≤K)
    (bound : ((K:ℤ)+1)*|t|≤m) : ∃ w : ℤ, m*w=N*t-a*j^2 ∧
    ((K:ℤ)+1)*m*|w| ≤ N*m+(K:ℤ)*((K:ℤ)+1)*j^2 := by
  obtain ⟨u,hu⟩ := sr
  obtain ⟨v,hv⟩ := ar
  let w := a*u-N*v
  have eq : m*w=N*t-a*j^2 := by dsimp [w]; linear_combination N*hv-a*hu
  have ab := abs_sub (N*t) (a*j^2)
  rw [←eq,abs_mul,abs_of_pos mp,abs_mul,abs_of_pos np,abs_mul,abs_of_pos ap,abs_of_nonneg (sq_nonneg j)] at ab
  let L : ℤ := K+1
  have lp : 0≤L := by dsimp [L]; positivity
  have v1 := mul_le_mul_of_nonneg_left ab lp
  have v2 := mul_le_mul_of_nonneg_left bound np.le
  have v3 := mul_le_mul_of_nonneg_right ac (show 0≤L*j^2 by positivity)
  change N*(L*|t|)≤N*m at v2
  refine ⟨w,eq,?_⟩
  change L*m*|w|≤N*m+(K:ℤ)*L*j^2
  nlinarith only [v1,v2,v3]

/-- Under `K(K+1)j²≤N`, a small-modulus approximant attains the full-modulus
bound; no divisibility restriction on `K+1` and `m` is needed. -/
theorem small_slope {N m j s : ℤ} {K : ℕ} (np : 0<N) (mp : 0<m) (kp : 0<K)
    (sr : m ∣ N*s-j^2) (room : (K:ℤ)*((K:ℤ)+1)*j^2≤N) :
    ∃ a t w : ℤ, 0<a ∧ a≤K ∧ m ∣ a*s-t ∧ ((K:ℤ)+1)*|t|≤m ∧
      m*w=N*t-a*j^2 ∧ ((K:ℤ)+1)*|w|≤N := by
  obtain ⟨a,t,ap,ac,ar,bd,sign⟩ := one_sided_tie s mp kp
  obtain ⟨w,eq,_⟩ := lift_fallback np mp sr ar ap ac bd
  refine ⟨a,t,w,ap,ac,ar,bd,eq,?_⟩
  let L : ℤ := K+1
  have lp : 0≤L := by dsimp [L]; positivity
  change L*|t|≤m at bd
  change 0≤t ∨ L*|t|<m at sign
  change (K:ℤ)*L*j^2≤N at room
  have size := mul_le_mul_of_nonneg_right ac (show 0≤L*j^2 by positivity)
  have size' : L*(a*j^2)≤N := by nlinarith only [size,room]
  have nonneg : 0≤L*(a*j^2) := mul_nonneg lp (mul_nonneg ap.le (sq_nonneg j))
  have enough : |L*(m*w)|≤N*m := by
    rw [eq,abs_le]
    constructor
    · rcases sign with pos|strict
      · have val : 0≤L*(N*t) := mul_nonneg lp (mul_nonneg np.le pos)
        have base := mul_le_mul_of_nonneg_left (show 1≤m by omega) np.le
        nlinarith only [val,base,size']
      · have low := (abs_le.mp (show |L*t|≤m-1 by rw [abs_mul,abs_of_nonneg lp]; omega)).1
        have scale := mul_le_mul_of_nonneg_left low np.le
        nlinarith only [scale,size']
    · have high := (abs_le.mp (show |L*t|≤m by rwa [abs_mul,abs_of_nonneg lp])).2
      have scale := mul_le_mul_of_nonneg_left high np.le
      nlinarith only [scale,nonneg]
  rw [abs_mul,abs_of_nonneg lp,abs_mul,abs_of_pos mp] at enough
  exact (le_of_mul_le_mul_right (a:=m) (by nlinarith only [enough] : L*|w| *m≤N*m) mp)

/-- The additive fallback applies to a witness chosen by the small approximation,
even when the range condition in `small_slope` fails. -/
theorem fallback {N m j s : ℤ} {K : ℕ} (np : 0<N) (mp : 0<m) (kp : 0<K)
    (sr : m ∣ N*s-j^2) : ∃ a t w : ℤ, 0<a ∧ a≤K ∧ m ∣ a*s-t ∧ ((K:ℤ)+1)*|t|≤m ∧
      m*w=N*t-a*j^2 ∧ ((K:ℤ)+1)*m*|w| ≤ N*m+(K:ℤ)*((K:ℤ)+1)*j^2 := by
  obtain ⟨a,t,ap,ac,ha,bd⟩ := approximation s mp kp
  obtain ⟨w,eq,result⟩ := lift_fallback np mp sr ha ap ac bd
  exact ⟨a,t,w,ap,ac,ha,bd,eq,result⟩

/-- The same explicit row norm as the full-modulus approximation, with
`0≤s<m` for the only rational input `s/m` to the approximation step. -/
theorem public_bound {N m j X : ℤ} {K : ℕ} (np : 0<N) (mp : 0<m) (kp : 0<K)
    (modUnit : IsCoprime N m) (laneUnit : IsCoprime m j) (dp : 0<directionNorm m j X)
    (room : (K:ℤ)*((K:ℤ)+1)*j^2≤N) :
    ∃ s a b c t w : ℤ, 0≤s ∧ s<m ∧ m ∣ N*s-j^2 ∧ 0<a ∧ a≤K ∧ m ∣ a*s-t ∧
      ((K:ℤ)+1)*|t|≤m ∧ m*w=N*t-a*j^2 ∧ ((K:ℤ)+1)*|w|≤N ∧ m*c-j*b=w ∧
      Encodes N m j a b c t ∧ 4*directionNorm m j X*((K:ℤ)+1)^2*rowNorm a b c X ≤
        4*X^2*N^2+((K:ℤ)+1)^2*(4*directionNorm m j X*(K:ℤ)^2*X^4+(directionNorm m j X)^2) := by
  obtain ⟨s,sp,sc,sr⟩ := residue_exists j mp modUnit
  obtain ⟨a,t,w,ap,ac,ar,bd,eq,wb⟩ := small_slope np mp kp sr room
  have lattice : N ∣ m*w+a*j^2 := ⟨t,by linear_combination eq⟩
  obtain ⟨b,c,t',enc,coord,norm⟩ := centered_row (X:=X) laneUnit dp lattice
  have track := projected_coordinate enc
  rw [coord,eq] at track
  have same : t=t' := mul_left_cancel₀ np.ne' (by linarith only [track] : N*t=N*t')
  subst t'
  refine ⟨s,a,b,c,t,w,sp,sc,sr,ap,ac,ar,bd,eq,wb,coord,enc,?_⟩
  let D := directionNorm m j X
  let L : ℤ := K+1
  have lp : 0≤L := by dsimp [L]; positivity
  change L*|w|≤N at wb
  have wc : (L*|w|)^2≤N^2 := pow_le_pow_left₀ (mul_nonneg lp (abs_nonneg w)) wb 2
  rw [mul_pow,sq_abs] at wc
  have wterm := mul_le_mul_of_nonneg_left wc (show 0≤4*X^2 by positivity)
  have apos : 0≤4*D*X^4*L^2 := by have : 0<D := dp; positivity
  have aterm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ap.le ac 2) apos
  change 4*D*rowNorm a b c X ≤ 4*(X^2*w^2+D*a^2*X^4)+D^2 at norm
  have total := mul_le_mul_of_nonneg_left norm (sq_nonneg L)
  change 4*D*L^2*rowNorm a b c X ≤ 4*X^2*N^2+L^2*(4*D*(K:ℤ)^2*X^4+D^2)
  nlinarith only [wterm,aterm,total]

end PrimeFactors.SmallModulusCollisionRows
