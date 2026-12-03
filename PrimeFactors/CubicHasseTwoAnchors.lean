import PrimeFactors.CubicHassePairedTwistsGap

/-! Simultaneous vanishing of the two genuine central trinomial readings.
At a fixed half-gap the two primes must divide two different, explicit integers. -/
namespace PrimeFactors.CubicHasseTwoAnchors
open CubicHasseTrinomial CubicHasseWindowReflection CubicHasseWindowNeighbor
open CubicHasseTrinomialMixed CubicHasseWindowProduct CubicHassePairedTwistsGap
open private product_half from PrimeFactors.TranslatedHasse
open private den_nz from PrimeFactors.CubicHassePairedTwistsGap
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

private theorem small_cast (m n : ℕ) : ((T ℤ n : ℤ):ZMod m) = T (ZMod m) n :=
  map_T (Int.castRingHom (ZMod m)) n

private theorem zero_crt (ne : p≠q) (n : ℕ) :
    T ℤ n ≡ 0 [ZMOD (p:ℤ)*q] ↔ T (ZMod p) n=0 ∧ T (ZMod q) n=0 := by
  have cop : p.Coprime q := by
    exact ((Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr ne)
  rw [←Int.modEq_and_modEq_iff_modEq_mul (m:=(p:ℤ)) (n:=(q:ℤ)) (by simpa using cop),
    ←ZMod.intCast_eq_intCast_iff, ←ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_zero, small_cast]

omit [Fact q.Prime] in
private theorem near_sites {s h : ℕ} (hp : p=2*s+1) (hq : q=2*h+1) (room : 5≤p) :
    let H := (p*q-1)/2
    T (ZMod p) H=T (ZMod p) h*T (ZMod p) s ∧
    T (ZMod p) (H+1)=T (ZMod p) h*T (ZMod p) (s+1) := by
  dsimp only
  rw [product_half hp hq,show s+p*h+1=s+1+p*h by omega,lucas h s (by omega),lucas h (s+1) (by omega)]
  exact ⟨rfl,rfl⟩

/-- The first observation vanishes exactly at the split-side cross zero. The second
vanishes exactly when both cross coefficients vanish. This requires no balance. -/
theorem zeros_iff {s h : ℕ} (hp : p=2*s+1) (hq : q=2*h+1) (inert : p%3=2) (split : q%3=1) :
    let H := (p*q-1)/2
    (T ℤ H ≡ 0 [ZMOD (p:ℤ)*q] ↔ T (ZMod q) s=0) ∧
    (T ℤ (H+1) ≡ 0 [ZMOD (p:ℤ)*q] ↔ T (ZMod p) h=0 ∧ T (ZMod q) s=0) := by
  have rp : 5≤p := by have := (Fact.out : p.Prime).two_le; omega
  have rq : 5≤q := by have := (Fact.out : q.Prime).two_le; omega
  have P := near_sites hp hq rp
  have Q := near_sites hq hp rq
  dsimp only at Q P ⊢
  rw [Nat.mul_comm q p] at Q
  rw [zero_crt (by omega),zero_crt (by omega),P.1,Q.1,P.2,Q.2,inert_center hp inert]
  simp [neighbor_ne_zero hp rp,neighbor_ne_zero hq rq,(half_template hq).mpr split]

/-- The independent gap recurrence at an inert prime starts at zero and one. -/
noncomputable def V (d : ℕ) : ℤ := cleared (0:ℤ) 1 d

private theorem inert_scale {R : Type*} [CommRing R] (x : R) (i : ℕ) :
    cleared 0 x i=(V i:R)*x := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases i with _|(_|k)
    · simp [V,cleared]
    · simp [V,cleared]
    · conv_rhs => rw [V,cleared]
      rw [cleared,ih (k+1) (by omega),ih k (by omega)]
      simp only [V,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,Int.cast_one]
      ring

omit [Fact q.Prime] in
theorem inert_gap {s j d : ℕ} (hp : p=2*s+1) (room : 5≤p) (inert : p%3=2) (fit : d≤s)
    (side : j=s+d ∨ j+d=s) : T (ZMod p) j=0 ↔ (p:ℤ)∣V d := by
  have rec := central_anchors hp d
  rw [inert_center hp inert,inert_scale] at rec
  have den := den_nz (q:=p) (i:=d) (by omega)
  have iff : T (ZMod p) (s+d)=0 ↔ (p:ℤ)∣V d := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    calc _ ↔ (denominator d:ZMod p)*T (ZMod p) (s+d)=0 := by simp [den]
         _ ↔ (V d:ZMod p)*T (ZMod p) (s+1)=0 := by rw [rec]
         _ ↔ _ := by simp [neighbor_ne_zero hp room]
  rcases side with rfl|e
  · exact iff
  · have three : (-3:ZMod p)≠0 := by
      apply neg_ne_zero.mpr
      exact_mod_cast (show ¬((3:ℕ):ZMod p)=0 by
        rw [ZMod.natCast_zmod_eq_zero_iff_dvd]; exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    rw [mirror hp d fit,show s-d=j by omega,mul_eq_zero,or_iff_right (pow_ne_zero d three)] at iff
    exact iff

/-- Either orientation is allowed. For balanced primes, both fit hypotheses
follow from `max p q < 2*min p q`. -/
theorem gap_iff {s h d : ℕ} (hp : p=2*s+1) (hq : q=2*h+1) (inert : p%3=2) (split : q%3=1)
    (fitp : d≤s) (fitq : d≤h) (gap : h=s+d ∨ s=h+d) :
    let H := (p*q-1)/2
    (T ℤ H ≡ 0 [ZMOD (p:ℤ)*q] ∧ T ℤ (H+1) ≡ 0 [ZMOD (p:ℤ)*q]) ↔
    (p:ℤ)∣V d ∧ (q:ℤ)∣U d := by
  have rp : 5≤p := by have := (Fact.out : p.Prime).two_le; omega
  have rq : 5≤q := by have := (Fact.out : q.Prime).two_le; omega
  have facts := zeros_iff hp hq inert split
  dsimp only at facts ⊢
  rw [facts.1,facts.2,inert_gap hp rp inert fitp (show h=s+d ∨ h+d=s by omega),
    vanishing hq rq split fitq (show s=h+d ∨ s+d=h by omega)]
  tauto

/-- At every positive fixed gap the second exceptional divisor is bounded by the first. -/
theorem bounds (d : ℕ) : (0≤V d ∧ (0<d → 0<V d)) ∧ V d≤U d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases d with _|(_|k)
    · decide
    · decide
    · have a := ih k (by omega)
      have b := ih (k+1) (by omega)
      change (0≤12*((k:ℤ)+1)*V (k+1)+3*(2*(k:ℤ)+1)^2*V k ∧ _) ∧ _
      have pos : 0<12*((k:ℤ)+1)*V (k+1)+3*(2*(k:ℤ)+1)^2*V k := by
        have := a.1.1; have := b.1.2 (by omega); positivity
      refine ⟨⟨pos.le, fun _ => pos⟩,?_⟩
      change 12*((k:ℤ)+1)*V (k+1)+3*(2*(k:ℤ)+1)^2*V k ≤
        12*((k:ℤ)+1)*U (k+1)+3*(2*(k:ℤ)+1)^2*U k
      gcongr
      · exact b.2
      · exact a.2

/-- A zero seed inside the first prime digit block has two nonzero neighbors. -/
private theorem no_adjacent {r : ℕ} [Fact r.Prime] (room : 5≤r) (i : ℕ) (small : i<r) :
    T (ZMod r) i≠0 ∨ T (ZMod r) (i+1)≠0 := by
  induction i with
  | zero => exact Or.inl (by simp [initial.1])
  | succ k ih =>
    by_cases zero : T (ZMod r) (k+1)=0
    · right
      intro next
      have old := (ih (by omega)).resolve_right (not_not.mpr zero)
      have raw := step (R:=ZMod r) k
      rw [zero,next,mul_zero,mul_zero,zero_add] at raw
      have nz (j : ℕ) (pos : 0<j) (lt : j<r) : (j:ZMod r)≠0 := by
        rw [ne_eq,ZMod.natCast_zmod_eq_zero_iff_dvd]
        exact Nat.not_dvd_of_pos_of_lt pos lt
      have three : (3:ZMod r)≠0 := nz 3 (by decide) (by omega)
      have fac : (k:ZMod r)+1≠0 := by exact_mod_cast nz (k+1) (by omega) small
      exact mul_ne_zero (mul_ne_zero three fac) old raw.symm
    · exact Or.inl zero

/-- The entire genuine prime block vanishes, and both adjacent entries are
nonzero when the seed index lies strictly between zero and the prime. -/
theorem exact_block {r m s : ℕ} [Fact r.Prime] (hr : r=2*s+1) (room : 5≤r)
    (pos : 0<m) (small : m<r) (z : T (ZMod r) m=0) :
    (∀j<r,T (ZMod r) (j+r*m)=0) ∧ T (ZMod r) (r*m-1)≠0 ∧ T (ZMod r) (r*(m+1))≠0 := by
  refine ⟨fun j lt => by rw [lucas m j lt,z,zero_mul],?_,?_⟩
  · have last := reverse_digit hr 0 (Fact.out : r.Prime).pos
    simp only [pow_zero,one_mul,Nat.sub_zero,initial.1,mul_one] at last
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    rw [show r*k.succ-1=(r-1)+r*k by rw [Nat.mul_succ];omega,
      lucas k (r-1) (by omega),last]
    have old := (no_adjacent room k (by omega)).resolve_right (not_not.mpr z)
    have nz : (-3:ZMod r)≠0 := by
      apply neg_ne_zero.mpr
      change ¬((3:ℕ):ZMod r)=0
      rw [ZMod.natCast_zmod_eq_zero_iff_dvd]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    exact mul_ne_zero old (pow_ne_zero _ nz)
  · rw [seed]
    exact (no_adjacent room m small).resolve_left (not_not.mpr z)

/-- For either orientation, name the smaller prime first. If both cross
coefficients vanish, the maximal central run of zero residues has exactly
`p` indices. The adjacent residues are nonzero already modulo `p`. -/
theorem maximal_window {s h : ℕ} (hp : p=2*s+1) (hq : q=2*h+1) (room : 5≤p)
    (smaller : p<q) (balanced : q<2*p) (zp : T (ZMod p) h=0) (zq : T (ZMod q) s=0) :
    let H := (p*q-1)/2
    (∀n,H-s≤n → n≤H+s → T ℤ n ≡ 0 [ZMOD (p:ℤ)*q]) ∧
      ¬(T ℤ (H-s-1) ≡ 0 [ZMOD (p:ℤ)*q]) ∧ ¬(T ℤ (H+s+1) ≡ 0 [ZMOD (p:ℤ)*q]) := by
  have P := product_half hp hq
  have Q : (p*q-1)/2=h+q*s := by rw [Nat.mul_comm]; exact product_half hq hp
  have pair := exact_block hp room (by omega : 0<h) (by omega : h<p) zp
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro n lo hi
    apply (zero_crt smaller.ne _).mpr
    constructor
    · have eq : n=n-p*h+p*h := by omega
      conv_lhs => rw [eq]
      exact pair.1 (n-p*h) (by omega)
    · have eq : n=n-q*s+q*s := by omega
      conv_lhs => rw [eq]
      rw [lucas _ _ (by omega),zq,zero_mul]
  · intro z
    have once := ((zero_crt smaller.ne _).mp z).1
    exact pair.2.1 (by rwa [show (p*q-1)/2-s-1=p*h-1 by omega] at once)
  · intro z
    have once := ((zero_crt smaller.ne _).mp z).1
    exact pair.2.2 (by rwa [show (p*q-1)/2+s+1=p*(h+1) by rw [Nat.mul_add,Nat.mul_one];omega] at once)

/-- The determinant of the two gap solutions loses only the small odd
factors appearing in the recurrence and powers of three. -/
theorem determinant (d : ℕ) :
    U d*V (d+1)-U (d+1)*V d=(-3:ℤ)^d*(denominator d:ℤ)^2 := by
  induction d with
  | zero => decide
  | succ k ih =>
    change U (k+1)*(12*((k:ℤ)+1)*V (k+1)+3*(2*(k:ℤ)+1)^2*V k) -
      (12*((k:ℤ)+1)*U (k+1)+3*(2*(k:ℤ)+1)^2*U k)*V (k+1) = _
    simp only [denominator, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_succ]
    linear_combination -3*(2*(k:ℤ)+1)^2*ih

/-- The same large prime cannot kill both solutions at a fixed offset. The
mixed-pair criterion instead involves two different primes. -/
theorem no_common_prime {r d : ℕ} [Fact r.Prime] (room : 5≤r) (fit : 2*d<r) :
    ¬((r:ℤ)∣U d ∧ (r:ℤ)∣V d) := by
  rintro ⟨du,dv⟩
  have bad : (r:ℤ)∣(-3:ℤ)^d*(denominator d:ℤ)^2 := by
    rw [←determinant]
    exact dvd_sub (dvd_mul_of_dvd_left du _) (dvd_mul_of_dvd_right dv _)
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr bad
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_ofNat,Int.cast_natCast] at eq
  have three : (-3:ZMod r)≠0 := by
    apply neg_ne_zero.mpr
    change ¬((3:ℕ):ZMod r)=0
    rw [ZMod.natCast_zmod_eq_zero_iff_dvd]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  exact mul_ne_zero (pow_ne_zero _ three) (pow_ne_zero _ (den_nz fit)) eq

/-- A fixed positive half-gap bounds both primes of every simultaneous failure. -/
theorem size_ceiling {s h d : ℕ} (hp : p=2*s+1) (hq : q=2*h+1) (inert : p%3=2) (split : q%3=1)
    (fitp : d≤s) (fitq : d≤h) (gap : h=s+d ∨ s=h+d) (both :
      T ℤ ((p*q-1)/2) ≡ 0 [ZMOD (p:ℤ)*q] ∧ T ℤ ((p*q-1)/2+1) ≡ 0 [ZMOD (p:ℤ)*q]) :
    (p:ℤ)≤V d ∧ (q:ℤ)≤U d ∧ U d≤15^d*(d.factorial:ℤ) := by
  have ds := (gap_iff hp hq inert split fitp fitq gap).mp both
  have pos : 0<d := by omega
  exact ⟨Int.le_of_dvd ((bounds d).1.2 pos) ds.1, Int.le_of_dvd (positive d) ds.2,size d⟩

end PrimeFactors.CubicHasseTwoAnchors
