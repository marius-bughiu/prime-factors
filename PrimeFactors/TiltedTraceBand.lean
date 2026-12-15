import PrimeFactors.SmallModulusCollisionRows
import PrimeFactors.GapStride
import PrimeFactors.TraceFoldedRight
import PrimeFactors.GlobalCollisionRecovery

/-! A common search table for stationary weighted sums. Approximate the
slope after subtracting the public endpoint slope S/P. Simultaneously
impose a residue at twelve to force one trace class modulo 24. -/
namespace PrimeFactors.TiltedTraceBand
open QuadraticCollisionRows

/-- S is the integer square root of the product. P bounds the larger prime. -/
noncomputable def top (P S N a t : ℤ) := a*(P*S+N) + max ((P*t-S*a)*P) ((P*t-S*a)*S)

private theorem quadratic {u D a K b E : ℤ}
    (ku : 0 < K) (small : 0 ≤ u) (big : u ≤ D)
    (ac : a ≤ K) (bc : b ≤ E) :
    4*K*(a*u*(D-u)+b*u) ≤ (K*D+E)^2 := by
  have cmp : a*u*(D-u)+b*u ≤ K*u*(D-u)+E*u :=
    add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ac small)
      (by omega)) (mul_le_mul_of_nonneg_right bc small)
  apply (mul_le_mul_of_nonneg_left cmp (show 0 ≤ 4*K by omega)).trans
  nlinarith only [sq_nonneg (2*K*u-(K*D+E))]

/-- At the two endpoints the error term has different signs. Its largest
possible contribution cannot occur at the peak of the quadratic loss. -/
theorem envelope {p q P S a t K E : ℤ}
    (lp : p ≤ S) (lq : S ≤ q) (cap : q ≤ P) (mean : 2*S ≤ p+q)
    (ap : 0 < a) (ac : a ≤ K) (err : |P*t-S*a| ≤ E) :
    0 ≤ top P S (p*q) a t - P*(a*p+t*q) ∧
    4*K*(top P S (p*q) a t - P*(a*p+t*q)) ≤ (K*(P-S)+E)^2 := by
  let e := P*t-S*a
  have id : a*(P*S+p*q) + e*q - P*(a*p+t*q) = a*(P-q)*(S-p) := by dsimp [e]; ring
  have pos : 0 ≤ a*(P-q)*(S-p) := mul_nonneg (mul_nonneg ap.le (by omega)) (by omega)
  have upper := mul_le_mul_of_nonneg_left (show S-p ≤ q-S by omega)
    (show 0 ≤ a*(P-q) by apply mul_nonneg ap.le; omega)
  change |e| ≤ E at err
  change 0 ≤ a*(P*S+p*q)+max (e*P) (e*S)-_ ∧ 4*K*(a*(P*S+p*q)+max (e*P) (e*S)-_) ≤ _
  rcases le_total 0 e with h|h
  · rw [max_eq_left (mul_le_mul_of_nonneg_left (lq.trans cap) h)]
    have eq : a*(P*S+p*q)+e*P-P*(a*p+t*q) = a*(P-q)*(S-p)+e*(P-q) := by
      linear_combination id
    rw [eq]
    refine ⟨add_nonneg pos (mul_nonneg h (by omega)),?_⟩
    have quad := quadratic (D:=P-S) (u:=P-q) (by omega) (by omega) (by omega) ac (le_trans (le_abs_self e) err)
    rw [show P-S-(P-q)=q-S by ring] at quad
    exact (mul_le_mul_of_nonneg_left (add_le_add upper le_rfl) (by omega : 0 ≤ 4*K)).trans quad
  · rw [max_eq_right (mul_le_mul_of_nonpos_left (lq.trans cap) h)]
    have eq : a*(P*S+p*q)+e*S-P*(a*p+t*q) = a*(P-q)*(S-p)+(-e)*(q-S) := by
      linear_combination id
    rw [eq]
    refine ⟨add_nonneg pos (mul_nonneg (by omega) (by omega)),?_⟩
    have quad := quadratic (D:=P-S) (u:=q-S) (by omega) (by omega) (by omega) ac (le_trans (neg_le_abs e) err)
    rw [show P-S-(q-S)=P-q by ring, mul_right_comm a (q-S)] at quad
    exact (mul_le_mul_of_nonneg_left (add_le_add upper le_rfl) (by omega : 0 ≤ 4*K)).trans quad

/-- Approximate the shifted residue in a lattice of determinant 12m. -/
theorem tilted {P m : ℤ} (S s : ℤ) {K : ℕ} (pp : 0 < P) (mp : 0 < m) (kp : 0 < K) :
    ∃ a t : ℤ, 0 < a ∧ a ≤ K ∧ 12*m ∣ t-a*s ∧
      ((K:ℤ)+1)*|P*t-S*a| ≤ P*(12*m) := by
  let R := P*(12*m)
  obtain ⟨a,z,ap,ac,ha⟩ := MixedPrefixLine.weights_exist (((P*s-S:ℤ):ℚ)/R) kp
  let t := a*s-12*m*z
  have rp : (0:ℚ)<R := by exact_mod_cast (show 0 < R by unfold R; positivity)
  have kp' : (0:ℚ)<(K:ℚ)+1 := by positivity
  have eq : ((P*t-S*a:ℤ):ℚ)/R = a*(((P*s-S:ℤ):ℚ)/R)-z := by
    field_simp
    dsimp [t,R]; push_cast; ring
  rw [←eq,abs_div,abs_of_pos rp] at ha
  have bound := (div_le_div_iff₀ rp kp').mp ha
  refine ⟨a,t,ap,ac,⟨-z,by dsimp [t];ring⟩,?_⟩
  rw [mul_comm,one_mul] at bound
  exact_mod_cast bound

private theorem combine {m n : ℤ} (cop : IsCoprime m n) (u v : ℤ) :
    ∃ w : ℤ, m ∣ w-u ∧ n ∣ w-v := by
  obtain ⟨a,b,h⟩ := cop
  exact ⟨u+a*m*(v-u),⟨a*(v-u),by ring⟩,⟨b*(u-v),by linear_combination (v-u)*h⟩⟩

/-- The extra constraint costs a factor of twelve in the approximation
modulus. No factor remainder other than the lane under test is used. -/
theorem weights {P m N : ℤ} (S j : ℤ) {K : ℕ} (pp : 0 < P) (mp : 0 < m) (kp : 0 < K)
    (cop : IsCoprime m 24) (unit : IsCoprime N (12*m)) :
    ∃ a t : ℤ, 0 < a ∧ a ≤ K ∧ m ∣ t*N-a*j^2 ∧ 12 ∣ a+t*N ∧
      ((K:ℤ)+1)*|P*t-S*a| ≤ P*(12*m) := by
  obtain ⟨u,v,bez⟩ := unit
  obtain ⟨s,⟨b,hb⟩,⟨c,hc⟩⟩ := combine (cop.of_isCoprime_of_dvd_right (by decide : (12:ℤ) ∣ 24))
    (u*j^2) (-u)
  obtain ⟨a,t,ap,ac,⟨z,hz⟩,price⟩ := tilted S s pp mp kp
  refine ⟨a,t,ap,ac,⟨a*b*N+12*z*N-12*v*a*j^2,?_⟩,⟨a*c*N+m*z*N+m*v*a,?_⟩,price⟩
  · linear_combination N*hz + a*N*hb + a*j^2*bez
  · linear_combination N*hz + a*N*hc - a*bez

private theorem stride {p q N a t : ℤ} (prod : N=p*q) (odd : 2 ∣ p-1)
    (sq : 24 ∣ p^2-1) (extra : 12 ∣ a+t*N) : 24 ∣ a*p+t*q-(a+t*N) := by
  obtain ⟨x,hx⟩ := odd
  obtain ⟨y,hy⟩ := sq
  obtain ⟨z,hz⟩ := extra
  refine ⟨x*z-t*q*y,?_⟩
  linear_combination 12*z*hx + (p-1)*hz - t*q*hy - t*p*prod

/-- Every solution in this lane gives the same publicly determined trace
residue modulo 24m². The coefficients do not require factoring N. -/
theorem residue {m j N a t : ℤ} (mp : 0 < m) (cop : IsCoprime m 24) (uj : IsCoprime m j)
    (stationary : m ∣ t*N-a*j^2) (extra : 12 ∣ a+t*N) :
    ∃ r : ℤ, ∀ p q x : ℤ, N=p*q → 0 < p → IsCoprime p m → p=j+m*x →
      2 ∣ p-1 → 24 ∣ p^2-1 → 24*m^2 ∣ a*p+t*q-r := by
  obtain ⟨b,c,h⟩ := (slopes uj).mpr stationary
  have cop2 : IsCoprime (m^2) 24 := cop.pow_left
  obtain ⟨r,h₁,h₂⟩ := combine cop2 (-intercept m j a b) (a+t*N)
  refine ⟨r,?_⟩
  intro p q x prod pos unit lane odd sq
  obtain ⟨i,_,hi⟩ := label_exists mp.ne' pos.ne' unit h prod lane
  apply cop2.symm.mul_dvd
  · convert (stride prod odd sq extra).sub h₂ using 1; ring
  · have d : m^2 ∣ a*p+t*q-(-intercept m j a b) := ⟨i,by linear_combination -hi⟩
    convert d.sub h₁ using 1; ring


/-- Place zero in the middle so opposite indices can share a trace key. -/
noncomputable def center (P U r L H : ℤ) := r+L*((U-P*r)/(P*L)-(H-1))

theorem index {P L K H T r U : ℤ} (pp : 0 < P) (lp : 0 < L)
    (kp : 0 < K) (lane : L ∣ T-r) (above : 0 ≤ U-P*T)
    (width : 4*K*(U-P*T) < 4*K*P*L*(2*H-1)) :
    ∃ i : ℤ, |i| < H ∧ T = center P U r L H + L*i := by
  obtain ⟨z,hz⟩ := lane
  let w := (U-P*r)/(P*L)
  have pl : 0 < P*L := mul_pos pp lp
  have zw : z ≤ w := by
    apply (Int.le_ediv_iff_mul_le pl).mpr
    linear_combination above - P*hz
  have wb : w*(P*L) ≤ U-P*r := Int.ediv_mul_le _ pl.ne'
  have lo : (w-z)*(P*L) ≤ U-P*T := by linear_combination wb + P*hz
  have hi : U-P*T < (2*H-1)*(P*L) := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*K by omega)
    convert width using 1
    ring
  have dist := lt_of_mul_lt_mul_right (lo.trans_lt hi) pl.le
  refine ⟨z-w+(H-1),abs_lt.mpr (by omega),?_⟩
  unfold center
  dsimp [w]
  linear_combination hz

/-- All the choices precede the quantifier over factorizations. -/
theorem row {P S m N D E H : ℤ} (j : ℤ) {K : ℕ} (pp : 0 < P) (mp : 0 < m)
    (kp : 0 < K) (cop : IsCoprime m 24) (unit : IsCoprime N (12*m))
    (uj : IsCoprime m j) (gap : P-S ≤ D) (err : P*(12*m) < ((K:ℤ)+1)*(E+1))
    (price : ((K:ℤ)*D+E)^2 < 4*K*P*(24*m^2)*(2*H-1)) :
    ∃ a t C : ℤ, 0 < a ∧ a ≤ K ∧
      ∀ p q x : ℤ, N=p*q → 0 < p → IsCoprime p m → p=j+m*x →
        2 ∣ p-1 → 24 ∣ p^2-1 → p ≤ S → S ≤ q → q ≤ P → 2*S ≤ p+q →
        ∃ i : ℤ, |i| < H ∧ a*p+t*q = C+24*m^2*i := by
  obtain ⟨a,t,ap,ac,h₁,h₂,he⟩ := weights S j pp mp kp cop unit
  obtain ⟨r,hr⟩ := residue mp cop uj h₁ h₂
  have e : |P*t-S*a| ≤ E := by
    have := lt_of_mul_lt_mul_left (he.trans_lt err) (by positivity)
    omega
  refine ⟨a,t,center P (top P S N a t) r (24*m^2) H,ap,ac,?_⟩
  intro p q x prod pos pm lane odd sq lp lq cap mean
  have res := hr p q x prod pos pm lane odd sq
  obtain ⟨lo,hi⟩ := envelope lp lq cap mean ap ac e
  rw [←prod] at lo hi
  refine index pp (by positivity) (by positivity) res lo (lt_of_le_of_lt (hi.trans ?_) price)
  exact pow_le_pow_left₀ (add_nonneg (mul_nonneg (by positivity) (by omega))
    ((abs_nonneg _).trans e)) (add_le_add (mul_le_mul_of_nonneg_left gap (by positivity)) le_rfl) _

/-- For a unit modulo the smaller prime, Fermat's theorem supplies hu.
Neither sign of the centered index can be lost when we fold the table. -/
theorem collision {R : Type*} [CommRing R] (u : Rˣ) {p q N a t C L i : ℤ}
    (hu : u^(p-1) = 1) (prod : N=p*q) (hit : a*p+t*q=C+L*i) :
    TraceFoldedRight.trace 1 (u^(a+t*N-C)) = TraceFoldedRight.trace 1 (u^(L*|i|)) := by
  rw [show a+t*N-C=L*i+(p-1)*(t*q-a) by linear_combination hit + t*prod,
    zpow_add,zpow_mul u (p-1),hu,one_zpow,mul_one]
  rcases le_total 0 i with h|h
  · rw [abs_of_nonneg h]
  · apply TraceFoldedRight.same_key
    rw [abs_of_nonpos h,←zpow_add,mul_neg,add_neg_cancel,zpow_zero]

open GlobalCollisionRecovery TraceFoldedRight
open private PrimeFactors.GlobalCollisionRecovery.first_or_full from PrimeFactors.GlobalCollisionRecovery

/-- A true folded match gives p directly, or the two traces agree modulo
the full product. In that case testing both signs of the stored radius
and both quadratic roots includes p and passes the exact acceptance test. -/
theorem folded_recovery {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (z : (ZMod (p*q))ˣ) {a t C L i : ℤ} (ap : 0 < a)
    (label : a*p+t*q = C+L*i) :
    let x := trace 1 (z^(a+t*(p*q:ℕ)-C))
    let y := trace 1 (z^(L*|i|))
    hit x y = p ∨ (hit x y = p*q ∧ x = y ∧
      ∃ T : ℤ, (T = C+L*|i| ∨ T = C-L*|i|) ∧ accepts (p*q:ℕ) a t T p ∧
        ((candidates (p*q:ℕ) a t T).1 = p ∨ (candidates (p*q:ℕ) a t T).2 = p)) := by
  intro x y
  haveI : NeZero (p*q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  letI : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom (dvd_mul_right p q) (ZMod p)
  let w := Units.map f.toMonoidHom z
  have period : w^((p:ℤ)-1) = 1 := by
    rw [show (p:ℤ)-1=((p-1:ℕ):ℤ) by exact_mod_cast (Int.natCast_sub hp.one_le).symm,
      zpow_natCast,←(Nat.prime_iff_card_units _).mp hp]
    exact pow_card_eq_one
  have mapKey (u : (ZMod (p*q))ˣ) :
      f (trace 1 u) = trace 1 (Units.map f.toMonoidHom u) := by simp [trace]
  have localEq : f x = f y := by
    dsimp only [x,y]
    rw [mapKey,mapKey,map_zpow,map_zpow]
    exact collision w period (Nat.cast_mul p q) label
  have div : p ∣ (x-y).val := by
    apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [←map_natCast f,ZMod.natCast_zmod_val,map_sub,localEq,sub_self]
  rcases PrimeFactors.GlobalCollisionRecovery.first_or_full hq div with g|g
  · exact Or.inl g
  refine Or.inr ⟨g,(full_iff x y).mp g,C+L*i,?_,
    accepts_true (by exact_mod_cast hp.one_lt) (by exact_mod_cast hq.one_lt)
      (Nat.cast_mul p q) label.symm,recovers ap (Nat.cast_mul p q) label.symm⟩
  rcases le_total 0 i with h|h
  · left; rw [abs_of_nonneg h]
  · right; rw [abs_of_nonpos h,mul_neg,sub_neg_eq_add]

end PrimeFactors.TiltedTraceBand
