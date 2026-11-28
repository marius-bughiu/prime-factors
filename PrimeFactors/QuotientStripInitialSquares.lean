import PrimeFactors.FactorSum
import PrimeFactors.QuotientStripWideSlopeLabels

/-! # The first 2/1 lines below a genuine weighted sum

A square discriminant with label z factors 2pq. At z<pq each resulting
coordinate is too small to be pq. Removing the factor two from the even
coordinate therefore leaves a nontrivial factor pair of pq. This pins down
the only two possible labels. For q/2 < a ≤ b < p, even the upper rounded
chord endpoint lies strictly below both labels.
-/
namespace PrimeFactors.QuotientStripInitialSquares

open QuotientStripWideSlopeGeometry

/-- A positive integer trace with square discriminant yields two natural
coordinates with exactly this sum and the given product. -/
private theorem coordinates {N : ℕ} {z : ℤ} (zp : 0<z)
    (sq : IsSquare (z^2-4*(N:ℤ))) :
    ∃ x y : ℕ, x*y=N ∧ ((x+y:ℕ):ℤ)=z := by
  let s := z.toNat
  have sc : (s:ℤ)=z := Int.toNat_of_nonneg zp.le
  obtain ⟨d,hd⟩ := sq
  let g := d.natAbs
  have ee : s^2=4*N+g^2 := by
    have absSq : (g:ℤ)^2=d^2 := by simp [g,Int.natCast_natAbs]
    exact_mod_cast (show (s:ℤ)^2=4*(N:ℤ)+(g:ℤ)^2 by
      rw [sc,absSq]; nlinarith only [hd])
  have le : g≤s := Nat.mul_self_le_mul_self_iff.mp
    (by simpa only [←pow_two] using (show g^2≤s^2 by omega))
  have parity : Even s ↔ Even g := calc
    Even s ↔ Even (s^2) := (Nat.even_pow' (by decide)).symm
    _ ↔ Even g := by rw [ee]; simp [Nat.even_add,Nat.even_mul,Nat.even_pow,
      show Even (4:ℕ) from ⟨2,rfl⟩]
  obtain ⟨x,y,_,prod,sum⟩ := (exists_ordered_pair_iff_square_gap N s).mpr
    ⟨g,ee,le,(Nat.even_sub le).mpr parity⟩
  exact ⟨x,y,prod,by rw [sum,sc]⟩

/-- Each square with a label below N has one of the two actual weighted
prime sums. The two primes may coincide. -/
theorem square_labels {p q : ℕ} {z : ℤ} (hp : p.Prime) (hq : q.Prime) (ord : p≤q)
    (zp : 0<z) (small : z<(p*q:ℕ)) (sq : IsSquare (z^2-8*(p*q:ℕ))) :
    z=2*(p:ℤ)+q ∨ z=p+2*(q:ℤ) := by
  have sq' : IsSquare (z^2-4*(2*(p*q):ℕ)) := by
    convert sq using 1
    push_cast
    ring
  obtain ⟨x,y,prod,sum⟩ := coordinates zp sq'
  have cap : x+y<p*q := by exact_mod_cast sum.trans_lt small
  have give (a b : ℕ) (prod : (2*a)*b=2*(p*q)) (cap : 2*a+b<p*q)
      (sum : ((2*a+b:ℕ):ℤ)=z) : z=2*(p:ℤ)+q ∨ z=p+2*(q:ℤ) := by
    have ab : a*b=p*q := Nat.eq_of_mul_eq_mul_left (by decide : 0<2) (by rwa [←mul_assoc])
    have abpos : 0<a*b := ab ▸ Nat.mul_pos hp.pos hq.pos
    have ap := Nat.pos_of_mul_pos_right abpos
    have bp := Nat.pos_of_mul_pos_left abpos
    have aa : 1<a := by
      by_contra! bad
      have one : a=1 := by omega
      rw [one,one_mul] at ab
      omega
    have bb : 1<b := by
      by_contra! bad
      have one : b=1 := by omega
      rw [one,mul_one] at ab
      omega
    rcases le_total a b with h|h
    · obtain ⟨eq,eq'⟩ := ordered_semiprime_pair_unique hp hq ord h aa ab
      left; rw [←sum,eq,eq']; push_cast; ring
    · obtain ⟨eq,eq'⟩ := ordered_semiprime_pair_unique hp hq ord h bb ((Nat.mul_comm b a).trans ab)
      right; rw [←sum,eq,eq']; push_cast; ring
  have evenprod : 2∣x*y := prod ▸ dvd_mul_right _ _
  rcases Nat.prime_two.dvd_mul.mp evenprod with ⟨a,rfl⟩|⟨a,rfl⟩
  · exact give a y prod cap sum
  · exact give a x ((Nat.mul_comm _ _).trans prod) (by omega) (by simpa [Nat.add_comm] using sum)

/-- Below the smaller of the two weighted sums, a square cannot occur even
if both roots of the line equation are allowed to fall outside the block. -/
theorem no_square {p q : ℕ} {z : ℤ} (hp : p.Prime) (hq : q.Prime) (ord : p≤q)
    (zp : 0<z) (small : z<(p*q:ℕ)) (below : z<2*(p:ℤ)+q) :
    ¬IsSquare (z^2-8*(p*q:ℕ)) := by
  intro sq
  rcases square_labels hp hq ord zp small sq with h|h <;> omega

/-- The upper chord bound is a downward rounding of the maximum of its two
endpoint values. Both values are below 2p+q when q/2 < a ≤ b < p. -/
theorem rounded_below {p q a b : ℕ} {z : ℤ} (left : q<2*a) (order : a≤b) (right : b<p)
    (rounded : z≤Rounded.labelHigh (p*q:ℕ) a b 2 1) : z<2*(p:ℤ)+q := by
  have aa : 0<(a:ℤ) := by omega
  have bb : 0<(b:ℤ) := by omega
  have D : 0<Rounded.den a b := by unfold Rounded.den; positivity
  have endval (x : ℤ) (fromQ : (q:ℤ)<2*x) (toP : x<p) :
      2*x^2+(p:ℤ)*q < (2*(p:ℤ)+q)*x := by
    nlinarith only [mul_pos (sub_pos.mpr toP) (sub_pos.mpr fromQ)]
  have la : Rounded.leftNum (p*q:ℕ) a b 2 1 < (2*(p:ℤ)+q)*Rounded.den a b := by
    have e := mul_lt_mul_of_pos_left (endval a (by omega) (by omega))
      (show 0<4*(a:ℤ)*b by positivity)
    unfold Rounded.leftNum Rounded.den
    push_cast
    linarith only [e]
  have rb : Rounded.rightNum (p*q:ℕ) a b 2 1 < (2*(p:ℤ)+q)*Rounded.den a b := by
    have e := mul_lt_mul_of_pos_left (endval b (by omega) (by omega))
      (show 0<4*(a:ℤ)^2 by positivity)
    unfold Rounded.rightNum Rounded.den
    push_cast
    linarith only [e]
  have strict := ((Int.le_ediv_iff_mul_le D).mp rounded).trans_lt (max_lt la rb)
  by_contra! bad
  exact (not_le_of_gt strict) (mul_le_mul_of_nonneg_right bad D.le)

/-- For primes at least three, the interval condition
on its own also puts the label below the trivial factor sum. -/
theorem rounded_no_square {p q a b : ℕ} {z : ℤ} (hp : p.Prime) (hq : q.Prime)
    (ord : p≤q) (pl : 3≤p) (left : q<2*a) (order : a≤b) (right : b<p) (zp : 0<z)
    (rounded : z≤Rounded.labelHigh (p*q:ℕ) a b 2 1) : ¬IsSquare (z^2-8*(p*q:ℕ)) := by
  have below := rounded_below left order right rounded
  apply no_square hp hq ord zp _ below
  apply below.trans_le
  have pp : (3:ℤ)≤p := by exact_mod_cast pl
  have qq : (3:ℤ)≤q := by omega
  push_cast
  nlinarith only [mul_nonneg (sub_nonneg.mpr pp) (sub_nonneg.mpr qq),pp,qq]

end PrimeFactors.QuotientStripInitialSquares
