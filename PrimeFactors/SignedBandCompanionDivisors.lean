import PrimeFactors.SignedBandCompanion

/-! # Divisors of the sign-flipped companion

For an odd semiprime with both primes above three, a nonzero exact
square requires two divisors of the companion near the two prime factors.
There is no promise on the masks beyond disjointness on occupied digits. -/
namespace PrimeFactors.SignedBandCompanionDivisors

open SignedBinaryWeight SignedMaskEncoding SignedBandQuadratic SignedBandSquareSaturation SignedBandCompanion

/-- A saturated shifted root forces the input itself to be divisible by 3. -/
theorem three_of_saturated {n : ℕ} (pos : 0<n) (f g : ℕ→Bool)
    (apart : ∀ a∈target n, f a.1=true → g a.1=false)
    {S T X Y : ℤ} (sEq : S=selected f n) (tEq : T=selected g n)
    (sn : S≠0) (tn : T≠0) (sum : X+Y=n+S-T) (prod : X*Y=n*S) (sat : (n:ℤ)∣X) : 3∣n := by
  have budget := mask_budget pos f g apart
  change |selected f n|+|selected g n|+|(n:ℤ)-selected f n-selected g n|<2*(n:ℤ) at budget
  rw [←sEq,←tEq] at budget
  have positive : (0:ℤ)<n := by exact_mod_cast pos
  have divides : (3:ℤ)∣(n:ℤ) := by
    rcases classify positive sn tn budget sum prod sat with st|ts
    · have eq := SignedBandWordCancellation.empty_residual f g apart (sEq ▸ tEq ▸ st)
      rw [←sEq,←tEq] at eq
      exact ⟨-T,by linarith⟩
    · have flip : ∀ a∈target n, g a.1=true → f a.1=false := by
        intro a ha live
        cases h : f a.1 with
        | false => rfl
        | true => exact False.elim (Bool.noConfusion (live.symm.trans (apart _ ha h)))
      have eq := SignedBandWordCancellation.empty_residual g f flip (by
        rw [←sEq,←tEq]; linear_combination ts)
      rw [←sEq,←tEq] at eq
      exact ⟨-S,by linarith⟩
  exact_mod_cast divides

private theorem half {n : ℕ} (odd : Odd n) {x u : ℤ} (twice : 2*x=(n:ℤ)+u) (dvd : (n:ℤ)∣u) :
    (n:ℤ)∣x := by
  obtain ⟨k,hk⟩ := dvd
  obtain ⟨c,hc⟩ := odd
  have odd' : (n:ℤ)=2*(c:ℤ)+1 := by exact_mod_cast hc
  have eq : 2*x=(n:ℤ)*(k+1) := by rw [twice,hk]; ring
  refine ⟨x-(c:ℤ)*(k+1),?_⟩
  calc x = ((n:ℤ)-2*(c:ℤ))*x := by rw [odd']; ring
       _ = _ := by linear_combination -(c:ℤ)*eq

private theorem bracket_bounds {n s t w : ℤ} (budget : |s|+|t|+|n-s-t|<2*n)
    (square : w^2=discriminant n s t) : |s-t-w|<4*n ∧ |s-t+w|<4*n := by
  let r := n-s-t
  have eq : w^2=r^2-4*s*t := square
  have pos := abs_nonneg r
  have st : -s*t≤|s| * |t| := by rw [←abs_mul]; simpa only [neg_mul] using neg_le_abs (s*t)
  have ws : |w|≤|s|+|t|+|r| := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    nlinarith only [eq,st,sq_abs r,sq_nonneg (|s|-|t|),
      mul_nonneg (add_nonneg (abs_nonneg s) (abs_nonneg t)) pos]
  have diff : |s-t|≤|s|+|t| := abs_sub _ _
  have small := ws.trans_lt budget
  constructor
  · have := abs_sub (s-t) w; dsimp only [r] at pos; omega
  · have := abs_add_le (s-t) w; dsimp only [r] at pos; omega

private theorem split_ranges {p q c u v : ℕ} (pp : p.Prime) (qp : q.Prime) (lt : p<q)
    (product : u*v=(p*q)*c) (nu : ¬p*q∣u) (nv : ¬p*q∣v)
    (large : p*q<2*c) (hu : u<4*(p*q)) (hv : v<4*(p*q)) :
    ∃ a b : ℕ, c=a*b ∧ q<8*a ∧ a<4*q ∧ p<8*b ∧ b<4*p := by
  have cop := (Nat.coprime_primes pp qp).mpr lt.ne
  have both : p*q∣u*v := ⟨c,product⟩
  have orient {x y : ℕ} (prod : x*y=(p*q)*c) (pd : p∣x) (qd : q∣y)
      (hx : x<4*(p*q)) (hy : y<4*(p*q)) :
      ∃ a b : ℕ, c=a*b ∧ q<8*a ∧ a<4*q ∧ p<8*b ∧ b<4*p := by
    obtain ⟨a,rfl⟩ := pd
    obtain ⟨b,rfl⟩ := qd
    have pq := Nat.mul_pos pp.pos qp.pos
    have ab : c=a*b := Nat.eq_of_mul_eq_mul_left pq
      (prod.symm.trans (by ring))
    have ah : a<4*q := Nat.lt_of_mul_lt_mul_left (hx.trans_eq (by ring) : p*a<p*(4*q))
    have bh : b<4*p := Nat.lt_of_mul_lt_mul_left (hy.trans_eq (by ring) : q*b<q*(4*p))
    rw [ab] at large
    have lowA : p*q<p*(8*a) := by nlinarith only [large,Nat.mul_le_mul_left a bh.le]
    have lowB : q*p<q*(8*b) := by nlinarith only [large,Nat.mul_le_mul_right b ah.le]
    exact ⟨a,b,ab,Nat.lt_of_mul_lt_mul_left lowA,ah,Nat.lt_of_mul_lt_mul_left lowB,bh⟩
  have pd := pp.dvd_mul.mp ((dvd_mul_right p q).trans both)
  have qd := qp.dvd_mul.mp ((dvd_mul_left q p).trans both)
  rcases pd with pu|pv <;> rcases qd with qu|qv
  · exact False.elim (nu (cop.mul_dvd_of_dvd_of_dvd pu qu))
  · exact orient product pu qv hu hv
  · exact orient ((Nat.mul_comm v u).trans product) pv qu hv hu
  · exact False.elim (nv (cop.mul_dvd_of_dvd_of_dvd pv qv))

/-- The factor on either side need not itself be prime. Both lower and
upper endpoints are strict, with the larger prime named q. -/
def Window (p q c : ℕ) : Prop :=
  ∃ a b : ℕ, c=a*b ∧ q<8*a ∧ a<4*q ∧ p<8*b ∧ b<4*p

/-- Two nonzero disjoint mask values with an exact square force a
companion factorization in the indicated ranges, even for an arbitrary
third residual group. -/
theorem square_window {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (large : 5≤p) (lt : p<q)
    (f g : ℕ→Bool) (apart : ∀ a∈target (p*q), f a.1=true → g a.1=false)
    (sn : selected f (p*q)≠0) (tn : selected g (p*q)≠0) {w : ℤ}
    (square : w^2=discriminant (p*q:ℕ) (selected f (p*q)) (selected g (p*q))) :
    Window p q (companion (p*q) f g) := by
  let n := p*q
  let s := selected f n
  let t := selected g n
  let r := Int.sqrt (discriminant n s t)
  let u := s-t-r
  let v := s-t+r
  let X := low n s t+s
  let Y := high n s t+s
  have pos : 0<n := Nat.mul_pos pp.pos qp.pos
  have odd : Odd n := (pp.odd_of_ne_two (by omega)).mul (qp.odd_of_ne_two (by omega))
  have noThree : ¬3∣n := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with dp|dq
    · have := (Nat.dvd_prime pp).mp dp; omega
    · have := (Nat.dvd_prime qp).mp dq; omega
  have test : r^2=discriminant n s t := by
    change (Int.sqrt (discriminant n s t))^2=discriminant n s t
    rw [←square,show w^2=w*w by ring,Int.sqrt_eq,Int.natCast_natAbs,sq_abs,sq]
  have budget := mask_budget pos f g apart
  change |s|+|t|+|(n:ℤ)-s-t|<2*(n:ℤ) at budget
  obtain ⟨hu,hv⟩ := bracket_bounds budget test
  obtain ⟨hi,lo⟩ := square_halves test
  have xu : 2*X=(n:ℤ)+u := by dsimp only [X,u,r]; linear_combination lo
  have yv : 2*Y=(n:ℤ)+v := by dsimp only [Y,v,r]; linear_combination hi
  have sum : X+Y=(n:ℤ)+s-t := by dsimp only [X,Y]; linear_combination square_sum test
  have prod : X*Y=(n:ℤ)*s := (mul_comm X Y).trans (square_shifted_product test)
  have noU : ¬n∣u.natAbs := by
    intro h
    exact noThree (three_of_saturated pos f g apart rfl rfl sn tn sum prod
      (half odd xu (Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using h))))
  have noV : ¬n∣v.natAbs := by
    intro h
    exact noThree (three_of_saturated pos f g apart rfl rfl sn tn ((add_comm Y X).trans sum)
      ((mul_comm Y X).trans prod) (half odd yv (Int.natAbs_dvd_natAbs.mp
        (by simpa only [Int.natAbs_natCast] using h))))
  have bracket_prod : u*v=(n:ℤ)*(2*(s+t)-n) := by
    dsimp only [u,v]
    change r^2=((n:ℤ)-s-t)^2-4*s*t at test
    linear_combination -test
  have mag : u.natAbs*v.natAbs=n*companion n f g := by
    rw [←Int.natAbs_mul,bracket_prod,Int.natAbs_mul,Int.natAbs_natCast]
    rfl
  have cap {x : ℤ} (h : |x|<4*(n:ℤ)) : x.natAbs<4*n := by
    rw [←Int.natCast_natAbs] at h
    exact_mod_cast h
  exact split_ranges pp qp lt mag noU noV (comparable pos f g apart).1 (cap hu) (cap hv)

/-- Every prime dividing such a companion must lie below four times
the larger input prime. A certified prime divisor already tests this. -/
theorem prime_divisor_lt {p q c l : ℕ} (window : Window p q c) (order : p≤q)
    (prime : l.Prime) (dvd : l∣c) : l<4*q := by
  obtain ⟨a,b,rfl,qa,aq,pb,bp⟩ := window
  rcases prime.dvd_mul.mp dvd with da|db
  · exact (Nat.le_of_dvd (by omega : 0<a) da).trans_lt aq
  · exact (Nat.le_of_dvd (by omega : 0<b) db).trans_lt (bp.trans_le (Nat.mul_le_mul_left _ order))

/-- The test depends only on the product once the factor balance q<2p
is known. A prime divisor with l²≥32N excludes the residual choice. -/
theorem balanced_prime_divisor {p q c l : ℕ} (window : Window p q c) (order : p≤q) (balance : q<2*p)
    (prime : l.Prime) (dvd : l∣c) : l^2<32*(p*q) := by
  have lt := prime_divisor_lt window order prime dvd
  have square := Nat.pow_lt_pow_left lt (by decide : 2≠0)
  have bound := Nat.mul_lt_mul_of_pos_right balance (by omega : 0<q)
  nlinarith only [square,bound]

end PrimeFactors.SignedBandCompanionDivisors
