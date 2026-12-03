import PrimeFactors.UniformLucasNormExact
import PrimeFactors.FermatPassPopulation

/-! Average over actual distinct 1024-bit primes with a full-width product,
then over all unit norms for the selected trace. The trace may be chosen
after seeing the product. -/
namespace PrimeFactors.UniformLucasNormPopulation

open Finset MixedPrefixSample UniformLucasNormCount
open private mem_primes mem_sample from PrimeFactors.MixedPrefixSample
open private eligible_props prime_props from PrimeFactors.SingleBasePopulation

set_option exponentiation.threshold 8192
attribute [local irreducible] primes ordered
private theorem product_wide {z : ℕ×ℕ} (hz : z∈eligible) : 2*X^2≤z.1*z.2 := by
  have ho : z∈ordered (fun _=>True) := (mem_filter.mp hz).1
  exact (mem_ordered.mp ho).2.2.2.1
attribute [local irreducible] eligible

private def half (p : ℕ) (s : Bool) := neighbor p s/2

private theorem half_data {p : ℕ} (mem : p∈primes) (s : Bool) :
    neighbor p s=2*half p s ∧ 0<half p s ∧ half p s≤X := by
  obtain ⟨⟨lo,hi⟩,pp⟩:=mem_primes.mp mem
  have room : 2<X := by decide +kernel
  have parity := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  cases s <;> simp only [half,neighbor,shift,Bool.false_eq_true,if_false,if_true,Nat.add_zero] <;> omega

private theorem half_inj {p q : ℕ} (hp : p∈primes) (hq : q∈primes) (s : Bool)
    (eq : half p s=half q s) : p=q := by
  have e := (half_data hp s).1.trans ((congrArg (2*·) eq).trans (half_data hq s).1.symm)
  have a := (prime_props hp).2.2.one_lt
  have b := (prime_props hq).2.2.one_lt
  dsimp only [neighbor] at e
  omega

private theorem image_mass {S : Finset (ℕ×ℕ)} {U : ℕ} (f : ℕ×ℕ→ℕ×ℕ)
    (inj : Set.InjOn f (↑S)) (bounds : ∀z∈S, 1<(f z).1 ∧ (f z).1-1≤U ∧ 1<(f z).2 ∧ (f z).2-1≤U) :
    ∑ z∈S, (((f z).1-1).gcd ((f z).2-1))^2≤U^3 := by
  have mass := FermatPassPopulation.square_mass U (S.image f) (by
    rintro _ hz
    obtain ⟨z,hmem,rfl⟩:=mem_image.mp hz
    exact bounds z hmem)
  rwa [sum_image inj] at mass

private def packed (s : Bool×Bool) (z : ℕ×ℕ) := (half z.1 s.1+1,half z.2 s.2+1)

private theorem packed_inj {S : Finset (ℕ×ℕ)} (s : Bool×Bool)
    (support : ∀z∈S,z.1∈primes ∧ z.2∈primes) : Set.InjOn (packed s) (↑S) := by
  intro x hx y hy e
  have a := support x hx
  have b := support y hy
  have l : half x.1 s.1+1=half y.1 s.1+1 := congrArg Prod.fst e
  have r : half x.2 s.2+1=half y.2 s.2+1 := congrArg Prod.snd e
  exact Prod.ext (half_inj a.1 b.1 s.1 (Nat.add_right_cancel l)) (half_inj a.2 b.2 s.2 (Nat.add_right_cancel r))

private theorem packed_bounds (s : Bool×Bool) (z : ℕ×ℕ) (hz : z∈eligible) :
    1<(packed s z).1 ∧ (packed s z).1-1≤X ∧ 1<(packed s z).2 ∧ (packed s z).2-1≤X := by
  obtain ⟨p,q,_⟩:=eligible_props hz
  obtain ⟨_,pl,ph⟩:=half_data p s.1
  obtain ⟨_,ql,qh⟩:=half_data q s.2
  dsimp only [packed]
  omega

private theorem half_bound (s : Bool×Bool) (z : ℕ×ℕ) (hz : z∈eligible) :
    ((common z.1 z.2 s-1)/2)^2≤(((packed s z).1-1).gcd ((packed s z).2-1))^2 := by
  obtain ⟨p,q,_⟩:=eligible_props hz
  simp only [packed,Nat.add_sub_cancel]
  apply Nat.pow_le_pow_left
  rw [common,(half_data p s.1).1,(half_data q s.2).1,Nat.gcd_mul_left]
  omega

/-- In each sign class the signed prime neighbors are even. Halving them
retains injectivity and puts both coordinates in the interval [1,X]. -/
theorem sign_mass (s : Bool×Bool) :
    ∑ z∈eligible, ((common z.1 z.2 s-1)/2)^2 ≤ X^3 :=
  (sum_le_sum (half_bound s)).trans (image_mass (packed s) (packed_inj s (fun z hz=>⟨(eligible_props (z:=z) hz).1,(eligible_props (z:=z) hz).2.1⟩)) (packed_bounds s))

/-- The conditional fraction of uniformly drawn unit norms which pass,
including any automatic zero that happens to be drawn. -/
noncomputable def rate (P : ℤ) (n : ℕ) : ℚ := ((passing P n).card:ℚ)/n.totient

noncomputable def mean (trace : ℕ→ℤ) : ℚ :=
  (∑ z∈eligible, rate (trace (z.1*z.2)) (z.1*z.2))/eligible.card

private theorem phi_lower {z : ℕ×ℕ} (hz : z∈eligible) : 3*X^2 ≤ 2*(z.1*z.2).totient := by
  obtain ⟨p,q,lt⟩:=eligible_props hz
  obtain ⟨⟨_,ph⟩,pp⟩:=mem_primes.mp p
  obtain ⟨⟨_,qh⟩,qp⟩:=mem_primes.mp q
  have wide := product_wide hz
  rw [Nat.totient_mul ((Nat.coprime_primes pp qp).mpr lt.ne),Nat.totient_prime pp,Nat.totient_prime qp]
  have ap : z.1-1+1=z.1 := Nat.sub_add_cancel pp.one_lt.le
  have aq : z.2-1+1=z.2 := Nat.sub_add_cancel qp.one_lt.le
  have e : (z.1-1)*(z.2-1)+z.1+z.2=z.1*z.2+1 := by
    nlinarith only [ap,aq,congrArg₂ Nat.mul ap aq]
  have cap : 8*X≤X^2 := by decide +kernel
  omega

/-- The same estimate applies to any denominator that dominates three
halves of the squared lower prime endpoint. -/
private theorem rate_bound (trace : ℕ→ℤ) (denominator : ℕ→ℕ)
    (unit : ∀z∈eligible,(trace (z.1*z.2)).natAbs.Coprime (z.1*z.2))
    (lower : ∀z∈eligible,3*X^2≤2*denominator (z.1*z.2)) :
    (∑ z∈eligible, ((passing (trace (z.1*z.2)) (z.1*z.2)).card:ℚ)/denominator (z.1*z.2))/eligible.card
      <1/(2:ℚ)^997 := by
  have total : (∑ z∈eligible, (passing (trace (z.1*z.2)) (z.1*z.2)).card)≤4*X^3 := by
    calc
      _ ≤ ∑ z∈eligible, ∑ s : Bool×Bool, ((common z.1 z.2 s-1)/2)^2 := by
        apply sum_le_sum
        intro z hz
        obtain ⟨p,q,lt⟩:=eligible_props hz
        obtain ⟨pl,_,pp⟩:=prime_props p
        obtain ⟨ql,_,qp⟩:=prime_props q
        have big : 2<X := by decide +kernel
        exact bound _ pp qp lt.ne (by omega) (by omega) (unit z hz)
      _ = ∑ s : Bool×Bool, ∑ z∈eligible, ((common z.1 z.2 s-1)/2)^2 := sum_comm
      _ ≤ ∑ _s : Bool×Bool, X^3 := sum_le_sum fun s _=>sign_mass s
      _ = _ := by simp
  have tQ : (∑ z∈eligible, ((passing (trace (z.1*z.2)) (z.1*z.2)).card:ℚ))≤4*(X:ℚ)^3 := by exact_mod_cast total
  have xpos : 0<(X:ℚ) := by exact_mod_cast (by decide +kernel : 0<X)
  let r (z : ℕ×ℕ) : ℚ := ((passing (trace (z.1*z.2)) (z.1*z.2)).card:ℚ)/denominator (z.1*z.2)
  have one (z : ℕ×ℕ) (hz : z∈eligible) : 3*(X:ℚ)^2*r z ≤
      2*((passing (trace (z.1*z.2)) (z.1*z.2)).card:ℚ) := by
    have den : 3*(X:ℚ)^2≤2*(denominator (z.1*z.2):ℚ) := by exact_mod_cast lower z hz
    have pos : 0<(denominator (z.1*z.2):ℚ) := by nlinarith
    dsimp only [r]
    rw [←mul_div_assoc,div_le_iff₀ pos,mul_right_comm (2:ℚ)]
    exact mul_le_mul_of_nonneg_right den (by positivity)
  have cc := sum_le_sum one
  rw [←mul_sum,←mul_sum] at cc
  have cap := cc.trans (mul_le_mul_of_nonneg_left tQ (by decide : (0:ℚ)≤2))
  have den := ChebyshevPrimeSample.eligible_count
  have num : 2^997*(8*X)*21000000≤3*2^2046 := by decide +kernel
  have key : 2^997*(8*X)<3*eligible.card := by
    apply Nat.lt_of_mul_lt_mul_right (a:=21000000)
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using num.trans_lt (Nat.mul_lt_mul_of_pos_left den (by decide : 0<3))
  have kq : (2:ℚ)^997*(8*X)<3*(eligible.card:ℚ) := by exact_mod_cast key
  have ep : 0<(eligible.card:ℚ) := by exact_mod_cast (show 0<eligible.card by omega)
  change (∑ z∈eligible, r z)/eligible.card<_
  rw [div_lt_div_iff₀ ep (by positivity),one_mul]
  have sx : 3*(∑ z∈eligible, r z)≤8*X := by
    apply le_of_mul_le_mul_left (a:=(X:ℚ)^2) _ (by positivity)
    linarith only [cap]
  nlinarith only [kq,mul_le_mul_of_nonneg_left sx (by positivity : 0≤(2:ℚ)^997)]

/-- The public trace selection is arbitrary provided it is a unit.
The norm is sampled uniformly from all units of the given product. -/
theorem mean_lt (trace : ℕ→ℤ) (unit : ∀z∈eligible,(trace (z.1*z.2)).natAbs.Coprime (z.1*z.2)) :
    mean trace<1/(2:ℚ)^997 :=
  rate_bound trace Nat.totient unit (fun _ hz=>phi_lower hz)

/-- Mean when sampling uniformly after the norm and discriminant have
both passed the public coprimality tests. -/
noncomputable def validMean (trace : ℕ→ℤ) : ℚ :=
  (∑ z∈eligible, ((passing (trace (z.1*z.2)) (z.1*z.2)).card:ℚ)/
    (UniformLucasNormExact.valid (trace (z.1*z.2)) (z.1*z.2)).card)/eligible.card

theorem valid_mean_lt (trace : ℕ→ℤ) (unit : ∀z∈eligible,(trace (z.1*z.2)).natAbs.Coprime (z.1*z.2)) :
    validMean trace<1/(2:ℚ)^997 := by
  apply rate_bound trace (fun n=>(UniformLucasNormExact.valid (trace n) n).card) unit
  intro z hz
  obtain ⟨p,q,lt⟩:=eligible_props hz
  obtain ⟨⟨pl,ph⟩,pp⟩:=mem_primes.mp p
  obtain ⟨⟨ql,qh⟩,qp⟩:=mem_primes.mp q
  have room : 2<X := by decide +kernel
  have wide := product_wide hz
  rw [UniformLucasNormExact.valid_count _ pp qp lt.ne (by omega) (by omega) (unit z hz)]
  have ap : z.1-2+2=z.1 := Nat.sub_add_cancel (by omega)
  have aq : z.2-2+2=z.2 := Nat.sub_add_cancel (by omega)
  have e : (z.1-2)*(z.2-2)+2*z.1+2*z.2=z.1*z.2+4 := by
    nlinarith only [ap,aq,congrArg₂ Nat.mul ap aq]
  have cap : 16*X≤X^2 := by decide +kernel
  omega

end PrimeFactors.UniformLucasNormPopulation
