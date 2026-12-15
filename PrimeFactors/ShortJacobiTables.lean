import PrimeFactors.SmallModulusCollisionRows
import PrimeFactors.ReciprocalDivisorClasses
import PrimeFactors.WeightSlopeCover
import PrimeFactors.UniformDivisorCount

/-! Compact tables for a positive Jacobi class. Denominators need not be units.
At a split g = gcd(b,d), the lifted sign factors over g and d/g even when
those two moduli have a common prime divisor. -/

namespace PrimeFactors.ShortJacobiTables
open Finset ReciprocalSumCharacter

/-- Only indices up to sqrt d in absolute value are needed in these tables. -/
noncomputable def lookup (d b : ℕ) (a x : ℤ) : ℤ :=
  let g := d.gcd b
  let h := d/g
  jacobiSym (x % g) g * (jacobiSym (↑(b/g : ℕ)) h * jacobiSym a h)

/-- The lifted numerator is g*a. Its sign is read from the tables at
a, b/g and the remainder of x modulo g. -/
theorem read_lift {d b : ℕ} (dp : 0 < d) {x a : ℤ}
    (lift : (b:ℤ)*x ≡ (d.gcd b:ℤ)*a [ZMOD d]) :
    lookup d b a x = jacobiSym x d := by
  let g := d.gcd b
  let h := d/g
  let u := b/g
  have gp : 0 < g := Nat.gcd_pos_of_pos_left b dp
  have gd : g ∣ d := Nat.gcd_dvd_left ..
  have gb : g ∣ b := Nat.gcd_dvd_right ..
  have dh : g*h = d := Nat.mul_div_cancel' gd
  have ub : g*u = b := Nat.mul_div_cancel' gb
  have hp : h ≠ 0 := by intro e; rw [e,mul_zero] at dh; omega
  have unit : u.Coprime h := (Nat.coprime_div_gcd_div_gcd gp).symm
  have uc : (u:ℤ).gcd h = 1 := by rw [Int.gcd_natCast_natCast]; exact unit
  have rel : (u:ℤ)*x ≡ a [ZMOD h] := by
    apply Int.modEq_iff_dvd.mpr
    apply Int.dvd_of_mul_dvd_mul_left (show (g:ℤ) ≠ 0 by positivity)
    rw [mul_sub,←mul_assoc,←Nat.cast_mul,←Nat.cast_mul,dh,ub]
    exact Int.modEq_iff_dvd.mp lift
  change jacobiSym (x % g) g * (jacobiSym u h * jacobiSym a h) = _
  rw [←jacobiSym.mod_left,←jacobiSym.mod_left' rel.eq, jacobiSym.mul_left]
  conv_rhs => rw [←dh,jacobiSym.mul_right' _ gp.ne' hp]
  rcases jacobiSym.eq_one_or_neg_one uc with e|e <;> simp [e]

private theorem short {d : ℕ} (big : 1 < d) (x : ℤ) :
    ∃ (b : ℕ) (a : ℤ), 0 < b ∧ b ≤ d.sqrt ∧ a.natAbs ≤ d.sqrt / d.gcd b ∧
      (b:ℤ)*x ≡ (d.gcd b:ℤ)*a [ZMOD d] := by
  have dp : 0 < d := by omega
  have sp : 0 < d.sqrt := Nat.sqrt_pos.mpr dp
  obtain ⟨B,t,bp,cap,dv,lim,_⟩ :=
    SmallModulusCollisionRows.one_sided_tie x (by exact_mod_cast dp : 0 < (d:ℤ)) sp
  let b := B.toNat
  have cast : (b:ℤ) = B := Int.toNat_of_nonneg bp.le
  let g := d.gcd b
  have gp : 0 < g := Nat.gcd_pos_of_pos_left b dp
  have gd : (g:ℤ) ∣ d := by exact_mod_cast Nat.gcd_dvd_left d b
  have gb : (g:ℤ) ∣ B := cast ▸ (by exact_mod_cast Nat.gcd_dvd_right d b : (g:ℤ) ∣ b)
  have gt := dvd_sub (dvd_mul_of_dvd_left gb x) (gd.trans dv)
  rw [sub_sub_cancel] at gt
  obtain ⟨a,ha⟩ := gt
  have bd : t.natAbs ≤ d.sqrt := by
    have le : (d.sqrt+1)*t.natAbs ≤ d := by
      zify
      exact lim
    by_contra bad
    have hl : d.sqrt.succ ≤ t.natAbs := by omega
    exact (not_le_of_gt (Nat.lt_succ_sqrt d)) ((Nat.mul_le_mul_left _ hl).trans le)
  refine ⟨b,a,by omega,by omega,(Nat.le_div_iff_mul_le gp).mpr ?_,?_⟩
  · simpa only [ha,Int.natAbs_mul,Int.natAbs_natCast,mul_comm] using bd
  · apply Int.modEq_iff_dvd.mpr
    rw [cast,←ha]
    exact (dvd_sub_comm.mpr dv)

/-- Every sign-positive integer is obtained, and every output is positive.
Enumerate denominators b and signed numerators a, solve the single congruence
by inverting b/g modulo d/g and run over the g lifts. -/
theorem positive_iff {d : ℕ} (big : 1 < d) (x : ℤ) :
    jacobiSym x d = 1 ↔
      ∃ (b : ℕ) (a : ℤ), 0 < b ∧ b ≤ d.sqrt ∧ a.natAbs ≤ d.sqrt / d.gcd b ∧
        (b:ℤ)*x ≡ (d.gcd b:ℤ)*a [ZMOD d] ∧ lookup d b a x = 1 := by
  constructor
  · intro pass
    obtain ⟨b,a,bp,cap,small,lift⟩ := short big x
    exact ⟨b,a,bp,cap,small,lift,(read_lift (by omega) lift).trans pass⟩
  · rintro ⟨b,a,_,_,_,lift,yes⟩
    exact (read_lift (by omega) lift).symm.trans yes

/-- One congruence has at most g lifts for positive numerator, and the same
bound for negative numerator. The zero numerator cannot give a unit. -/
theorem no_zero {d b : ℕ} (pos : 0 < b) (small : b < d) {x : ℕ}
    (unit : x.Coprime d) (lift : (b:ℤ)*x ≡ 0 [ZMOD d]) : False := by
  have h : d ∣ b*x := by exact_mod_cast Int.modEq_zero_iff_dvd.mp lift
  exact (not_le_of_gt small) (Nat.le_of_dvd pos (unit.symm.dvd_of_dvd_mul_right h))

/-- The nonzero signed numerator loops for a fixed denominator inspect
at most twice the square root many lifts, including nonunits and duplicates. -/
theorem lifts_per_denominator (d b : ℕ) (dp : 0 < d) :
    ∑ a ∈ WeightSlopeCover.coefficients d.sqrt (d.gcd b),
      (WeightSlopeCover.fiber d b (d.gcd b*a)).card ≤ 2*d.sqrt := by
  apply (sum_le_sum (fun a _ => WeightSlopeCover.fiber_bound (a:=b) dp
    ((d.gcd b:ℤ)*a))).trans
  rw [sum_const, smul_eq_mul, WeightSlopeCover.coefficients_card,mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)

/-- One table per encountered gcd. The small-index signs at modulus d/g
can be reflected for negative arguments because d/g is odd. -/
noncomputable def calls (d : ℕ) :=
  ∑ g ∈ (Icc 1 d.sqrt).image (d.gcd), (d.sqrt / g + g)

theorem calls_le {d : ℕ} (dp : 0 < d) :
    calls d ≤ d.divisors.card * (2*d.sqrt) := by
  have sub : (Icc 1 d.sqrt).image (d.gcd) ⊆ d.divisors := by
    intro g hg
    obtain ⟨b,_,rfl⟩ := mem_image.mp hg
    exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left d b,dp.ne'⟩
  apply le_trans _ (Nat.mul_le_mul_right _ (card_le_card sub))
  rw [←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro g hg
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hg
  obtain ⟨bp,cap⟩ := mem_Icc.mp hb
  have := Nat.le_of_dvd bp (Nat.gcd_dvd_right d b)
  have := Nat.div_le_self d.sqrt (d.gcd b)
  omega

set_option exponentiation.threshold 100000 in
theorem below_1000 {d : ℕ} (dp : 0 < d) (cap : d < 2^1000) :
    calls d < 2^641 := by
  have dc : d.divisors.card < 2^140 := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 336≠0)).mp
    refine (UniformDivisorCount.below_power_two dp cap).trans ?_
    rw [←pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  have rad : d.sqrt < 2^500 := Nat.sqrt_lt.mpr (by rw [←pow_add]; exact cap)
  refine (calls_le dp).trans_lt ((Nat.mul_lt_mul_of_pos_right dc (by
    have := Nat.sqrt_pos.mpr dp
    positivity)).trans_le ?_)
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 rad.le)).trans_eq (by ring)

/-- Reflection lets the generator solve only the positive-numerator
congruences. A zero symbol yields no output on either side. -/
theorem oriented_iff {d : ℕ} (three : d%4 = 3) {x : ℕ} (small : x < d) :
    jacobiSym (x:ℤ) d = 1 ↔
      ∃ (b a y : ℕ), 0 < b ∧ b ≤ d.sqrt ∧ 0 < a ∧ a ≤ d.sqrt / d.gcd b ∧ y < d ∧
        (b:ℤ)*y ≡ (d.gcd b:ℤ)*a [ZMOD d] ∧
        ((lookup d b a y = 1 ∧ x = y) ∨ (lookup d b a y = -1 ∧ x = d-y)) := by
  have big : 1 < d := by omega
  have reflect (z : ℕ) (hz : z ≤ d) :
      jacobiSym ((d-z:ℕ):ℤ) d = -jacobiSym (z:ℤ) d := by
    have eq : ((d-z:ℕ):ℤ) ≡ -(z:ℤ) [ZMOD d] := by
      rw [Nat.cast_sub hz]
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-1, by ring⟩
    rw [jacobiSym.mod_left' eq.eq,jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),
        ZMod.χ₄_nat_three_mod_four three,neg_one_mul]
  constructor
  · intro pass
    have unit : x.Coprime d := by
      by_contra bad
      have z := jacobiSym.eq_zero_iff.mpr ⟨(by omega : d ≠ 0), (by
        rw [Int.gcd_natCast_natCast]; exact bad : (x:ℤ).gcd d ≠ 1)⟩
      omega
    obtain ⟨b,a,bp,cap,bd,lift,yes⟩ := (positive_iff big _).mp pass
    have nz : a ≠ 0 := by
      rintro rfl
      rw [mul_zero] at lift
      exact no_zero bp (cap.trans_lt (Nat.sqrt_lt_self big)) unit lift
    rcases lt_or_gt_of_ne nz with h|h
    · have xp : 0 < x := by
        by_contra! h
        have hx : x=0 := by omega
        rw [hx,Nat.coprime_zero_left] at unit
        omega
      have other : (b:ℤ)*((d-x:ℕ):ℤ) ≡ (d.gcd b:ℤ)*a.natAbs [ZMOD d] := by
        rw [Nat.cast_sub small.le,Int.natCast_natAbs,abs_of_neg h]
        apply Int.modEq_iff_dvd.mpr
        obtain ⟨k,e⟩ := Int.modEq_iff_dvd.mp lift
        exact ⟨-k-b,by linear_combination -e⟩
      exact ⟨b,a.natAbs,d-x,bp,cap,Int.natAbs_pos.mpr nz,bd,by omega,other,Or.inr ⟨(read_lift (by omega) other).trans
        ((reflect x small.le).trans (by rw [pass])),by omega⟩⟩
    · rw [← abs_of_pos h,←Int.natCast_natAbs] at lift yes
      exact ⟨b,a.natAbs,x,bp,cap,Int.natAbs_pos.mpr nz,bd,small,lift,Or.inl ⟨yes,rfl⟩⟩
  · rintro ⟨b,a,y,_,_,_,_,hy,lift,h⟩
    rw [read_lift (by omega) lift] at h
    rcases h with ⟨p,rfl⟩|⟨p,rfl⟩
    · exact p
    · rw [reflect y hy.le,p,neg_neg]

/-- At most d raw lifts in the oriented construction before removing repetitions.
This counts modular work separately from direct calls of the Jacobi symbol. -/
theorem oriented_work {d : ℕ} (dp : 0 < d) :
    ∑ b ∈ Icc 1 d.sqrt, ∑ a ∈ Icc 1 (d.sqrt / d.gcd b),
      (WeightSlopeCover.fiber d b (d.gcd b*a)).card ≤ d := by
  have bound (b : ℕ) :
      ∑ a ∈ Icc 1 (d.sqrt / d.gcd b),
        (WeightSlopeCover.fiber d b (d.gcd b*a)).card ≤ d.sqrt := by
    apply (sum_le_sum (fun (a : ℕ) _ => WeightSlopeCover.fiber_bound (a:=b) dp
      ((d.gcd b:ℤ)*a))).trans
    rw [sum_const, smul_eq_mul, Nat.card_Icc]
    simpa using Nat.div_mul_le_self d.sqrt (d.gcd b)
  apply (sum_le_sum (fun b _ => bound b)).trans
  rw [sum_const,smul_eq_mul,Nat.card_Icc]
  simpa using (Nat.le_sqrt.mp (le_refl d.sqrt))


/-- The gcd groups are closed under taking positive divisors. Consequently
a composite group's low table can be assembled from two earlier tables. -/
noncomputable def groups (d : ℕ) := (Icc 1 d.sqrt).image (d.gcd)

theorem mem_groups {d g : ℕ} (dp : 0 < d) :
    g ∈ groups d ↔ g ∣ d ∧ g ≤ d.sqrt := by
  constructor
  · intro h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    obtain ⟨bp,lim⟩ := mem_Icc.mp hb
    exact ⟨Nat.gcd_dvd_left d b,(Nat.le_of_dvd bp (Nat.gcd_dvd_right d b)).trans lim⟩
  · rintro ⟨dv,lim⟩
    exact mem_image.mpr ⟨g,mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos dv dp,lim⟩,
      Nat.gcd_eq_right dv⟩

theorem share {d e f : ℕ} (dp : 0 < d) (hg : e*f ∈ groups d) (x : ℤ) :
    e ∈ groups d ∧ f ∈ groups d ∧
      jacobiSym x (e*f) = jacobiSym (x%e) e * jacobiSym (x%f) f := by
  obtain ⟨dv,lim⟩ := (mem_groups dp).mp hg
  have ep := (dvd_mul_right e f).trans dv
  have fp := (dvd_mul_left f e).trans dv
  have p := Nat.pos_of_dvd_of_pos dv dp
  refine ⟨(mem_groups dp).mpr ⟨ep,(Nat.le_of_dvd p (dvd_mul_right e f)).trans lim⟩,
    (mem_groups dp).mpr ⟨fp,(Nat.le_of_dvd p (dvd_mul_left f e)).trans lim⟩,?_⟩
  rw [←jacobiSym.mod_left,←jacobiSym.mod_left,jacobiSym.mul_right' _
    (Nat.pos_of_dvd_of_pos ep dp).ne' (Nat.pos_of_dvd_of_pos fp dp).ne']

private theorem harmonic (B k : ℕ) :
    ∑ g ∈ Ico 1 (2^k), B/g ≤ k*B := by
  induction k with
  | zero => simp
  | succ k ih =>
    have first : 1 ≤ (2:ℕ)^k := Nat.one_le_pow _ _ (by decide)
    have second : (2:ℕ)^k ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [←sum_Ico_consecutive (fun g => B/g) first second, Nat.succ_mul]
    apply Nat.add_le_add ih
    apply (sum_le_sum (fun g hg => Nat.div_le_div_left (mem_Ico.mp hg).1
      (show 0 < (2:ℕ)^k by positivity))).trans
    rw [sum_const, smul_eq_mul, Nat.card_Ico,pow_succ,mul_two,Nat.add_sub_cancel]
    exact Nat.mul_div_le B _

/-- Count a single value at modulus one, prime low tables and all the
high tables. No direct signs at composite low moduli are needed. -/
noncomputable def sharedCalls (d : ℕ) :=
  1 + (∑ g ∈ (groups d).filter Nat.Prime, g) + ∑ g ∈ groups d, d.sqrt/g

set_option exponentiation.threshold 4096 in
theorem shared_below_1000 {d : ℕ} (dp : 0 < d) (cap : d < 2^1000) :
    sharedCalls d < 2^511 := by
  have rad : d.sqrt < 2^500 := Nat.sqrt_lt.mpr (by rw [←pow_add]; exact cap)
  have old : d.primeFactors.card < 1000 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    calc
      2 ^ d.primeFactors.card ≤ ∏ p ∈ d.primeFactors, p :=
        pow_card_le_prod _ _ _ fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ d := Nat.le_of_dvd dp (Nat.prod_primeFactors_dvd d)
      _ < _ := cap
  have sub : (groups d).filter Nat.Prime ⊆ d.primeFactors := by
    intro g hg
    obtain ⟨h,pr⟩ := mem_filter.mp hg
    exact Nat.mem_primeFactors.mpr ⟨pr,((mem_groups dp).mp h).1,dp.ne'⟩
  have low : (∑ g ∈ (groups d).filter Nat.Prime, g) ≤ 1000*d.sqrt := calc
    _ ≤ ∑ _g ∈ (groups d).filter Nat.Prime, d.sqrt :=
      sum_le_sum (fun _ hg => ((mem_groups dp).mp (mem_filter.mp hg).1).2)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_le_card sub).trans old.le)
  have contains : groups d ⊆ Ico 1 (2^500) := by
    intro g hg
    obtain ⟨dv,h⟩ := (mem_groups dp).mp hg
    exact mem_Ico.mpr ⟨Nat.pos_of_dvd_of_pos dv dp, h.trans_lt rad⟩
  have high : (∑ g ∈ groups d, d.sqrt/g) ≤ 500*d.sqrt :=
    (sum_le_sum_of_subset contains).trans (harmonic _ _)
  unfold sharedCalls
  omega

end PrimeFactors.ShortJacobiTables
