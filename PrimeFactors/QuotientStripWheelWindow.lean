import PrimeFactors.QuotientStripSurvivingBlocks
import PrimeFactors.QuotientStripOddRootPairs
import PrimeFactors.FullWidthQuarticLaterMidpoint

/-!
# Distinct positive square-test inputs after a larger quotient-strip wheel

In every full strip ending before the cutoff, enumerate the rounded integer
chord interval of its selected direction. Keep a positive discriminant exactly
when its label is in [0,N) and has a factor pair modulo M. Take the
union over strips so each discriminant is counted once. The counted integers
can be integer squares or nonsquares.

One forced label per primitive direction suffices for the lower bound. A larger
wheel requires a smaller grid of directions. The existing rectangle-energy and
odd-semiprime root bounds limit collisions between the resulting discriminants.
-/

namespace PrimeFactors.QuotientStripWheelWindow

open Finset QuotientStripDiscriminantMultiplicity QuotientStripSlopePopulation
open QuotientStripScheduleCost QuotientStripSlopeRestart QuotientStripSurvivingBlocks
open QuotientStripForcedLabels QuotientStripWideSlopeGeometry

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
attribute [local irreducible] QuotientStripSlopePopulation.directions

/-- Exact weighted-label compatibility with a factor pair modulo M. -/
def LocalPair (M n : ℕ) (d : Pair) (z : ℤ) : Prop :=
  ∃ x y : ZMod M, x*y=n ∧ (d.1:ZMod M)*x+d.2*y=z

/-- The pair (1,N) gives one particular residue class that always passes. -/
theorem canonical_pair {M n : ℕ} {d : Pair} {z : ℤ}
    (cls : z ≡ (d.1:ℤ)+n*d.2 [ZMOD M]) : LocalPair M n d z := by
  refine ⟨1,n,one_mul _,?_⟩
  have eqn := (ZMod.intCast_eq_intCast_iff _ _ M).mpr cls
  push_cast at eqn
  rw [mul_one,mul_comm (d.2:ZMod M)]
  exact eqn.symm

/-- A pair passing the joint wheel projects to every divisor wheel, including
its small-prime and prime-power components. -/
theorem LocalPair.of_dvd {M m n : ℕ} {d : Pair} {z : ℤ}
    (localPair : LocalPair M n d z) (dvd : m∣M) : LocalPair m n d z := by
  obtain ⟨x,y,prod,label⟩ := localPair
  let f := ZMod.castHom dvd (ZMod m)
  exact ⟨f x,f y,by simpa using congrArg f prod,by simpa using congrArg f label⟩

theorem LocalPair.square {M n : ℕ} {d : Pair} {z : ℤ} (localPair : LocalPair M n d z) :
    IsSquare ((z^2-4*(weight d:ℤ)*n:ℤ) : ZMod M) := by
  obtain ⟨x,y,prod,label⟩ := localPair
  refine ⟨d.1*x-d.2*y,?_⟩
  dsimp only [weight]
  push_cast
  rw [←prod,←label]
  ring

/-- Distinct square-test inputs among all positive discriminants, using the
actual schedule, rounded endpoints and exact factor-pair gate. -/
noncomputable def tests (n origin cutoff M : ℕ) : Finset ℤ := by
  classical
  exact ((range (visits n origin cutoff)).filter fun i =>
    stopAt n origin i≤n.sqrt ∧ stopAt n origin i<cutoff).biUnion fun i =>
      let d := owner n origin i
      let a := startAt n origin i
      let b := stopAt n origin i
      ((Icc (Rounded.labelLow n a b d.1 d.2) (Rounded.labelHigh n a b d.1 d.2)).filter
        fun z => 0≤z ∧ z<(n:ℤ) ∧ 0<z^2-4*(weight d:ℤ)*n ∧ LocalPair M n d z).image
          fun z => z^2-4*(weight d:ℤ)*n

theorem mem_tests {n origin cutoff M : ℕ} {D : ℤ} :
    D∈tests n origin cutoff M ↔ ∃ i∈range (visits n origin cutoff),
      let d := owner n origin i
      let a := startAt n origin i
      let b := stopAt n origin i
      b≤n.sqrt ∧ b<cutoff ∧ ∃ z : ℤ,
        (Rounded.labelLow n a b d.1 d.2 ≤ z ∧ z ≤ Rounded.labelHigh n a b d.1 d.2) ∧
        (0≤z ∧ z<(n:ℤ)) ∧ 0<D ∧ LocalPair M n d z ∧ z^2-4*(weight d:ℤ)*n=D := by
  classical
  simp only [tests,mem_biUnion,mem_filter,mem_image,mem_Icc]
  constructor
  · rintro ⟨i,⟨idx,below,cut⟩,z,⟨ends,lo,hi,pos,localPair⟩,rfl⟩
    exact ⟨i,idx,below,cut,z,ends,⟨lo,hi⟩,pos,localPair,rfl⟩
  · rintro ⟨i,idx,below,cut,z,ends,⟨lo,hi⟩,pos,localPair,rfl⟩
    exact ⟨i,⟨idx,below,cut⟩,z,⟨ends,lo,hi,pos,localPair⟩,rfl⟩

/-- Each counted discriminant is positive and is a square modulo every divisor
of the wheel. Being an integer square is a separate test. -/
theorem surviving_discriminant {n origin cutoff M : ℕ} {D : ℤ} (h : D∈tests n origin cutoff M) :
    0<D ∧ ∀ m : ℕ, m∣M → IsSquare (D:ZMod m) := by
  obtain ⟨_,_,_,_,_,_,_,pos,pair,rfl⟩ := mem_tests.mp h
  exact ⟨pos,fun _ dvd => (pair.of_dvd dvd).square⟩

/-- The existing density and multiplicative-energy estimates give the collision
bound for a variable direction grid, once a surviving label in `(0,N)` is chosen. -/
theorem distinct_density {p q b : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (odd : Odd (p*q)) (blo : 20≤b) (bhi : b≤327) (z : Pair → ℤ)
    (bounded : ∀ d ∈ directions (2^b), 0 < z d ∧ z d < (p*q:ℕ)) :
    2^(2*b) < 500000*((directions (2^b)).image (discriminant (p*q) z)).card := by
  let B := (2:ℕ)^b
  let R := directions B
  let nD := (R.image (discriminant (p*q) z)).card
  have mass := size (B:=B) (Nat.pow_le_pow_right (by decide) blo)
  change 601*(B*B)<1000*R.card at mass
  have density : B*B<2*R.card := by omega
  have cap : 7*B≤2^(b+3) := by rw [pow_add]; dsimp [B]; omega
  have box (d) (hd : d∈R) : 0<d.1 ∧ d.1≤9*B ∧ 0<d.2 ∧ d.2≤7*B := by
    obtain ⟨u,v,ub,vb,_⟩ := properties hd
    exact ⟨u,ub,by omega,vb⟩
  have energy := QuotientStripRectangularEnergy.subset_energy R box cap
  have mult := QuotientStripOddRootPairs.two_fold hp hq ne odd R z bounded
  have econ : R.card^2 ≤ 2*nD*(9*B*(7*B)*(1+3*(b+3))) :=
    energy.trans (Nat.mul_le_mul_right _ mult)
  have coef : 8*63*(1+3*(b+3))≤500000 := by omega
  have key : (B*B)*(B*B) < (B*B)*(500000*nD) := calc
    _ < (2*R.card)*(2*R.card) := Nat.mul_self_lt_mul_self density
    _ = 4*R.card^2 := by ring
    _ ≤ 4*(2*nD*(9*B*(7*B)*(1+3*(b+3)))) := Nat.mul_le_mul_left _ econ
    _ = (B*B)*(8*63*(1+3*(b+3))*nD) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ coef)
  have bound : B*B < 500000*nD := Nat.lt_of_mul_lt_mul_left key
  rw [show 2*b=b+b by omega,pow_add]
  exact bound

/-- Choosing a smaller grid suffices for both the geometric denominator limit and
the new congruence spacing, uniformly for every direction in the grid. -/
theorem direction_budget {b M K r : ℕ} (root : 2^341≤r)
    (fit : 7*2^b*max (2^11) (32*(1+M*K))≤2^341)
    {d : Pair} (hd : d∈directions (2^b)) : 2^11*d.2≤r ∧ 32*d.2*(1+M*K)≤r := by
  have v := (properties hd).2.2.2.1
  have big := fit.trans root
  constructor
  · calc
      _ = d.2*2^11 := Nat.mul_comm ..
      _ ≤ _ := (Nat.mul_le_mul v (le_max_left _ _)).trans big
  · calc
      _ = d.2*(32*(1+M*K)) := by ring
      _ ≤ _ := (Nat.mul_le_mul v (le_max_right _ _)).trans big

/-- A selected label from a full scheduled block, including its distance from
the stationary minimum. -/
theorem selected_label {n origin cutoff M b : ℕ} (W : Window n origin cutoff) (bhi : b≤327)
    (width : 2≤M) (wheel : 24∣M) (fit : 7*2^b*max (2^11) (32*(1+M))≤2^341)
    {d : Pair} (hd : d∈directions (2^b)) :
    ∃ z : ℤ, 0<z ∧ z<(n:ℤ) ∧ z^2-4*(weight d:ℤ)*n∈tests n origin cutoff M ∧
      let center := 2*Real.sqrt ((d.1:ℝ)*d.2*n)
      center<(z:ℝ) ∧ (z:ℝ)≤center+1+M := by
  classical
  obtain ⟨cap,budget⟩ := direction_budget (K:=1) (QuotientStripTailCost.root_bounds W.low W.high).2.2.1
    (by simpa only [Nat.mul_one] using fit) hd
  obtain ⟨I,z,_,rows⟩ := wheel_for_each_fits W.low W.high W.late bhi width wheel hd cap budget
    (fun _ _ G => W.early.trans (stationary_fits G))
  obtain ⟨hi,own,row,cls,above,close⟩ := rows 0
  have pos := row.2.2.2.1
  have positive : 0<z 0 := by
    have nonnegative := row.1
    by_contra! nonpositive
    rw [le_antisymm nonpositive nonnegative] at pos
    have : 0 ≤ 4*((d.1*d.2:ℕ):ℤ)*n := by positivity
    linarith
  refine ⟨z 0,positive,row.2.1,?_,above,by simpa using close⟩
  have ⟨idx,below,cut,_⟩ := mem_filter.mp hi
  apply mem_tests.mpr
  refine ⟨I 0,idx,below,cut,z 0,?_⟩
  dsimp only
  rw [own]
  exact ⟨row.2.2.2.2,⟨row.1,row.2.1⟩,pos,canonical_pair cls,rfl⟩

private theorem witness_density {p q b : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (odd : Odd (p*q)) (blo : 20≤b) (bhi : b≤327) (T : Finset ℤ)
    (choose : ∀ d∈directions (2^b), ∃ z : ℤ, 0<z ∧ z<(p*q:ℕ) ∧ z^2-4*(weight d:ℤ)*(p*q:ℕ)∈T) :
    2^(2*b)<500000*T.card := by
  classical
  let good (d : Pair) (z : ℤ) := 0<z ∧ z<(p*q:ℕ) ∧ z^2-4*(weight d:ℤ)*(p*q:ℕ)∈T
  let label d := Classical.epsilon (good d)
  have picked (d : Pair) (hd : d∈directions (2^b)) : good d (label d) :=
    Classical.epsilon_spec (p:=good d) (choose d hd)
  have sub : (directions (2^b)).image (discriminant (p*q) label) ⊆ T := by
    intro D hD
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hD
    exact (picked d hd).2.2
  exact (distinct_density hp hq hne odd blo bhi label (fun d hd => ⟨(picked d hd).1,(picked d hd).2.1⟩)).trans_le
    (Nat.mul_le_mul_left _ (card_le_card sub))

/-- The general count also applies to larger moduli satisfying the grid budget. -/
theorem distinct_tests {p q origin cutoff M b : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (odd : Odd (p*q)) (W : Window (p*q) origin cutoff) (blo : 20≤b) (bhi : b≤327)
    (width : 2≤M) (wheel : 24∣M) (fit : 7*2^b*max (2^11) (32*(1+M))≤2^341) :
    2^(2*b-19)<(tests (p*q) origin cutoff M).card := by
  have mass := witness_density hp hq hne odd blo bhi (tests (p*q) origin cutoff M) (by
    intro d hd
    obtain ⟨z,pos,hi,mem,_⟩ := selected_label W bhi width wheel fit hd
    exact ⟨z,pos,hi,mem⟩)
  have decomp : (2:ℕ)^(2*b)=2^19*2^(2*b-19) := by rw [←pow_add]; congr 1; omega
  rw [decomp] at mass
  omega

/-- A short representation of a positive test input by its weighted label.
These bounds also control multiplicities when the discriminant is a square. -/
def CloseRow (n : ℕ) (D : ℤ) : Prop :=
  0<D ∧ D<2^1374 ∧ ∃ (u v : ℕ) (z : ℤ),
    0<u*v ∧ 0<z ∧ z<2^1356 ∧ D=z^2-4*((u*v:ℕ):ℤ)*(n:ℤ)

/-- Actual window tests that admit a short representation. -/
noncomputable def closeTests (n origin cutoff M : ℕ) : Finset ℤ := by
  classical
  exact (tests n origin cutoff M).filter (CloseRow n)

theorem closeTests_subset (n origin cutoff M : ℕ) : closeTests n origin cutoff M ⊆ tests n origin cutoff M := by
  classical
  exact filter_subset _ _

theorem closeTests_rows {n origin cutoff M : ℕ} : ∀ D∈closeTests n origin cutoff M, CloseRow n D := by
  classical
  exact fun _ h => (mem_filter.mp h).2

private theorem small_representation {n b M : ℕ} {d : Pair} {z : ℤ}
    (nhi : n<2^2048) (bhi : b≤327) (small : M+1≤2^17) (hd : d∈directions (2^b)) (pos : 0<z)
    (above : 2*Real.sqrt ((d.1:ℝ)*d.2*n)<z) (close : (z:ℝ)≤2*Real.sqrt ((d.1:ℝ)*d.2*n)+1+M) :
    CloseRow n (z^2-4*(weight d:ℤ)*n) := by
  obtain ⟨up,vmin,uc,vc,_⟩ := properties hd
  let c := 2*Real.sqrt ((d.1:ℝ)*d.2*n)
  have c0 : 0≤c := by dsimp [c]; positivity
  have cSq : c^2=4*((d.1:ℝ)*d.2*n) := by dsimp [c]; rw [mul_pow,Real.sq_sqrt (by positivity)]; ring
  have scale : (2:ℕ)^b≤2^327 := Nat.pow_le_pow_right (by decide) bhi
  have prod : d.1*d.2*n ≤ (9*2^327)*(7*2^327)*(2^2048) :=
    Nat.mul_le_mul (Nat.mul_le_mul (uc.trans (Nat.mul_le_mul_left 9 scale))
      (vc.trans (Nat.mul_le_mul_left 7 scale))) nhi.le
  have prodR : (d.1:ℝ)*d.2*n ≤ (9*2^327)*(7*2^327)*(2^2048) := by exact_mod_cast prod
  have cBound : c≤18*2^327*2^1024 := by
    by_contra! bad
    have sq := mul_self_lt_mul_self (by positivity : (0:ℝ)≤18*2^327*2^1024) bad
    nlinarith only [sq,cSq,prodR]
  have rise : 1+(M:ℝ)≤2^17 := by exact_mod_cast (show 1+M≤2^17 by omega)
  change c<(z:ℝ) at above
  change (z:ℝ)≤c+1+M at close
  have zCap : (z:ℝ)<2^1356 := by linarith only [cBound,close,rise]
  have sumCap : (z:ℝ)+c < 2^1357 := by linarith only [cBound,zCap]
  have zR : (0:ℝ)<z := by exact_mod_cast pos
  have delta := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (by linarith only [close,rise] : (z:ℝ)-c≤2^17)
    sumCap (by linarith only [zR,c0]) (by norm_num : (0:ℝ)<2^17)
  have positive := mul_pos (by linarith only [above] : 0<(z:ℝ)-c) (by linarith only [zR,c0] : 0<(z:ℝ)+c)
  have Dpos : (0:ℝ)<(z:ℝ)^2-4*((d.1:ℝ)*d.2)*n := by nlinarith only [positive,cSq]
  have Dcap : (z:ℝ)^2-4*((d.1:ℝ)*d.2)*n<2^1374 := by nlinarith only [delta,cSq]
  change CloseRow n (z^2-4*((d.1*d.2:ℕ):ℤ)*n)
  refine ⟨by exact_mod_cast Dpos,by exact_mod_cast Dcap,d.1,d.2,z,Nat.mul_pos up (by omega),pos,by exact_mod_cast zCap,rfl⟩

theorem close_density {p q origin cutoff M b : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (odd : Odd (p*q)) (W : Window (p*q) origin cutoff) (blo : 20≤b) (bhi : b≤327)
    (width : 2≤M) (wheel : 24∣M) (fit : 7*2^b*max (2^11) (32*(1+M))≤2^341)
    (small : M+1≤2^17) : 2^(2*b)<500000*(closeTests (p*q) origin cutoff M).card := by
  classical
  apply witness_density hp hq hne odd blo bhi
  intro d hd
  obtain ⟨z,pos,hi,mem,above,close⟩ := selected_label W bhi width wheel fit hd
  exact ⟨z,pos,hi,mem_filter.mpr ⟨mem,small_representation W.high bhi small hd pos above close⟩⟩

/-- Joint local gates at moduli 8·3·5, then successively adding primes 7, 11
and 13. Larger wheels reduce the certified lower bound on surviving tests. -/
structure Bounds (count : ℕ → ℕ) (slack : ℕ) : Prop where
  through_five : 2^633+slack < count 120
  through_seven : 2^627+slack < count 840
  through_eleven : 2^621+slack < count 9240
  through_thirteen : 2^613+slack < count 120120

abbrev Milestones (n origin cutoff : ℕ) := Bounds (fun M => (tests n origin cutoff M).card) 0

/-- These near-minimum witnesses leave room for removing 2^333 square values
without lowering any of the four exponents. -/
theorem close_milestones {p q origin cutoff : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (odd : Odd (p*q)) (W : Window (p*q) origin cutoff) :
    Bounds (fun M => (closeTests (p*q) origin cutoff M).card) (2^333) := by
  constructor
  · have mass := close_density (b:=326) (M:=120) hp hq hne odd W (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    omega
  · have mass := close_density (b:=323) (M:=840) hp hq hne odd W (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    omega
  · have mass := close_density (b:=320) (M:=9240) hp hq hne odd W (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    omega
  · have mass := close_density (b:=316) (M:=120120) hp hq hne odd W (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    omega

theorem milestones {p q origin cutoff : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (odd : Odd (p*q)) (W : Window (p*q) origin cutoff) : Milestones (p*q) origin cutoff := by
  constructor
  · apply distinct_tests (b:=326) hp hq hne odd W <;> decide +kernel
  · apply distinct_tests (b:=323) hp hq hne odd W <;> decide +kernel
  · apply distinct_tests (b:=320) hp hq hne odd W <;> decide +kernel
  · apply distinct_tests (b:=316) hp hq hne odd W <;> decide +kernel

theorem full_sweep {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (odd : Odd (p*q)) (lo : 2^2047≤p*q) (hi : p*q<2^2048) :
    Milestones (p*q) (first (p*q)) (p*q).sqrt :=
  milestones hp hq hne odd (full_window lo hi)

theorem before_factor {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (odd : Odd (p*q)) (lo : 2^2047≤p*q) (hi : p*q<2^2048) (ratio : 4*q≤5*p) :
    Milestones (p*q) (first (p*q)) p :=
  milestones hp hq hne odd (first_window lo hi ratio)

theorem clipped_before_factor {p q D : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (odd : Odd (p*q)) (lo : 2^2047≤p*q) (hi : p*q<2^2048) (ratio : 4*q≤5*p)
    (threshold : 400*(p*q)≤289*(2^1024-4)^2) (partner : 2^1024-1≤D) :
    Milestones (p*q) (clippedStart (p*q) D) p :=
  milestones hp hq hne odd (clipped_window lo hi ratio threshold partner)

open FullWidthQuarticLaterMidpoint in
/-- The strongest 1,024-bit-partner restart on the certified constructed
quartic example satisfies all four numerical bounds strictly before p. -/
theorem quartic_before_factor : Milestones N (clippedStart N (2^1024-1)) p := by
  obtain ⟨certificate,_,ordered,_,lo,hi⟩ := FullWidthQuarticLaterMidpoint.data
  have prod : p*q=N := by simpa only [List.prod_cons,List.prod_nil,mul_one] using certificate.1
  have odd := (p_prime.odd_of_ne_two (by decide +kernel)).mul (q_prime.odd_of_ne_two (by decide +kernel))
  exact prod ▸ clipped_before_factor p_prime q_prime ordered.ne odd (prod ▸ lo) (prod ▸ hi)
    (by decide +kernel) (by decide +kernel) le_rfl

end PrimeFactors.QuotientStripWheelWindow
