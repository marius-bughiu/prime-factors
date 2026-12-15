import PrimeFactors.TiltedNested

/-! A tilted trace envelope when the chosen residue may represent either
factor. Use the same input-only slope 39/40 on the entire product hyperbola. -/
namespace PrimeFactors.TiltedUnordered
open TiltedTraceBand

/-- Multiply by q and use 2pq ≥ P² before completing the square. -/
private theorem right_curve {p q P : ℤ} (qp : 0 < q) (qc : q ≤ P)
    (wide : P^2 ≤ 2*p*q) :
    200*(P-q)*(6*P-5*p) ≤ 151*P^2 := by
  have poly : 0 ≤ 1200*q^2-1549*P*q+500*P^2 := by
    nlinarith only [sq_nonneg (2400*q-1549*P),sq_nonneg P]
  apply le_of_mul_le_mul_left _ qp
  have w := mul_le_mul_of_nonneg_right wide (sub_nonneg.mpr qc)
  have h := mul_nonneg (qp.le.trans qc) poly
  linear_combination 500*w + h

private theorem left_curve {p q P : ℤ} (pp : 0 < p) (pc : p ≤ P)
    (wide : P^2 ≤ 2*p*q) :
    250*(P-p)*(4*P-3*q) ≤ 151*P^2 := by
  have poly : 0 ≤ 1000*p^2-1224*P*p+375*P^2 := by
    nlinarith only [sq_nonneg (2000*p-1224*P),sq_nonneg P]
  apply le_of_mul_le_mul_left _ pp
  have w := mul_le_mul_of_nonneg_right wide (sub_nonneg.mpr pc)
  have h := mul_nonneg (pp.le.trans pc) poly
  linear_combination 375*w + h

private theorem right_bound {p q P a t K : ℤ} (pp : 0 < p) (qp : 0 < q)
    (pc : p ≤ P) (qc : q ≤ P) (wide : P^2 ≤ 2*p*q)
    (ap : 0 < a) (ac : a ≤ K) (err : 40*t-39*a ≤ 9*K) :
    1000*((P-q)*(P*t-a*p)) ≤ 151*K*P^2 := by
  have pos := pp.trans_le pc
  have kp := ap.trans_le ac
  have direction : 40*(P*t-a*p) ≤ 9*K*P+a*(39*P-40*p) := by
    linear_combination P*err
  have slack := sub_nonneg.mpr qc
  rcases le_total 0 (39*P-40*p) with hp|hp
  · have cmp := mul_le_mul_of_nonneg_right
      (direction.trans (add_le_add_left (mul_le_mul_of_nonneg_right ac hp) _)) slack
    have curve := mul_le_mul_of_nonneg_left (right_curve qp qc wide) kp.le
    linear_combination 25*cmp + curve
  · have half : P ≤ 2*q := by
      apply le_of_mul_le_mul_left _ pos
      have up := mul_le_mul_of_nonneg_right pc qp.le
      linear_combination wide + 2*up
    have cmp := mul_le_mul_of_nonneg_right
      (direction.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ap.le hp))) slack
    have side := mul_le_mul_of_nonneg_left half (mul_nonneg kp.le pos.le)
    have spare := mul_nonneg kp.le (sq_nonneg P)
    apply le_of_mul_le_mul_left _ (by decide : (0:ℤ) < 2)
    linear_combination 50*cmp + 225*side + 77*spare

private theorem left_bound {p q P a t K : ℤ} (pp : 0 < p) (qp : 0 < q)
    (pc : p ≤ P) (qc : q ≤ P) (wide : P^2 ≤ 2*p*q)
    (ap : 0 < a) (ac : a ≤ K) (err : -(9*K) ≤ 40*t-39*a) :
    1000*((P-p)*(P*a-t*q)) ≤ 151*K*P^2 := by
  have aux := mul_le_mul_of_nonneg_right ac (show 0 ≤ 40*P-39*q by omega)
  have dir : 40*(P*a-t*q) ≤ 10*K*(4*P-3*q) := by
    linear_combination q*err + aux
  have cmp := mul_le_mul_of_nonneg_right dir (sub_nonneg.mpr pc)
  have curve := mul_le_mul_of_nonneg_left (left_curve pp pc wide) (ap.le.trans ac)
  linear_combination 25*cmp + curve

/-- The two public endpoint values are scaled by P. -/
def top (P N a t : ℤ) := max (a*N+t*P^2) (a*P^2+t*N)

/-- Either factor may occur in the designated residue class. -/
theorem envelope {p q P a t K : ℤ} (pp : 0 < p) (qp : 0 < q)
    (pc : p ≤ P) (qc : q ≤ P) (wide : P^2 ≤ 2*p*q)
    (ap : 0 < a) (ac : a ≤ K) (err : |40*t-39*a| ≤ 9*K) :
    0 ≤ top P (p*q) a t - P*(a*p+t*q) ∧
    1000*(top P (p*q) a t - P*(a*p+t*q)) ≤ 151*K*P^2 := by
  have right : a*(p*q)+t*P^2-P*(a*p+t*q)=(P-q)*(P*t-a*p) := by ring
  have left : a*P^2+t*(p*q)-P*(a*p+t*q)=(P-p)*(P*a-t*q) := by ring
  rw [top, ← max_sub_sub_right, right, left]
  constructor
  · rcases le_total a t with h|h
    · apply le_max_of_le_left
      apply mul_nonneg (sub_nonneg.mpr qc)
      nlinarith only [mul_le_mul_of_nonneg_left h (pp.le.trans pc),
        mul_le_mul_of_nonneg_left pc ap.le]
    · apply le_max_of_le_right
      apply mul_nonneg (sub_nonneg.mpr pc)
      nlinarith only [mul_le_mul_of_nonneg_right h qp.le, mul_le_mul_of_nonneg_left qc ap.le]
  · rcases abs_le.mp err with ⟨le,hi⟩
    rw [mul_max_of_nonneg _ _ (by decide : (0:ℤ) ≤ 1000)]
    exact max_le (right_bound pp qp pc qc wide ap ac hi) (left_bound pp qp pc qc wide ap ac le)

/-- The ceiling of √(160m/3) for m positive. -/
def cutoffFor (m : ℕ) := Nat.sqrt ((160*m-1)/3)+1

theorem cutoff_spec {m : ℕ} (mp : 0 < m) :
    0 < cutoffFor m ∧ 480*(m:ℤ) < ((cutoffFor m:ℤ)+1)*(9*(cutoffFor m:ℤ)+1) := by
  have sq : (160*m-1)/3 < (cutoffFor m)^2 := Nat.lt_succ_sqrt' _
  have bound : 160*m ≤ 3*(cutoffFor m)^2 := by omega
  have cast : 160*(m:ℤ) ≤ 3*(cutoffFor m:ℤ)^2 := by exact_mod_cast bound
  exact ⟨Nat.succ_pos _, by nlinarith only [cast,Int.natCast_nonneg (cutoffFor m)]⟩

/-- Only one endpoint is used to set the centre, even when the designated
factor could be the larger one. All data precede the factor quantifier. -/
theorem row {P m N H : ℤ} (j : ℤ) {K : ℕ} (pp : 0 < P) (mp : 0 < m)
    (kp : 0 < K) (cop : IsCoprime m 24) (unit : IsCoprime N (12*m))
    (uj : IsCoprime m j) (budget : 480*m < ((K:ℤ)+1)*(9*(K:ℤ)+1))
    (price : 151*(K:ℤ)*P < 1000*(24*m^2)*(2*H-1)) :
    ∃ a t C : ℤ, 0 < a ∧ a ≤ K ∧ m ∣ t*N-a*j^2 ∧ 12 ∣ a+t*N ∧
      ((K:ℤ)+1)*|40*t-39*a| ≤ 480*m ∧
      ∀ p q x : ℤ, N=p*q → 0 < p → 0 < q → IsCoprime p m → p=j+m*x →
        2 ∣ p-1 → 24 ∣ p^2-1 → p ≤ P → q ≤ P → P^2 ≤ 2*N →
        ∃ i : ℤ, |i| < H ∧ a*p+t*q = C+24*m^2*i := by
  obtain ⟨a,t,ap,ac,h₁,h₂,he⟩ := weights 39 j (by decide : (0:ℤ) < 40) mp kp cop unit
  rw [show 40*(12*m)=480*m by ring] at he
  have err : |40*t-39*a| ≤ 9*(K:ℤ) := by
    have := lt_of_mul_lt_mul_left (he.trans_lt budget) (by positivity)
    omega
  obtain ⟨r,hr⟩ := residue mp cop uj h₁ h₂
  refine ⟨a,t,center P (top P N a t) r (24*m^2) H,ap,ac,h₁,h₂,he,?_⟩
  intro p q x prod pos qo pm lane odd sq pc qc wide
  have res := hr p q x prod pos pm lane odd sq
  have big : P^2 ≤ 2*p*q := by rw [mul_assoc, ←prod]; exact wide
  obtain ⟨lo,hi⟩ := envelope pos qo pc qc big ap ac err
  rw [←prod] at lo hi
  refine index (K:=250) pp (by positivity) (by decide) res lo ?_
  have h : 151*(K:ℤ)*P^2 < 1000*P*(24*m^2)*(2*H-1) := by
    linear_combination P*price
  exact hi.trans_lt h

open TiltedPrimes TiltedStripping TiltedBSGS
open TiltedNested (factors)
open private PrimeFactors.TiltedDeterministic.list_length from PrimeFactors.TiltedDeterministic
open private PrimeFactors.TiltedNested.stride_spec from PrimeFactors.TiltedNested

set_option exponentiation.threshold 4096
set_option maxRecDepth 10000

abbrev modulus := TiltedNested.modulus
abbrev cutoff : ℕ := 74680973968985489065933201735940228134002515812505585420794118
abbrev height : ℕ :=
  3862058126538237282013041220716072558679124688685839039432563484723316276071602255101410354830785858199948348485448471892791
abbrev limit : ℕ := 7*2^409

private theorem identify {m K : ℕ} (kp : 0 < K)
    (test : (K-1)^2 ≤ (160*m-1)/3 ∧ (160*m-1)/3 < (K-1+1)^2) :
    K = cutoffFor m := by
  unfold cutoffFor
  rw [← Nat.eq_sqrt'.mpr test]
  omega

/-- The integer cap and folded height at 307#/6, with the exact two
strict inequalities used by the row theorem. -/
theorem price :
    cutoff = cutoffFor modulus ∧
    height = (151*cutoff*2^1024/(1000*(24*modulus^2))+1)/2+1 ∧
    480*modulus < (cutoff+1)*(9*cutoff+1) ∧
    151*cutoff*2^1024 < 1000*(24*modulus^2)*(2*height-1) := by
  refine ⟨?_,by decide +kernel⟩
  exact identify (by decide +kernel) (by decide +kernel)

/-- W=2H-1 signed positions and shifts below M fit after rounding up to
complete periods. This holds for every selected period at most m. -/
theorem padded {M T : ℕ} (mp : 0 < M) (small : M ≤ modulus)
    (ceil : T = (2*height+2*M-3)/M) :
    2*height+M-2 ≤ T*M ∧ T*M < limit := by
  have hi : 2*height+2*modulus-3 < limit := by decide +kernel
  have div := Nat.div_add_mod (2*height+2*M-3) M
  have rem := Nat.mod_lt (2*height+2*M-3) mp
  rw [← ceil,Nat.mul_comm M] at div
  omega

theorem factors_spec {h : ℕ} (pos : 0 < h) (small : h ≤ limit) :
    (factors h).prod = 24*modulus^2*h ∧ (∀ r ∈ factors h, Nat.Prime r) ∧
    (factors h).length ≤ 537 ∧ h.sqrt < 2^206 := by
  have pm : ∀ r ∈ h.primeFactorsList, Nat.Prime r :=
    fun _ hr => Nat.prime_of_mem_primeFactorsList hr
  have sz := PrimeFactors.TiltedDeterministic.list_length _ pm
  rw [Nat.prod_primeFactorsList pos.ne'] at sz
  have lt : h < 2^412 := lt_of_le_of_lt small (by decide +kernel)
  have short : h.primeFactorsList.length < 412 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (sz.trans_lt lt)
  unfold TiltedNested.factors
  refine ⟨?_,?_,?_,Nat.sqrt_lt.mpr (lt.trans_le (by decide +kernel))⟩
  · rw [List.prod_append,PrimeFactors.TiltedNested.stride_spec.1,Nat.prod_primeFactorsList pos.ne']
  · intro r hr
    exact (List.mem_append.mp hr).elim (PrimeFactors.TiltedNested.stride_spec.2.1 r) (pm r)
  · rw [List.length_append,PrimeFactors.TiltedNested.stride_spec.2.2]
    omega

/-- Exact rectangle for both whole-product returns and local certification.
After the first whole-product miss the same powers can be reused. -/
theorem selection :
    limit = (2^206)*(7*2^203) ∧ limit = 2*(7*2^408) ∧
    bases.card*(2^206+7*2^203) < 2^216 ∧ bases.card*537 = 241650 ∧
    bases.card*2^206 < 2^215 := by
  rw [bases_card]
  decide +kernel

theorem returns {G : Type*} [Group G] (v : G) :
    (∃ j k, Hit v (2^206) (7*2^203) (7*2^408) j k) ↔
      ∃ h : ℕ, 0 < h ∧ h ≤ limit ∧ v^h = 1 := by
  rw [hit_iff (by decide +kernel) (selection.2.1.symm.trans selection.1).le,← selection.2.1]

/-- If every base gives a return and all scans finish without a split,
the combined order gives at most 2^397 possible sums. -/
theorem jointAt {p q L lim : ℕ} (fac : ℕ → List ℕ)
    (correct : ∀ h : ℕ, 0 < h → h ≤ lim →
      (fac h).prod = L*h ∧ ∀ r ∈ fac h, Nat.Prime r)
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (width : 2^1023 ≤ p) (bp : p ≤ 2^1024) (bq : q ≤ 2^1024)
    (u : ℕ → (ZMod (p*q))ˣ) (lift : ∀ a ∈ bases, (u a : ZMod (p*q)) = (a : ZMod (p*q)))
    (h d : ℕ → ℕ) (kept : ∀ a ∈ bases, 0 < h a ∧ h a ≤ lim ∧
      (u a ^ (L : ℕ))^(h a) = 1 ∧
      scan (u a) (L*h a) (fac (h a)) = .inr (d a)) :
    let D := bases.lcm d
    2^314 < D ∧ p+q ∈ sums (p*q) D (2^1025) ∧ (sums (p*q) D (2^1025)).card ≤ 2^397 := by
  intro D
  have cert (a : ℕ) (ha : a ∈ bases) :
      d a ∣ p-1 ∧ d a ∣ q-1 ∧ orderOf (localUnit (u a) (dvd_mul_right p q)) = d a := by
    obtain ⟨pos,small,kill,scanEq⟩ := kept a ha
    rw [←pow_mul] at kill
    have facts := correct _ pos small
    have spec := strip_or_split (h:=1) (L:=L*h a) hp hq (u a)
      (by rw [mul_one]; exact kill) (fac (h a)) facts.1 facts.2
    rw [pow_one,scanEq] at spec
    exact ⟨spec.2.2.2.2.1,spec.2.2.2.2.2.1,spec.2.2.1⟩
  have dp : D ∣ p-1 := Finset.lcm_dvd fun a ha => (cert a ha).1
  have dq : D ∣ q-1 := Finset.lcm_dvd fun a ha => (cert a ha).2.1
  have pos := Nat.pos_of_dvd_of_pos dp (Nat.sub_pos_of_lt hp.one_lt)
  have large : 2^314 < D := by
    apply TiltedNested.stronger_bound hp width pos (fun a => localUnit (u a) (dvd_mul_right p q))
    · intro a ha
      change ZMod.castHom (dvd_mul_right p q) (ZMod p) (u a : ZMod (p*q)) = _
      rw [lift a ha,map_natCast]
    · intro a ha
      apply orderOf_dvd_iff_pow_eq_one.mp
      rw [(cert a ha).2.2]
      exact Finset.dvd_lcm ha
  have mem := (bounded_sums ne bp bq ((by decide +kernel : 2^310 ≤ 2^314).trans large.le)
    (square_modulus hp hq dp dq).2).1
  have cap : (2^1025-1)/D^2 ≤ (2^1025-1)/(2^314)^2 :=
    Nat.div_le_div_left (Nat.pow_le_pow_left large.le 2) (by decide +kernel)
  exact ⟨large,mem,(card_sums _ _ _).trans ((Nat.succ_le_succ cap).trans (by decide +kernel))⟩

/-- Exhausting the fixed list with an insufficient combined order is
impossible. The three outcomes are a base suitable for miss_preflight,
a proper gcd from the order scan, or a bounded list of ordinary sums. -/
theorem alternativesAt {p q L lim X Y W : ℕ} (fac : ℕ → List ℕ)
    (correct : ∀ h : ℕ, 0 < h → h ≤ lim →
      (fac h).prod = L*h ∧ ∀ r ∈ fac h, Nat.Prime r)
    (retSpec : ∀ v : (ZMod (p*q))ˣ, (∃ j k, Hit v X Y W j k) ↔
      ∃ h : ℕ, 0 < h ∧ h ≤ lim ∧ v^h = 1)
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (width : 2^1023 ≤ p) (bp : p ≤ 2^1024) (bq : q ≤ 2^1024)
    (u : ℕ → (ZMod (p*q))ˣ) (lift : ∀ a ∈ bases, (u a : ZMod (p*q)) = (a : ZMod (p*q))) :
    (∃ a ∈ bases, ¬∃ j k, Hit (u a ^ L) X Y W j k) ∨
    (∃ a ∈ bases, ∃ h g : ℕ, 0 < h ∧ h ≤ lim ∧ (u a ^ L)^h = 1 ∧
      scan (u a) (L*h) (fac h) = .inl g ∧ 1 < g ∧ g < p*q ∧ g ∣ p*q) ∨
    ∃ h d : ℕ → ℕ, (∀ a ∈ bases, 0 < h a ∧ h a ≤ lim ∧ (u a ^ L)^(h a) = 1 ∧
      scan (u a) (L*h a) (fac (h a)) = .inr (d a)) ∧
      p+q ∈ sums (p*q) (bases.lcm d) (2^1025) ∧
      (sums (p*q) (bases.lcm d) (2^1025)).card ≤ 2^397 := by
  classical
  by_cases miss : ∃ a ∈ bases, ¬∃ j k, Hit (u a ^ L) X Y W j k
  · exact Or.inl miss
  right
  push_neg at miss
  have ret (a : ℕ) (ha : a ∈ bases) : ∃ h : ℕ, 0 < h ∧ h ≤ lim ∧ (u a ^ L)^h = 1 :=
    (retSpec _).mp (miss a ha)
  choose! h hh using ret
  by_cases split : ∃ a ∈ bases, ∃ g, scan (u a) (L*h a) (fac (h a)) = .inl g
  · obtain ⟨a,ha,g,run⟩ := split
    obtain ⟨pos,small,kill⟩ := hh a ha
    have facts := correct _ pos small
    rw [←pow_mul] at kill
    have result := strip_or_split (h:=1) (L:=L*h a) hp hq (u a)
      (by rw [mul_one]; exact kill) (fac (h a)) facts.1 facts.2
    rw [pow_one] at result
    rw [pow_mul] at kill
    rw [run] at result
    exact Or.inl ⟨a,ha,h a,g,pos,small,kill,run,result⟩
  right
  have kept (a : ℕ) (ha : a ∈ bases) : ∃ d : ℕ, 0 < h a ∧ h a ≤ lim ∧
      (u a ^ L)^(h a) = 1 ∧ scan (u a) (L*h a) (fac (h a)) = .inr d := by
    obtain ⟨pos,small,kill⟩ := hh a ha
    cases run : scan (u a) (L*h a) (fac (h a)) with
    | inl g => exact (split ⟨a,ha,g,run⟩).elim
    | inr d => exact ⟨d,pos,small,kill,rfl⟩
  choose! d hd using kept
  exact ⟨h,d,hd,(jointAt fac correct hp hq ne width bp bq u lift h d hd).2⟩

/-- Specialize to the original 61-prime modulus. -/
theorem joint {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (width : 2^1023 ≤ p) (bp : p ≤ 2^1024) (bq : q ≤ 2^1024)
    (u : ℕ → (ZMod (p*q))ˣ) (lift : ∀ a ∈ bases, (u a : ZMod (p*q)) = (a : ZMod (p*q)))
    (h d : ℕ → ℕ) (kept : ∀ a ∈ bases, 0 < h a ∧ h a ≤ limit ∧
      (u a ^ (24*modulus^2 : ℕ))^(h a) = 1 ∧
      scan (u a) (24*modulus^2*h a) (factors (h a)) = .inr (d a)) :
    let D := bases.lcm d
    2^314 < D ∧ p+q ∈ sums (p*q) D (2^1025) ∧ (sums (p*q) D (2^1025)).card ≤ 2^397 := by
  exact jointAt (L := 24*modulus^2) (lim := limit) factors
    (fun _ pos small => ⟨(factors_spec pos small).1, (factors_spec pos small).2.1⟩)
    hp hq ne width bp bq u lift h d kept

theorem alternatives {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (width : 2^1023 ≤ p) (bp : p ≤ 2^1024) (bq : q ≤ 2^1024)
    (u : ℕ → (ZMod (p*q))ˣ) (lift : ∀ a ∈ bases, (u a : ZMod (p*q)) = (a : ZMod (p*q))) :
    let L := 24*modulus^2
    (∃ a ∈ bases, ¬∃ j k, Hit (u a ^ L) (2^206) (7*2^203) (7*2^408) j k) ∨
    (∃ a ∈ bases, ∃ h g : ℕ, 0 < h ∧ h ≤ limit ∧ (u a ^ L)^h = 1 ∧
      scan (u a) (L*h) (factors h) = .inl g ∧ 1 < g ∧ g < p*q ∧ g ∣ p*q) ∨
    ∃ h d : ℕ → ℕ, (∀ a ∈ bases, 0 < h a ∧ h a ≤ limit ∧ (u a ^ L)^(h a) = 1 ∧
      scan (u a) (L*h a) (factors (h a)) = .inr (d a)) ∧
      p+q ∈ sums (p*q) (bases.lcm d) (2^1025) ∧
      (sums (p*q) (bases.lcm d) (2^1025)).card ≤ 2^397 := by
  exact alternativesAt (L := 24*modulus^2) (lim := limit) factors
    (fun _ pos small => ⟨(factors_spec pos small).1, (factors_spec pos small).2.1⟩)
    returns hp hq ne width bp bq u lift

/-- The selected residue 27 represents the larger prime, and the true
label uses the last of the three folded positions. -/
theorem example_row :
    Nat.Prime 16127 ∧ Nat.Prime 8363 ∧ 16127*8363 = (134870101:ℕ) ∧
    16384^2 ≤ 2*(134870101:ℕ) ∧ 16127%35 = (27:ℕ) ∧ 8363%35 = (33:ℕ) ∧
    cutoffFor 35 = 44 ∧ (151*44*16384/(1000*29400)+1)/2+1 = (3:ℕ) ∧
    (35:ℤ) ∣ 27*134870101-33*27^2 ∧ (12:ℤ) ∣ 33+27*134870101 ∧
    (45:ℤ)*|40*27-39*33| ≤ 480*35 ∧
    center 16384 (top 16384 134870101 33 27) 22992 29400 3 = 699192 ∧
    33*16127+27*8363 = (699192+29400*2:ℕ) ∧
    33+27*134870101-699192 = (3640793568:ℕ) := by
  refine ⟨by norm_num,by norm_num,by decide +kernel⟩

/-- The two trace values differ over the product. Their gcd test recovers
the larger factor without solving any quadratic. -/
theorem example_split :
    (2:ZMod 134870101)^(3640793568:ℕ) = 24081768 ∧
    (2:ZMod 134870101)^(58800:ℕ) = 93363360 ∧
    (24081768*123508034:ℕ)%134870101 = 1 ∧ (24081768+123508034:ℕ)%134870101 = 12719701 ∧
    (93363360*40824905:ℕ)%134870101 = 1 ∧ (93363360+40824905:ℕ)%134870101 = 134188265 ∧
    Nat.gcd (134188265-12719701) 134870101 = 16127 := by
  refine ⟨by reduce_mod_char, by reduce_mod_char, by decide +kernel⟩

end PrimeFactors.TiltedUnordered
