import PrimeFactors.PascalTruncatedDigits
import Mathlib.NumberTheory.Harmonic.Int

/-! The exact reduced common denominator for the first two reciprocal
coefficients of every prefix. Canonical digits use these coefficients
after the cancellations inside the sums have already taken place. -/
namespace PrimeFactors.PascalReducedDenominator

open Finset Polynomial PascalHarmonicLifts PascalHigherDigits
open private next_window prefix_zero from PrimeFactors.PascalHigherDigits
open private prefix_dvd from PrimeFactors.PascalTruncatedDigits
open private digit_zero ordinary_lcm from PrimeFactors.PascalTruncatedDigits

structure Moments where
  first : ℚ
  second : ℚ
  denominator : ℕ

/-- Adjoining j adds 1/j to the first sum and H_(j−1)/j to the second. -/
noncomputable def moments : ℕ → Moments
  | 0 => ⟨0,0,1⟩
  | k+1 =>
    let s:=moments k
    let j:ℚ:=k+1
    let a:=s.first+1/j
    let b:=s.second+s.first/j
    ⟨a,b,s.denominator.lcm (a.den.lcm b.den)⟩

private theorem next_first (k : ℕ) :
    (moments (k+1)).first=(moments k).first+1/((k:ℚ)+1) := rfl
private theorem next_second (k : ℕ) :
    (moments (k+1)).second=(moments k).second+(moments k).first/((k:ℚ)+1) := rfl
private theorem next_den (k : ℕ) :
    (moments (k+1)).denominator=(moments k).denominator.lcm
      ((moments (k+1)).first.den.lcm (moments (k+1)).second.den) := rfl

theorem least {K M : ℕ} : (moments K).denominator∣M ↔
    ∀ k≤K, (moments k).first.den∣M ∧ (moments k).second.den∣M := by
  induction K with
  | zero => simp [moments]
  | succ K ih =>
    rw [next_den,Nat.lcm_dvd_iff,Nat.lcm_dvd_iff,ih]
    constructor
    · rintro ⟨old,last⟩ k hk
      rcases hk.eq_or_lt with rfl|prior
      · exact last
      · exact old k (by omega)
    · intro all
      exact ⟨fun k hk=>all k (by omega),all _ (le_refl _)⟩

private theorem den_pos (K : ℕ) : 0<(moments K).denominator := by
  induction K with
  | zero => decide
  | succ k ih => exact Nat.lcm_pos ih (Nat.lcm_pos (Rat.den_pos _) (Rat.den_pos _))

private theorem first_pos (k : ℕ) : 0≤(moments k).first := by
  induction k with
  | zero => rfl
  | succ k ih => rw [next_first];exact add_nonneg ih (by positivity)

private theorem second_pos (k : ℕ) : 0≤(moments k).second := by
  induction k with
  | zero => rfl
  | succ k ih => rw [next_second];exact add_nonneg ih (div_nonneg (first_pos k) (by positivity))

private theorem first_mono : Monotone (fun k=>(moments k).first) := by
  apply monotone_nat_of_le_succ
  intro k
  change (moments k).first≤(moments (k+1)).first
  rw [next_first]
  exact le_add_of_nonneg_right (by positivity)

private theorem second_mono : Monotone (fun k=>(moments k).second) := by
  apply monotone_nat_of_le_succ
  intro k
  change (moments k).second≤(moments (k+1)).second
  rw [next_second]
  exact le_add_of_nonneg_right (div_nonneg (first_pos k) (by positivity))

theorem first_harmonic (k : ℕ) : (moments k).first=_root_.harmonic k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [next_first,ih,harmonic_succ];simp [one_div]

/-- The order-two sum is the sum of its successive increments H_j/(j+1). -/
theorem second_sum (k : ℕ) : (moments k).second=∑ j∈range k,(_root_.harmonic j)/((j:ℚ)+1) := by
  induction k with
  | zero => simp [moments]
  | succ k ih => rw [next_second,ih,first_harmonic,sum_range_succ]

/-- The integer obtained by clearing a reduced denominator. -/
noncomputable def scaled (D : ℕ) (x : ℚ) : ℤ := x.num*(D/x.den : ℕ)

private theorem cast_scaled {D : ℕ} {x : ℚ} (div : x.den∣D) :
    (scaled D x:ℚ)=(D:ℚ)*x := by
  obtain ⟨k,eq⟩:=div
  rw [scaled,eq,Nat.mul_div_cancel_left _ x.den_pos]
  push_cast
  have rep := Rat.num_div_den x
  have nz : (x.den:ℚ)≠0:=by exact_mod_cast x.den_pos.ne'
  have clear := (div_eq_iff nz).mp rep
  linear_combination (k:ℚ)*clear

noncomputable def H (D k : ℕ) := scaled D (moments k).first
noncomputable def E (D k : ℕ) := scaled D (moments k).second

private theorem cleared {K D : ℕ} (common : (moments K).denominator∣D) {k : ℕ} (kK : k<K) :
    ((k+1:ℕ):ℤ)*(H D (k+1)-H D k)=D ∧
    ((k+1:ℕ):ℤ)*(E D (k+1)-E D k)=H D k := by
  have now := least.mp common k kK.le
  have next := least.mp common (k+1) kK
  have nz : (k:ℚ)+1≠0 := by positivity
  constructor
  · apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [H,H,cast_scaled next.1,cast_scaled now.1,next_first]
    field_simp
    ring
  · apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [E,E,H,cast_scaled next.2,cast_scaled now.2,cast_scaled now.1,next_second]
    field_simp
    ring

private theorem denominator_of_integer {x : ℚ} {D : ℕ} {a : ℤ} (eq : (a:ℚ)=D*x) : x.den∣D := by
  have rep := (div_eq_iff (by exact_mod_cast x.den_pos.ne' : (x.den:ℚ)≠0)).mp (Rat.num_div_den x)
  have scalar : (x.den:ℤ)*a=x.num*(D:ℤ) := by
    exact_mod_cast (show (x.den:ℚ)*(a:ℚ)=(x.num:ℚ)*(D:ℚ) by rw [eq,rep];ring)
  have co : IsCoprime (x.den:ℤ) x.num := Int.isCoprime_iff_gcd_eq_one.mpr x.reduced.symm.gcd_eq_one
  exact Int.natCast_dvd_natCast.mp (co.dvd_of_dvd_mul_left ⟨a,scalar.symm⟩)

private theorem prefix_coeffs (k : ℕ) :
    (((window 0 k).coeff 1:ℤ):ℚ)=k.factorial*(moments k).first ∧
    (((window 0 k).coeff 2:ℤ):ℚ)=k.factorial*(moments k).second := by
  induction k with
  | zero => simp [window,moments,coeff_one]
  | succ k ih =>
    rw [next_window (Nat.zero_le k),mul_add]
    simp only [coeff_add,coeff_mul_X,coeff_mul_C,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_succ]
    rw [((window 0 k).coeff_zero_eq_eval_zero),prefix_zero,Nat.factorial_succ]
    push_cast
    rw [ih.1,ih.2,next_first,next_second]
    constructor <;> field_simp <;> ring

/-- The reduced coefficient denominator divides every termwise denominator. -/
theorem divides_termwise (K : ℕ) : (moments K).denominator∣PascalSubsetDenominator.D K 2 := by
  let D:=PascalSubsetDenominator.D K 2
  have all : PascalTruncatedDigits.Clears K 2 D := fun _ sub sz=>PascalSubsetDenominator.product_dvd sub sz
  simpa only using ((least (M:=D)).mpr (fun k (hk : k≤K) => by
    have nonzero : (k.factorial:ℚ)≠0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    obtain ⟨a,eq⟩:=prefix_dvd (i:=1) all hk (by decide)
    obtain ⟨b,eb⟩:=prefix_dvd (i:=2) all hk (by decide)
    constructor
    · apply denominator_of_integer (a:=a)
      apply mul_left_cancel₀ nonzero
      have e := congrArg (Int.castRingHom ℚ) eq
      simp only [map_mul,Int.coe_castRingHom,Int.cast_natCast,prefix_coeffs] at e
      linear_combination -e
    · apply denominator_of_integer (a:=b)
      apply mul_left_cancel₀ nonzero
      have e := congrArg (Int.castRingHom ℚ) eb
      simp only [map_mul,Int.coe_castRingHom,Int.cast_natCast,prefix_coeffs] at e
      linear_combination -e))

/-- The largest available binary denominator exponents always survive together.
At column 2^(a+1) the new second-order increment includes H_(2^(a+1)-1). -/
theorem dyadic {K a : ℕ} (low : 2^(a+1)≤K) (high : K<2^(a+2)) :
    (moments K).denominator.factorization 2 = 2*a+1 := by
  let b:=2^a
  let k:=2^(a+1)-1
  let D:=(moments K).denominator
  have bp : 0<b := pow_pos (by decide) _
  have kp : k+1=2^(a+1) := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  have bounds : b≤k ∧ k<2^(a+1) := by dsimp [k,b] at *;rw [pow_succ];omega
  have logk : Nat.log 2 k=a := Nat.log_eq_of_pow_le_of_lt_pow bounds.1 bounds.2
  have small : k<K := by omega
  have logK : Nat.log 2 K=a+1 := Nat.log_eq_of_pow_le_of_lt_pow low high
  have up := (Nat.factorization_le_iff_dvd (den_pos K).ne' (PascalSubsetDenominator.positive K 2).ne').mpr (divides_termwise K) 2
  rw [PascalSubsetDenominator.valuation Nat.prime_two] at up
  simp only [sum_range_succ,sum_range_zero,Nat.zero_add,Nat.div_one] at up
  rw [Nat.log_div_base,logK] at up
  have dp : 0<D := den_pos K
  let w:=E D (k+1)-E D k
  have eq : (((k+1:ℕ):ℤ))*w=H D k := (cleared (K:=K) (D:=D) (dvd_refl _) small).2
  have rep : ((2:ℚ)^(a+1))*(w:ℚ)=(D:ℚ)*_root_.harmonic k := by
    have q := congrArg (Int.castRingHom ℚ) eq
    simp only [map_mul,Int.coe_castRingHom,Int.cast_natCast,H] at q
    rw [cast_scaled (least.mp (dvd_refl D) k small.le).1,first_harmonic,kp] at q
    push_cast at q
    exact q
  have positiveH := harmonic_pos (show k≠0 by omega)
  have nz : (w:ℚ)≠0 := by
    intro z;rw [z,mul_zero] at rep
    have : 0<(D:ℚ)*_root_.harmonic k := mul_pos (by exact_mod_cast dp) positiveH
    linarith
  have nneg : 0≤padicValRat 2 (w:ℚ) := by rw [padicValRat.of_int];exact Int.natCast_nonneg _
  have val := congrArg (padicValRat 2) rep
  rw [padicValRat.mul (by positivity) nz,padicValRat.pow (by decide : (2:ℚ)≠0),
    (show padicValRat 2 (2:ℚ)=1 from padicValRat.self (by decide : 1<(2:ℕ))),mul_one,
    padicValRat.mul (by exact_mod_cast dp.ne') positiveH.ne',padicValRat.of_nat,padicValRat_two_harmonic,
    logk,←Nat.factorization_def _ Nat.prime_two] at val
  change D.factorization 2≤_ at up
  change D.factorization 2=_
  omega

private theorem prefix_mod {N D K : ℕ} (np : 0<N) (common : (moments K).denominator∣D)
    (units : ∀ i<K, IsCoprime (N:ℤ) ((i+1:ℕ):ℤ)) {k : ℕ} (kK : k≤K) :
    (N:ℤ)^3∣(D:ℤ)*signed N k-((D:ℤ)-N*H D k+(N:ℤ)^2*E D k) := by
  induction k with
  | zero => simp [signed,H,E,scaled,moments]
  | succ k ih =>
    obtain ⟨w,hw⟩:=ih (by omega)
    obtain ⟨one,two⟩:=cleared common (show k<K by omega)
    apply (units k (by omega)).pow_left.dvd_of_dvd_mul_left
    refine ⟨(((k+1:ℕ):ℤ)-(N:ℤ))*w-E D k,?_⟩
    linear_combination (D:ℤ)*recurrence np k + (((k+1:ℕ):ℤ)-(N:ℤ))*hw + (N:ℤ)*one - (N:ℤ)^2*two

private noncomputable def label (D u v j : ℕ) : ℤ :=
  if j = 1 then H D u - H D v else if j = 2 then E D v - E D u else 0

private theorem bounded {D K : ℕ} (common : (moments K).denominator∣D)
    {u v : ℕ} (order : u≤v) (vK : v≤K) (j : ℕ) :
    |label D u v j|≤max (H D K) (E D K) := by
  have upper := least.mp common K (le_refl K)
  have left := least.mp common u (order.trans vK)
  have right := least.mp common v vK
  have nh (k) (div : (moments k).first.den∣D) : 0≤H D k := by
    exact_mod_cast (show (0:ℚ)≤ H D k by rw [H,cast_scaled div];exact mul_nonneg (Nat.cast_nonneg _) (first_pos k))
  have ne (k) (div : (moments k).second.den∣D) : 0≤E D k := by
    exact_mod_cast (show (0:ℚ)≤ E D k by rw [E,cast_scaled div];exact mul_nonneg (Nat.cast_nonneg _) (second_pos k))
  have mh (a b) (ab : a≤b) (ha : (moments a).first.den∣D) (hb : (moments b).first.den∣D) : H D a≤H D b := by
    exact_mod_cast (show (H D a:ℚ)≤ H D b by
      rw [H,H,cast_scaled ha,cast_scaled hb];exact mul_le_mul_of_nonneg_left (first_mono ab) (Nat.cast_nonneg _))
  have me (a b) (ab : a≤b) (ha : (moments a).second.den∣D) (hb : (moments b).second.den∣D) : E D a≤E D b := by
    exact_mod_cast (show (E D a:ℚ)≤ E D b by
      rw [E,E,cast_scaled ha,cast_scaled hb];exact mul_le_mul_of_nonneg_left (second_mono ab) (Nat.cast_nonneg _))
  have h := nh u left.1
  have e := ne u left.2
  have h1 := mh _ _ order left.1 right.1
  have h2 := mh _ _ vK right.1 upper.1
  have e1 := me _ _ order left.2 right.2
  have e2 := me _ _ vK right.2 upper.2
  have := le_max_left (H D K) (E D K)
  have := le_max_right (H D K) (E D K)
  unfold label
  split_ifs <;> rw [abs_le] <;> constructor <;> omega

/-- Exact maximum first- or second-order prefix coefficient plus the carry budget. -/
noncomputable def height (K : ℕ) : ℤ := let D := (moments K).denominator; max (H D K) (E D K)+D

theorem no_split {p q K u v i : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p≤q)
    (before : K<p) (small : height K<(p:ℤ)) (order : u≤v) (early : v≤K) (depth : i≤2) :
    let d:=digit (signed (p*q) v-signed (p*q) u) (p*q) i
    d=0 ∨ d.natAbs.Coprime (p*q) := by
  let D:ℕ:=(moments K).denominator
  let N:=p*q
  let A:=signed N v-signed N u
  let d:=digit A N i
  change d=0 ∨ d.natAbs.Coprime N
  by_cases z : d=0
  · exact Or.inl z
  have pos : 0<N:=Nat.mul_pos hp.pos hq.pos
  have cap : 0≤max (H D K) (E D K) := by
    have H := bounded (D:=D) (K:=K) (dvd_refl _) (u:=K) (v:=K) (le_refl _) (le_refl _) 0
    simpa [label] using H
  change max (H D K) (E D K)+(D:ℤ)<p at small
  have Dp : D<p := by exact_mod_cast (show (D:ℤ)<p by omega)
  have dpos : 0<D:=den_pos _
  have cop (x) (xp : 0<x) (xt : x<p) : IsCoprime (N:ℤ) (x:ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (Nat.coprime_mul_iff_right.mpr
      ⟨(hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt xp xt)).symm,
       (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt xp (xt.trans_le pq))).symm⟩).symm.gcd_eq_one
  have units (k : ℕ) (hk : k<K) : IsCoprime (N:ℤ) ((k+1:ℕ):ℤ) := cop _ (by omega) (by omega)
  obtain ⟨w,hw⟩:=prefix_mod pos (D:=D) (dvd_refl _) units early
  obtain ⟨t,ht⟩:=prefix_mod pos (D:=D) (dvd_refl _) units (order.trans early)
  have eq : (D:ℤ)*A+0=PascalTruncatedDigits.low N (label D u v) 3+(N:ℤ)^3*(w-t) := by
    simp only [PascalTruncatedDigits.low,sum_range_succ,sum_range_zero,label,zero_add,mul_zero,
      pow_one,mul_one,zero_mul,add_zero,one_mul,pow_zero]
    norm_num
    dsimp [A]
    linear_combination hw-ht
  have no (s : ℕ) (sd : s∣N) (ls : p≤s) (su : s≤N) : ¬s∣d.natAbs := by
    intro hit
    have h : (s:ℤ)∣d := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hit)
    exact z (digit_zero (s:=3) (i:=i) (A:=A) (k:=w-t) (h:=0) (f:=label D u v)
      (by exact_mod_cast pos) (Int.natCast_nonneg D) (cop D dpos Dp) (Int.natCast_dvd_natCast.mpr sd)
      (small.trans_le (by exact_mod_cast ls)) (by exact_mod_cast su) eq (by omega) (Int.natCast_nonneg D)
      (fun j _=>bounded (D:=D) (dvd_refl _) order early j) (by omega) h)
  exact Or.inr (Nat.coprime_mul_iff_right.mpr
    ⟨(hp.coprime_iff_not_dvd.mpr (no p (dvd_mul_right _ _) le_rfl (Nat.le_mul_of_pos_right _ hq.pos))).symm,
     (hq.coprime_iff_not_dvd.mpr (no q (dvd_mul_left _ _) pq (Nat.le_mul_of_pos_left _ hp.pos))).symm⟩)

set_option maxRecDepth 8192 in
theorem cutoff : height 466<(2:ℤ)^1023 ∧ 2^1023≤(moments 467).denominator := by decide +kernel

theorem through_466 {p q u v i : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p≤q)
    (width : 2^1023≤p) (order : u≤v) (early : v≤466) (depth : i≤2) :
    let d:=digit (signed (p*q) v-signed (p*q) u) (p*q) i
    d=0 ∨ d.natAbs.Coprime (p*q) := by
  apply no_split hp hq pq (K:=466) _ (cutoff.1.trans_le (by exact_mod_cast width)) order early depth
  exact lt_of_lt_of_le (by decide +kernel : 466<(2:ℕ)^1023) width

set_option maxRecDepth 8192 in
/-- The coefficient denominators equal the termwise ones at the boundary. -/
theorem boundary_denominators : (moments 465).denominator=PascalSubsetDenominator.D 465 2 ∧
    (moments 466).denominator=PascalSubsetDenominator.D 466 2 ∧
    (moments 467).denominator=PascalSubsetDenominator.D 467 2 := by
  simp only [PascalSubsetDenominator.D,ordinary_lcm]
  decide +kernel

/-- The maximal-weight terms at an odd prime-power boundary contribute
reciprocals of the nonzero residues. Their cleared sum vanishes. -/
theorem cancel_block {p M : ℕ} (hp : p.Prime) (odd : 2<p)
    (div : ∀ j∈Ico 1 p, j∣M) : p∣∑ j∈Ico 1 p,M/j := by
  let S:=Ico 1 p
  have inv {j : ℕ} (hj : j∈S) : p-j∈S := by
    obtain ⟨lo,hi⟩:=mem_Ico.mp hj
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have reflected : (∑ j∈S,M/(p-j))=∑ j∈S,M/j := by
    refine sum_bij' (fun j _=>p-j) (fun j _=>p-j) (fun _ hj=>inv hj) (fun _ hj=>inv hj) ?_ ?_ (fun _ _=>rfl)
    all_goals intro j hj;exact Nat.sub_sub_self (mem_Ico.mp hj).2.le
  have pairDiv (j) (hj : j∈S) : p∣M/j+M/(p-j) := by
    obtain ⟨lo,hi⟩:=mem_Ico.mp hj
    have mir:=mem_Ico.mp (inv hj)
    have a:=Nat.div_mul_cancel (div j hj)
    have b:=Nat.div_mul_cancel (div (p-j) (inv hj))
    have sum : j*(p-j)*(M/j+M/(p-j))=p*M := calc
      _ = (M/j*j)*(p-j)+(M/(p-j)*(p-j))*j := by ring
      _ = M*((p-j)+j) := by rw [a,b];ring
      _ = p*M := by rw [Nat.sub_add_cancel hi.le,Nat.mul_comm]
    have pj := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hi)
    have pm := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) mir.2)
    exact (pj.mul_right pm).dvd_of_dvd_mul_left (sum.symm ▸ dvd_mul_right p M)
  have both := dvd_sum pairDiv
  rw [sum_add_distrib,reflected,←two_mul] at both
  exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) odd)).dvd_of_dvd_mul_left both

/-- Adding the next maximal-weight term restores a nonzero residue. -/
theorem restore_block {p M : ℕ} (hp : p.Prime) (odd : 2<p)
    (div : ∀ j∈Ico 1 p, j∣M) (next : p+1∣M) (unit : ¬p∣M) :
    ¬p∣(∑ j∈Ico 1 p,M/j)+M/(p+1) := by
  intro hit
  have tail := (Nat.dvd_add_right (cancel_block hp odd div)).mp hit
  exact unit (Nat.div_mul_cancel next ▸ dvd_mul_of_dvd_left tail _)

set_option maxRecDepth 8192 in
theorem cancellation_examples :
    3*(moments 9).denominator=PascalSubsetDenominator.D 9 2 ∧
    15*(moments 27).denominator=PascalSubsetDenominator.D 27 2 := by
  simp only [PascalSubsetDenominator.D,ordinary_lcm]
  decide +kernel

end PrimeFactors.PascalReducedDenominator
