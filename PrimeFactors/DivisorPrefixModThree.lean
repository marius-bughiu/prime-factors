import PrimeFactors.ModularDivisorPrefix
import PrimeFactors.DivisorMassProgression
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# What the divisor-prefix residue modulo three measures

The full divisor-sum prefix becomes a count of floor quotients in one residue
class. The proper-divisor prefix differs by an explicit triangular correction.
At products of distinct primes congruent to one modulo three, the adjacent
difference selects one of two possible factor sums modulo nine.
-/

namespace PrimeFactors.DivisorPrefixModThree
open ArithmeticFunction Finset ModularDivisorPrefix DivisorAliasInterval

/-- The standard quadratic character of conductor three recovers the divisor
weight in the residue field. This identity also holds at n=0 under Mathlib's
empty-divisors convention. -/
theorem sigma_character (n : ℕ) : (sigma 1 n : ZMod 3) =
    ∑ d ∈ n.divisors, (legendreSym 3 d : ZMod 3) := by
  rw [sigma_one_apply,Nat.cast_sum]
  apply sum_congr rfl
  intro d _
  simpa using (legendreSym.eq_pow 3 (d:ℤ)).symm

/-- The partial sum of the nontrivial character of conductor three.
Each consecutive block of its values 1, −1, 0 sums to zero. -/
def indicator (t : ℕ) : ℕ := if t%3=1 then 1 else 0

private theorem triangle (t : ℕ) : (∑ i ∈ Icc 1 t, i)%3 = indicator t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [sum_Icc_succ_top (by omega : 1≤t+1),Nat.add_mod, ih]
    unfold indicator
    split_ifs <;> omega

/-- The full prefix reduces to counting complementary divisors whose floor
quotient is one modulo three. -/
theorem sigma_prefix (D : ℕ) : (∑ n ∈ Icc 1 D, sigma 1 n)%3 =
    ((Icc 1 D).filter fun v => (D/v)%3=1).card%3 := by
  have rows := DivisorMassProgression.mass_rows D 1 0
  have allRows (s : Finset ℕ) : s.filter (fun _ => True)=s := filter_true_of_mem (fun _ _ => trivial)
  simp only [DivisorMassProgression.mass,DivisorMassProgression.row,Nat.mod_one,eq_self,allRows] at rows
  rw [rows, Finset.sum_nat_mod]
  simp only [triangle,indicator,Finset.sum_boole,Nat.cast_id]

/-- Group the long side of the hyperbola by its quotient. All divisions here
have denominators at most √D+1, so a single table of floor quotients suffices. -/
theorem grouped_count (D : ℕ) :
    ((Icc 1 D).filter fun v => (D/v)%3=1).card =
      ((Icc 1 D.sqrt).filter fun v => (D/v)%3=1).card +
      ∑ j ∈ (Icc 1 D.sqrt).filter (fun j => j%3=1),
        (D/j - max D.sqrt (D/(j+1))) := by
  let S := (Icc 1 D).filter fun v => (D/v)%3=1
  let hi := S.filter (fun v => ¬v≤D.sqrt)
  let J := (Icc 1 D.sqrt).filter fun j => j%3=1
  have split := filter_card_add_filter_neg_card_eq_card (s:=S) (fun v => v≤D.sqrt)
  have small : S.filter (fun v => v≤D.sqrt) = (Icc 1 D.sqrt).filter fun v => (D/v)%3=1 := by
    ext v
    simp only [S,mem_filter,mem_Icc]
    have := Nat.sqrt_le_self D
    omega
  have maps : hi.toSet.MapsTo (fun v => D/v) J := by
    intro v hv
    obtain ⟨⟨⟨pos,le⟩,res⟩,large⟩ : ((1≤v ∧ v≤D) ∧ (D/v)%3=1) ∧ ¬v≤D.sqrt := by
      simpa only [hi,S,mem_coe,mem_filter,mem_Icc] using hv
    change D/v ∈ J
    have cut := (Nat.div_lt_iff_lt_mul (by omega : 0<v)).mpr
      ((Nat.lt_succ_sqrt D).trans_le (Nat.mul_le_mul_left _ (by omega : D.sqrt+1≤v)))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.one_le_div_iff (by omega)).mpr le,by omega⟩,res⟩
  have fiber (j : ℕ) (hj : j∈J) : hi.filter (fun v => D/v=j) =
      Ioc (max D.sqrt (D/(j+1))) (D/j) := by
    obtain ⟨⟨jp,_⟩,jr⟩ := mem_filter.mp hj |>.imp_left mem_Icc.mp
    ext v
    simp only [hi,S,mem_filter,mem_Icc,mem_Ioc,max_lt_iff]
    constructor
    · rintro ⟨⟨⟨⟨vp,vd⟩,res⟩,large⟩,eq⟩
      have high := (Nat.div_lt_iff_lt_mul (by omega : 0<v)).mp (by omega : D/v<j+1)
      have low := (Nat.le_div_iff_mul_le (by omega : 0<v)).mp eq.ge
      exact ⟨⟨by omega,(Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa only [mul_comm] using high)⟩,
        (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa only [mul_comm] using low)⟩
    · rintro ⟨⟨large,high⟩,low⟩
      have vp : 0<v := by omega
      have top := (Nat.le_div_iff_mul_le (by omega : 0<j)).mp low
      have bottom := (Nat.div_lt_iff_lt_mul (by omega : 0<j+1)).mp high
      have eq : D/v=j := le_antisymm (by
        have h := (Nat.div_lt_iff_lt_mul vp).mpr (by simpa only [mul_comm] using bottom : D < (j+1)*v)
        omega) ((Nat.le_div_iff_mul_le vp).mpr (by simpa only [mul_comm] using top))
      exact ⟨⟨⟨⟨vp,low.trans (Nat.div_le_self ..)⟩,eq ▸ jr⟩,by omega⟩,eq⟩
  change S.card = _ + _
  rw [←split,small]
  congr 1
  change hi.card = _
  rw [card_eq_sum_card_fiberwise maps]
  exact sum_congr rfl (fun j hj => by rw [fiber j hj,Nat.card_Ioc])

private theorem correct {D : ℕ} (pos : 0<D) :
    (∑ n ∈ Icc 1 D, sigma 1 n) + 1 = prefixValue D + (∑ i ∈ Icc 1 D, i) + D := by
  induction D with
  | zero => omega
  | succ d ih =>
    by_cases z : d=0
    · subst d; decide +kernel
    have step := sum_Icc_succ_top (show 2≤d+1 by omega) (fun n => (coeff n).toNat)
    change prefixValue (d+1) = prefixValue d + (coeff (d+1)).toNat at step
    have nonneg : 0 ≤ coeff (d+1) := by
      rw [DivisorFourierSupport.coeff_pairs (by omega)]; positivity
    have id : (coeff (d+1)).toNat + (d+1) + 1 = sigma 1 (d+1) := by
      exact_mod_cast (show ((coeff (d+1)).toNat:ℤ) + (d+1:ℕ) + 1 = (sigma 1 (d+1):ℕ) by
        rw [Int.toNat_of_nonneg nonneg,coeff]; push_cast; ring)
    rw [sum_Icc_succ_top (show 1≤d+1 by omega),sum_Icc_succ_top (show 1≤d+1 by omega)
      (fun n => n),step]
    specialize ih (by omega)
    omega

/-- Both correction terms are public. This version avoids subtraction in ℕ. -/
theorem proper_prefix {D : ℕ} (pos : 0<D) :
    (prefixValue D + indicator D + D)%3 =
      (((Icc 1 D).filter fun v => (D/v)%3=1).card + 1)%3 := by
  have full := sigma_prefix D
  have tri := triangle D
  have eq := correct pos
  omega

private theorem jump {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p<q) :
    prefixValue (p*q) = prefixValue (p*q-1) + (p+q) := by
  have enough : 2≤p*q := hp.two_le.trans (Nat.le_mul_of_pos_right p hq.pos)
  have split := sum_Icc_succ_top (show 2≤p*q-1+1 by omega) (fun n => (coeff n).toNat)
  rw [show p*q-1+1=p*q by omega,coeff_semiprime hp hq ord.ne] at split
  simpa only [prefixValue,←Nat.cast_add,Int.toNat_natCast] using split

private theorem residue_cases (p q : ℕ) :
    ((p*q)%3=2 → (p+q)%3=0) ∧
    ((p*q)%3=1 → (p%3=1 ∧ q%3=1 ∧ (p+q)%3=2) ∨
      (p%3=2 ∧ q%3=2 ∧ (p+q)%3=1)) := by
  have table : ∀ a b : Fin 3, ((a.val*b.val)%3=2 → (a.val+b.val)%3=0) ∧
      ((a.val*b.val)%3=1 → (a.val=1 ∧ b.val=1 ∧ (a.val+b.val)%3=2) ∨
        (a.val=2 ∧ b.val=2 ∧ (a.val+b.val)%3=1)) := by decide
  simpa only [Nat.mul_mod p q,Nat.add_mod p q] using
    table ⟨p%3,Nat.mod_lt _ (by decide)⟩ ⟨q%3,Nat.mod_lt _ (by decide)⟩

/-- A product congruent to two forces identical adjacent residues. -/
theorem adjacent_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p<q)
    (two : (p*q)%3=2) : prefixValue (p*q) ≡ prefixValue (p*q-1) [MOD 3] := by
  rw [jump hp hq ord]
  have h := (residue_cases p q).1 two
  change _%3=_%3
  omega

/-- In the other unit class, the adjacent jump selects the common residue
of both primes. A jump of two picks the primes that are one modulo three. -/
theorem adjacent_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p<q)
    (one : (p*q)%3=1) :
    ((prefixValue (p*q) ≡ prefixValue (p*q-1)+2 [MOD 3]) ↔ p%3=1 ∧ q%3=1) ∧
    ((prefixValue (p*q) ≡ prefixValue (p*q-1)+1 [MOD 3]) ↔ p%3=2 ∧ q%3=2) := by
  rw [jump hp hq ord]
  have cancel (b : ℕ) : (prefixValue (p*q-1)+(p+q) ≡ prefixValue (p*q-1)+b [MOD 3]) ↔
      p+q ≡ b [MOD 3] := ⟨Nat.ModEq.add_left_cancel' _,Nat.ModEq.add_left _⟩
  rw [cancel,cancel]
  obtain ⟨a,b,s⟩|⟨a,b,s⟩ := (residue_cases p q).2 one
  all_goals simp [Nat.ModEq,a,b,s]

/-- The two possible residues modulo nine are (N+1) and its additive inverse.
The same adjacent reading selects between them. -/
theorem lift_nine {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p<q)
    (one : (p*q)%3=1) :
    ((prefixValue (p*q) ≡ prefixValue (p*q-1)+2 [MOD 3]) → p+q ≡ p*q+1 [MOD 9]) ∧
    ((prefixValue (p*q) ≡ prefixValue (p*q-1)+1 [MOD 3]) → (p+q)+(p*q+1) ≡ 0 [MOD 9]) := by
  have classif := adjacent_one hp hq ord one
  constructor
  · intro h
    obtain ⟨a,b⟩ := classif.1.mp h
    let x := p/3
    let y := q/3
    have px : p=3*x+1 := by dsimp [x]; omega
    have qy : q=3*y+1 := by dsimp [y]; omega
    rw [px,qy,show (3*x+1)*(3*y+1)+1 = (3*x+1+(3*y+1))+9*(x*y) by ring]
    simp [Nat.ModEq]
  · intro h
    obtain ⟨a,b⟩ := classif.2.mp h
    have div : 9 ∣ (p+1)*(q+1) := Nat.mul_dvd_mul (by omega : 3∣p+1) (by omega : 3∣q+1)
    rw [show p+q+(p*q+1)=(p+1)*(q+1) by ring]
    exact Nat.modEq_zero_iff_dvd.mpr div

/-- For a product congruent to one, the nonpublic decision is equivalent
to the existence of a unit of order three modulo the product. -/
theorem order_three {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p<q)
    (one : (p*q)%3=1) :
    (prefixValue (p*q) ≡ prefixValue (p*q-1)+2 [MOD 3]) ↔
      ∃ u : (ZMod (p*q))ˣ, orderOf u=3 := by
  letI : NeZero (p*q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have iff : (∃ u : (ZMod (p*q))ˣ, orderOf u=3) ↔ 3∣(p*q).totient := by
    rw [←ZMod.card_units_eq_totient]
    constructor
    · rintro ⟨u,eq⟩
      rw [←eq]
      exact orderOf_dvd_card
    · exact exists_prime_orderOf_dvd_card 3
  rw [iff,Nat.totient_mul ((Nat.coprime_primes hp hq).mpr ord.ne),Nat.totient_prime hp,
    Nat.totient_prime hq,Nat.prime_three.dvd_mul,(adjacent_one hp hq ord one).1]
  obtain ⟨a,b,_⟩|⟨a,b,_⟩ := (residue_cases p q).2 one
  all_goals have := hp.two_le; have := hq.two_le; omega

/-- The two products have identical residues modulo 36, with opposite
decisions from the adjacent readings. -/
theorem controls :
    55%36=91%36 ∧
    (prefixValue 55 ≡ prefixValue 54+1 [MOD 3]) ∧
    (prefixValue 91 ≡ prefixValue 90+2 [MOD 3]) := by
  exact ⟨by decide,
    (adjacent_one (p:=5) (q:=11) (by decide) (by decide) (by decide) (by decide)).2.mpr (by decide),
    (adjacent_one (p:=7) (q:=13) (by decide) (by decide) (by decide) (by decide)).1.mpr (by decide)⟩

/-- Both 12-bit controls are products of distinct six-bit primes. Their
residues modulo 36 coincide, while their adjacent readings separate them. -/
theorem balanced_controls :
    43*61=2623 ∧ 53*59=3127 ∧ 2623%36=3127%36 ∧
    Nat.Prime 43 ∧ Nat.Prime 61 ∧ Nat.Prime 53 ∧ Nat.Prime 59 ∧
    (prefixValue (43*61) ≡ prefixValue (43*61-1)+2 [MOD 3]) ∧
    (prefixValue (53*59) ≡ prefixValue (53*59-1)+1 [MOD 3]) := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    (adjacent_one (p:=43) (q:=61) (by decide) (by decide) (by decide) (by decide)).1.mpr (by decide),
    (adjacent_one (p:=53) (q:=59) (by decide) (by decide) (by decide) (by decide)).2.mpr (by decide)⟩

end PrimeFactors.DivisorPrefixModThree
