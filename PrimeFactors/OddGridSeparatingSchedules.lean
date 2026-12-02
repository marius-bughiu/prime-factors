import PrimeFactors.SampledSieve
import PrimeFactors.OddPrefixLinearDistance

/-! # Choosing a single list of supplied parity readings for all product residues

A constant relative distance lets us choose a list before seeing the public
product or the readings. Its length is logarithmic in the prime width.
Sampling costs and the arithmetic cost of an actual reading are separate. -/

namespace PrimeFactors.OddGridSeparatingSchedules

open Finset OddPrefixShiftKernel
open scoped Classical

/-- Clearing denominators transfers a per-draw agreement bound to a block. -/
private theorem half_block {p H keep den k : ℕ} (d : 0 < den)
    (h : den*p ≤ keep*H) (decay : 2*keep^k ≤ den^k) : 2*p^k ≤ H^k := by
  have pow := Nat.pow_le_pow_left h k
  rw [mul_pow,mul_pow] at pow
  apply Nat.le_of_mul_le_mul_left (c:=den^k) _ (pow_pos d _)
  calc
    den^k*(2*p^k) = 2*(den^k*p^k) := by ring
    _ ≤ 2*(keep^k*H^k) := Nat.mul_le_mul_left 2 pow
    _ ≤ den^k*H^k := by rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ decay

private abbrev U (l : ℕ) := (ZMod l)ˣ
private abbrev Triple (l : ℕ) := U l × U l × U l

/-- At fixed width, a triple lists a product residue, then two possible
first endings. Division determines both partners. -/
private noncomputable def rivals (l : ℕ) [NeZero l] : Finset (Triple l) :=
  univ.filter fun ⟨r,a,c⟩ => ¬Equivalent a (r/a) c (r/c)

private noncomputable def agree {l : ℕ} (v : Triple l) : Finset ℕ :=
  (Icc 1 (l/2)).filter fun j : ℕ =>
    column v.2.1 j + column (v.1/v.2.1) j = column v.2.2 j + column (v.1/v.2.2) j

def Separates (l : ℕ) (S : Finset ℕ) := ∀a b c e : U l, a*b=c*e →
  (∀j∈S, column a j+column b j = column c j+column e j) → Equivalent a b c e

/-- Finite counting, with the distance hypothesis visible. A *single* schedule
works for every product residue. Repeated entries of the sampled tuple
are discarded. -/
theorem of_fraction {l m keep den block : ℕ} [Fact l.Prime] (bits : l≤2^m)
    (den_pos : 0 < den) (block_pos : 0 < block) (decay : 2*keep^block ≤ den^block)
    (agreement : ∀ a b c e : U l, a*b=c*e → ¬Equivalent a b c e →
      den*((Icc 1 (l/2)).filter fun j : ℕ => column a j+column b j = column c j+column e j).card
        ≤ keep*(l/2)) :
    ∃ S : Finset ℕ, S⊆Icc 1 (l/2) ∧ S.card≤(3*block)*m ∧ Separates l S := by
  classical
  let H := l/2
  let p := keep*H/den
  let k := block*(3*m)
  have size : (Icc 1 (l/2)).card=H := by simp [Nat.card_Icc,H]
  have pass (v : Triple l) (hv : v∈rivals l) : (agree v).card≤p := by
    obtain ⟨r,a,c⟩ := v
    exact (Nat.le_div_iff_mul_le den_pos).mpr (by
      rw [mul_comm]
      exact agreement a (r/a) c (r/c) (by simp [mul_comm]) (mem_filter.mp hv).2)
  have count := surviving_sample_count (rivals l) agree p k pass
  have lp : 1<l := (Fact.out : l.Prime).one_lt
  have hp : 0<H := by dsimp [H]; omega
  have units : Fintype.card (U l)=l-1 := by rw [ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : l.Prime)]
  have tr : (rivals l).card < 2^(3*m) := calc
    _ ≤ Fintype.card (Triple l) := card_le_univ _
    _ = (l-1)^3 := by simp only [Fintype.card_prod,units]; ring
    _ < (2^m)^3 := Nat.pow_lt_pow_left (by omega) (by decide)
    _ = 2^(3*m) := by rw [Nat.mul_comm 3 m,pow_mul]
  have room : (rivals l).card*p^k < H^k := by
    by_cases zero : p=0
    · have mp : 0<m := by cases m with
        | zero => simp at bits; omega
        | succ m => omega
      simp only [zero,zero_pow (by exact Nat.mul_ne_zero block_pos.ne' (by omega) : k≠0),mul_zero]
      exact pow_pos hp _
    · exact (Nat.mul_lt_mul_of_pos_right tr (pow_pos (Nat.pos_of_ne_zero zero) _)).trans_le
        (by
          change 2^(3*m)*p^(block*(3*m)) ≤ H^(block*(3*m))
          rw [pow_mul p,pow_mul H,←mul_pow]
          exact Nat.pow_le_pow_left (half_block den_pos (Nat.mul_div_le (keep*H) den) decay) _)
  let pool := Fintype.piFinset (fun _ : Fin k => Icc 1 (l/2))
  have more : (rivals l |>.biUnion (fun v => Fintype.piFinset (fun _ : Fin k => agree v))).card < pool.card := by
    rw [Fintype.card_piFinset_const,size]; exact count.trans_lt room
  obtain ⟨f,inp,out⟩ := exists_mem_not_mem_of_card_lt_card more
  have legal := Fintype.mem_piFinset.mp inp
  refine ⟨univ.image f,?_,?_,?_⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact legal i
  · exact card_image_le.trans (by simp [k, Nat.mul_left_comm, Nat.mul_assoc])
  · intro a b c e prod same
    apply Classical.byContradiction
    intro diff
    let r:=a*b
    have rb : r/a=b := by exact mul_div_cancel_left a b
    have re : r/c=e := by dsimp only [r]; rw [prod,mul_div_cancel_left]
    apply out
    apply mem_biUnion.mpr
    refine ⟨(r,a,c),mem_filter.mpr ⟨mem_univ _,?_⟩,Fintype.mem_piFinset.mpr (fun i=>?_ )⟩
    · change ¬Equivalent a (r/a) c (r/c); simpa only [rb,re] using diff
    · apply mem_filter.mpr
      refine ⟨legal i,?_⟩
      change column a (f i)+column (r/a) (f i)=column c (f i)+column (r/c) (f i)
      simpa only [rb,re] using same (f i) (mem_image_of_mem _ (mem_univ i))

/-- Convert a distance estimate to the number of sites that can agree. -/
theorem agreement_add_distance {l : ℕ} (a b c e : U l) :
    ((Icc 1 (l/2)).filter fun j : ℕ => column a j+column b j = column c j+column e j).card +
    ((Icc 1 (l/2)).filter fun j : ℕ => column a j+column b j ≠ column c j+column e j).card =
      l/2 := by
  classical
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using filter_card_add_filter_neg_card_eq_card
    (s:=Icc 1 (l/2)) (p:=fun j : ℕ => column a j+column b j = column c j+column e j)

theorem of_distance {l m : ℕ} [Fact l.Prime] (bits : l≤2^m)
    (distance : ∀a b c e : U l, a*b=c*e → ¬Equivalent a b c e →
      l/2 < 32*((Icc 1 (l/2)).filter fun j : ℕ => column a j+column b j ≠ column c j+column e j).card) :
    ∃ S : Finset ℕ, S⊆Icc 1 (l/2) ∧ S.card≤66*m ∧ Separates l S := by
  apply of_fraction (keep:=31) (den:=32) (block:=22) bits (by decide) (by decide) (by decide +kernel)
  intro a b c e h ne
  have := distance a b c e h ne
  have := agreement_add_distance a b c e
  omega

/-- The numerators depend on the prime width alone. A list of at most
66 times the bit length works simultaneously for every public remainder. -/
theorem universal {l : ℕ} [Fact l.Prime] (lo : Odd l) :
    ∃ S : Finset ℕ, S⊆Icc 1 (l/2) ∧ S.card≤66*(l.log2+1) ∧ Separates l S := by
  apply of_distance Nat.lt_log2_self.le
  intro a b c e prod diff
  have lower := OddPrefixLinearDistance.fixed_product lo a b c e prod diff
  obtain ⟨k,hk⟩ := lo
  omega

open private PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit from PrimeFactors.FiniteRationalPrefixAmbiguity
open private PrimeFactors.OddPrimePrefixRecovery.promote PrimeFactors.OddPrimePrefixRecovery.promote_neg
  from PrimeFactors.OddPrimePrefixRecovery

/-- Distinguishing the two parity columns suffices for the actual Jacobi readings.
The public product remainder cancels the known product term at each queried site. -/
theorem actual {l : ℕ} [Fact l.Prime] (lo : Odd l) {S : Finset ℕ} (splits : Separates l S)
    {p q a b : ℕ} (pp : p.Prime) (qp : q.Prime) (ap : a.Prime) (bp : b.Prime)
    (pq : p≠q) (ab : a≠b) (po : Odd p) (qo : Odd q) (ao : Odd a) (bo : Odd b)
    (pc : p.Coprime l) (qc : q.Coprime l) (ac : a.Coprime l) (bc : b.Coprime l)
    (prod : p*q ≡ a*b [MOD l*2])
    (readings : ∀j∈S, (JacobiEighthParity.characterSum (p*q) (j*(p*q)/l):Bit)=
      (JacobiEighthParity.characterSum (a*b) (j*(a*b)/l):Bit)) :
    Equivalent (p:ZMod (l*2)) (q:ZMod (l*2)) (a:ZMod (l*2)) (b:ZMod (l*2)) := by
  let P:=ZMod.unitOfCoprime p pc
  let Q:=ZMod.unitOfCoprime q qc
  let A:=ZMod.unitOfCoprime a ac
  let B:=ZMod.unitOfCoprime b bc
  have product : P*Q=A*B := by
    apply Units.ext
    simp only [Units.val_mul,P,Q,A,B,ZMod.coe_unitOfCoprime,←Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff ..).mpr (prod.of_dvd (dvd_mul_right l 2))
  have raw (j : ℕ) (hj : j∈S) : column P j+column Q j=column A j+column B j := by
    have same := readings j hj
    rw [FiniteRationalPrefixAmbiguity.raw_four_floors pp qp pq,
      FiniteRationalPrefixAmbiguity.raw_four_floors ap bp ab,
      PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit prod j] at same
    dsimp only [P,Q,A,B]
    linear_combination same + OddPrimePrefixRecovery.floor_column lo po pc j +
      OddPrimePrefixRecovery.floor_column lo qo qc j - OddPrimePrefixRecovery.floor_column lo ao ac j -
      OddPrimePrefixRecovery.floor_column lo bo bc j
  have eq {x y : ℕ} {xc : x.Coprime l} {yc : y.Coprime l} (xo : Odd x) (yo : Odd y)
      (h : ZMod.unitOfCoprime x xc=ZMod.unitOfCoprime y yc) := PrimeFactors.OddPrimePrefixRecovery.promote lo xo yo
    (by simpa only [ZMod.coe_unitOfCoprime] using congrArg Units.val h)
  have neg {x y : ℕ} {xc : x.Coprime l} {yc : y.Coprime l} (xo : Odd x) (yo : Odd y)
      (h : ZMod.unitOfCoprime x xc= -ZMod.unitOfCoprime y yc) := PrimeFactors.OddPrimePrefixRecovery.promote_neg lo xo yo
    (by simpa only [ZMod.coe_unitOfCoprime,Units.val_neg] using congrArg Units.val h)
  rcases splits P Q A B product raw with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · exact Or.inl ⟨eq po ao x,eq qo bo y⟩
  · exact Or.inr (Or.inl ⟨eq po bo x,eq qo ao y⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨neg po ao x,neg qo bo y⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨neg po bo x,neg qo ao y⟩))

/-- The fourteen measured parities of a bounded product at width 257. -/
theorem example_113353 : 263*431=113353 ∧ 113353%514=273 ∧
    ∀i : Fin 14, let j:=([1,2,10,28,31,38,46,55,59,69,81,95,105,113] : List ℕ)[i];
      (JacobiEighthParity.characterSum 113353 (j*113353/257):Bit)=
        ([1,1,0,1,0,1,0,0,0,0,1,0,0,0] : List Bit)[i] := by
  refine ⟨by decide,by decide,?_⟩
  intro i
  dsimp only
  have raw:=FiniteRationalPrefixAmbiguity.raw_four_floors (by norm_num : Nat.Prime 263)
    (by norm_num : Nat.Prime 431) (by decide : (263:ℕ)≠431)
    (([1,2,10,28,31,38,46,55,59,69,81,95,105,113] : List ℕ)[i]) 257
  change (JacobiEighthParity.characterSum 113353 (_*113353/257):Bit)=_ at raw
  rw [raw]
  fin_cases i <;> decide

end PrimeFactors.OddGridSeparatingSchedules
