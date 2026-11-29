import PrimeFactors.DyadicSquareDecisionReadout
import PrimeFactors.ForcedTotientDivisor
import PrimeFactors.SplittingGuessPrimes
import PrimeFactors.DivisorPrefixModFour

/-! # A fixed product residue cannot supply the selected square answer

Every unit class of a fixed positive multiple of eight contains products of
two arbitrarily large distinct primes with every admissible combination of the
square answers. For product class one, opposite answers also occur with both
primes in one binary width interval, using divergence of reciprocal primes.
Neither assertion prescribes an upper bound on the prime widths.
-/

namespace PrimeFactors.SquareDecisionWheelObstruction

open SingleSquareSumModSixteen DyadicSquareDecisionReadout Finset
open private PrimeFactors.ForcedTotientDivisor.reduced from PrimeFactors.ForcedTotientDivisor
open private PrimeFactors.SingleSquareSumModSixteen.square_local
  PrimeFactors.SingleSquareSumModSixteen.localBit from PrimeFactors.SingleSquareSumModSixteen
open private PrimeFactors.DyadicSquareDecisionReadout.two_product from PrimeFactors.DyadicSquareDecisionReadout

/-- A chosen unit class of the first factor modulo eight can occur inside
every fixed unit product class modulo a positive multiple of eight. -/
theorem realize_factor {T : ℕ} [NeZero T] (eight : 8∣T) {n a : ℕ}
    (unit : n.Coprime T) (odd : a.Coprime 8) (B : ℕ) :
    ∃ p q : ℕ, B<p ∧ p<q ∧ p.Prime ∧ q.Prime ∧ p*q≡n [MOD T] ∧ p≡a [MOD 8] := by
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective eight (ZMod.unitOfCoprime a odd)
  let w := ZMod.unitOfCoprime n unit
  let v := w/u
  obtain ⟨p,above,pp,pu⟩ := Nat.forall_exists_prime_gt_and_eq_mod u.isUnit B
  obtain ⟨q,lt,qp,qv⟩ := Nat.forall_exists_prime_gt_and_eq_mod v.isUnit p
  have product : ((p*q:ℕ):ZMod T)=n := by
    rw [Nat.cast_mul,pu,qv,←ZMod.coe_unitOfCoprime n unit]
    change (↑(u*(w/u)) : ZMod T) = ↑w
    rw [mul_comm u,div_mul_cancel]
  have first := PrimeFactors.ForcedTotientDivisor.reduced eight pu
  rw [hu,ZMod.coe_unitOfCoprime] at first
  exact ⟨p,q,above,lt,pp,qp,(ZMod.natCast_eq_natCast_iff ..).mp product,
    (ZMod.natCast_eq_natCast_iff ..).mp first⟩

private theorem truth_table : ∀ z : Fin 8, z.val%2=1 → ∀ f s : Bool,
    let a := representative z.val f s
    a<8 ∧ a.Coprime 8 ∧ (f=true ↔ PrimeFactors.SingleSquareSumModSixteen.localBit z.val a=true) ∧
      ∀ y : Fin 8, a*y.val%8=z.val → z.val=1 →
        (s=true ↔ (a=1 ∨ a=7) ∧ (y.val=1 ∨ y.val=7)) := by decide +kernel

/-- In a prescribed public product class the selected answer is arbitrary.
In the one-modulo-eight branch the second answer is independently arbitrary. -/
theorem all_answers {T : ℕ} [NeZero T] (eight : 8∣T) {n : ℕ}
    (unit : n.Coprime T) (B : ℕ) (f s : Bool) :
    ∃ p q : ℕ, B<p ∧ p<q ∧ p.Prime ∧ q.Prime ∧ p*q≡n [MOD T] ∧ Answers (p*q) f s := by
  let z : Fin 8 := ⟨n%8,Nat.mod_lt _ (by decide)⟩
  let a := representative z.val f s
  have nodd := Nat.odd_iff.mp (Nat.coprime_two_right.mp
    (Nat.Coprime.of_dvd_right ((by decide : 2∣8).trans eight) unit))
  have zo : z.val%2=1 := by dsimp [z]; omega
  obtain ⟨small,odd,truth,both⟩ := truth_table z zo f s
  obtain ⟨p,q,above,lt,pp,qp,prod,pc⟩ := realize_factor eight unit odd (max B 2)
  have big : B<p := (le_max_left B 2).trans_lt above
  have po : p≠2 := ((le_max_right B 2).trans_lt above).ne'
  have qo : q≠2 := ((le_max_right B 2).trans_lt (above.trans lt)).ne'
  have prod8 : p*q≡z.val [MOD 8] := (prod.of_dvd eight).trans (Nat.mod_modEq n 8).symm
  have same : (p*q)%8=z.val := (prod.of_dvd eight : (p*q)%8=n%8)
  have pa : p%8=a := (show p%8=a%8 from pc).trans (Nat.mod_eq_of_lt small)
  have localEq : PrimeFactors.SingleSquareSumModSixteen.localBit (p*q) p =
      PrimeFactors.SingleSquareSumModSixteen.localBit z.val a := by
    simp only [PrimeFactors.SingleSquareSumModSixteen.localBit,
      show (p*q)%8=z.val%8 from prod8,show (p*q)%4=z.val%4 from prod8.of_dvd (by decide),
      show p%8=a%8 from pc,show p%4=a%4 from pc.of_dvd (by decide)]
  refine ⟨p,q,big,lt,pp,qp,prod,truth.trans (localEq ▸
    (PrimeFactors.SingleSquareSumModSixteen.square_local pp qp lt.ne po qo).symm),?_⟩
  intro one
  let y : Fin 8 := ⟨q%8,Nat.mod_lt _ (by decide)⟩
  have xy : a*y.val%8=z.val := by
    rw [←pa]
    simpa only [y,←Nat.mul_mod] using same
  simpa only [PrimeFactors.DyadicSquareDecisionReadout.two_product pp qp lt.ne po qo,pa,y]
    using both y xy (same.symm.trans one)

/-- With at most one positive integer at each binary width, the reciprocal
sum over any finite subset is at most two. -/
private theorem one_per_width (S : Finset ℕ) (hpos : ∀ p∈S, 0<p)
    (hinj : Set.InjOn (Nat.log 2) (S : Set ℕ)) :
    (∑ p∈S, (1:ℝ)/p)≤2 := by
  classical
  let K := S.sup (Nat.log 2) + 1
  calc
    _ ≤ ∑ p∈S, (1/(2:ℝ))^(Nat.log 2 p) := by
      apply sum_le_sum
      intro p hp
      rw [one_div_pow]
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.pow_log_le_self 2 (hpos p hp).ne'
    _ = ∑ j∈S.image (Nat.log 2), (1/(2:ℝ))^j := (sum_image hinj).symm
    _ ≤ ∑ j∈range K, (1/(2:ℝ))^j := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro j hj
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.lt_succ_of_le (le_sup hp))
    _ ≤ 2 := sum_geometric_two_le K

/-- Every invertible progression contains two distinct primes of one binary
width above any prescribed lower bound. The common width may depend on the
progression and the bound. -/
theorem same_width_primes {T : ℕ} [NeZero T] (u : (ZMod T)ˣ) (B : ℕ) :
    ∃ p q : ℕ, B<p ∧ p<q ∧ p.Prime ∧ q.Prime ∧ Nat.log 2 p=Nat.log 2 q ∧
      (p:ZMod T)=u ∧ (q:ZMod T)=u := by
  classical
  by_contra none
  apply SplittingGuessPrimes.not_summable_progression u.isUnit
  apply summable_of_sum_range_le (c:=(∑ p∈range (B+1),(1:ℝ)/p)+2)
  · intro p
    dsimp [SplittingGuessPrimes.reciprocal]
    split <;> positivity
  intro k
  let U := (range k).filter fun p : ℕ => p.Prime ∧ (p:ZMod T)=u
  let V := U ∩ range (B+1)
  have count : (∑ p∈range k, SplittingGuessPrimes.reciprocal (u:ZMod T) p) =
      ∑ p∈U,(1:ℝ)/p := by dsimp only [U]; rw [sum_filter]; rfl
  rw [count]
  have small : (∑ p∈V,(1:ℝ)/p) ≤ ∑ p∈range (B+1),(1:ℝ)/p :=
    sum_le_sum_of_subset_of_nonneg (inter_subset_right : V⊆_) (fun _ _ _ => by positivity)
  have valid (p : ℕ) (h : p∈U\V) : B<p ∧ p.Prime ∧ (p:ZMod T)=u := by
    obtain ⟨inside,out⟩ := mem_sdiff.mp h
    refine ⟨?_,(mem_filter.mp inside).2⟩
    by_contra! early
    exact out (mem_inter.mpr ⟨inside,mem_range.mpr (by omega)⟩)
  have tail := one_per_width (U\V) (fun p hp => (valid p hp).2.1.pos) (by
    intro p hp q hq same
    obtain ⟨bp,pp,pu⟩ := valid p hp
    obtain ⟨bq,qp,qu⟩ := valid q hq
    rcases lt_trichotomy p q with lt | eq | gt
    · exact False.elim (none ⟨p,q,bp,lt,pp,qp,same,pu,qu⟩)
    · exact eq
    · exact False.elim (none ⟨q,p,bq,gt,qp,pp,same.symm,qu,pu⟩))
  have combined := sum_sdiff (f:=fun p : ℕ => (1:ℝ)/p) (inter_subset_left : V⊆U)
  linarith only [small,tail,combined]

/-- With product class one on the entire fixed wheel and the +2 decision
held true, the −1 decision can still have either answer on genuine prime pairs
of identical bit width. -/
theorem balanced_answers {T : ℕ} [NeZero T] (eight : 8∣T) (B : ℕ) (f : Bool) :
    ∃ p q : ℕ, B<p ∧ p<q ∧ p.Prime ∧ q.Prime ∧ Nat.log 2 p=Nat.log 2 q ∧
      p*q≡1 [MOD T] ∧ Answers (p*q) f true := by
  let u : (ZMod T)ˣ := if f then 1 else -1
  obtain ⟨p,q,above,lt,pp,qp,width,pu,qu⟩ := same_width_primes u (max B 2)
  have po : p≠2 := ((le_max_right B 2).trans_lt above).ne'
  have qo : q≠2 := ((le_max_right B 2).trans_lt (above.trans lt)).ne'
  have prod : p*q≡1 [MOD T] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_mul,pu,qu]
    cases f <;> simp [u]
  have res (v : ℕ) (hv : (v:ZMod T)=u) : v%8=(if f then 1 else 7) := by
    have reduced := congrArg (ZMod.castHom eight (ZMod 8)) hv
    have eq : (v:ZMod 8)=((if f then 1 else 7 : ℕ):ZMod 8) := by
      cases f
      · change (ZMod.castHom eight (ZMod 8)) (v:ZMod T) =
          (ZMod.castHom eight (ZMod 8)) (-1) at reduced
        rw [map_natCast,map_neg,map_one] at reduced
        exact reduced.trans (by decide : (-1:ZMod 8)=7)
      · change (ZMod.castHom eight (ZMod 8)) (v:ZMod T) =
          (ZMod.castHom eight (ZMod 8)) 1 at reduced
        rw [map_natCast,map_one] at reduced
        exact reduced
    have h := (ZMod.natCast_eq_natCast_iff ..).mp eq
    cases f <;> exact h
  have four : (p*q)%4=1 := prod.of_dvd ((by decide : 4∣8).trans eight)
  have pf : p%4=(if f then 1 else 7)%4 :=
    (show p≡(if f then 1 else 7) [MOD 8] by cases f <;> exact res p pu).of_dvd (by decide)
  refine ⟨p,q,(le_max_left B 2).trans_lt above,lt,pp,qp,width,prod,?_,?_⟩
  · rw [PrimeFactors.SingleSquareSumModSixteen.square_local pp qp lt.ne po qo]
    cases f <;> simp [PrimeFactors.SingleSquareSumModSixteen.localBit,four,pf]
  · intro _
    rw [PrimeFactors.DyadicSquareDecisionReadout.two_product pp qp lt.ne po qo,res p pu,res q qu]
    cases f <;> decide

/-- A Boolean prediction based only on the product modulo a fixed positive
wheel fails on prime factors of arbitrarily large common bit width, even in
product class one and with the second square answer supplied as true. -/
theorem fixed_reader_fails (M B : ℕ) [NeZero M] (read : ℕ → Bool) :
    ∃ p q : ℕ, B<p ∧ p<q ∧ p.Prime ∧ q.Prime ∧ Nat.log 2 p=Nat.log 2 q ∧
      p*q≡1 [MOD M] ∧ (p*q)%8=1 ∧ IsSquare (2:ZMod (p*q)) ∧
      ¬(read ((p*q)%M)=true ↔ SquareAnswer (p*q)) := by
  have hm := NeZero.pos M
  letI : NeZero (8*M) := ⟨by omega⟩
  have eight : 8∣8*M := dvd_mul_right ..
  have wheel : M∣8*M := dvd_mul_left ..
  obtain ⟨p,q,bp,lt,pp,qp,width,classN,answers⟩ :=
    balanced_answers eight B (!(read (1%M)))
  have one : (p*q)%8=1 := classN.of_dvd eight
  have pub : (p*q)%M=1%M := classN.of_dvd wheel
  refine ⟨p,q,bp,lt,pp,qp,width,pub,one,(answers.2 one).mp rfl,?_⟩
  rw [pub]
  have selected := answers.1
  cases val : read (1%M) <;> simp [val] at selected ⊢ <;> assumption

/-- The same limitation applies directly to deciding whether the strict
circle wedge gains a point at the product. No Jacobi counting identity enters
this transfer from representability. -/
theorem fixed_wedge_reader_fails (M B : ℕ) [NeZero M] (read : ℕ → Bool) :
    ∃ p q : ℕ, B<p ∧ p<q ∧ p.Prime ∧ q.Prime ∧ Nat.log 2 p=Nat.log 2 q ∧
      p*q≡1 [MOD M] ∧ (p*q)%8=1 ∧ IsSquare (2:ZMod (p*q)) ∧
      ¬(read ((p*q)%M)=true ↔
        (DivisorPrefixModFour.wedge (p*q-1)).card < (DivisorPrefixModFour.wedge (p*q)).card) := by
  obtain ⟨p,q,bp,lt,pp,qp,width,wheel,one,two,wrong⟩ := fixed_reader_fails M (max B 2) read
  have po : p≠2 := ((le_max_right B 2).trans_lt bp).ne'
  have qo : q≠2 := ((le_max_right B 2).trans_lt (bp.trans lt)).ne'
  have four : (p*q)%4=1 := by omega
  have geometry := (DivisorPrefixModFour.adjacent_wedge pp qp lt po qo four).symm.trans
    (DivisorPrefixParity.adjacent_eight pp qp lt po qo four)
  refine ⟨p,q,(le_max_left B 2).trans_lt bp,lt,pp,qp,width,wheel,one,two,fun prediction => wrong ?_⟩
  simpa only [SquareAnswer,radicand,if_pos four,Int.cast_neg,Int.cast_one] using prediction.trans geometry

end PrimeFactors.SquareDecisionWheelObstruction
