import PrimeFactors.SquareRootPhasePopulation
import PrimeFactors.FactorLaneAdvice

/-!
# Predicting the factor ratio from a product suffix

The population consists of sorted distinct 1,024-bit primes with a 2,048-bit
product. A predictor maps the lowest `e` bits of that product to the lower
endpoint of a closed interval of width `2⁻⁶⁸³`. Success means the true ratio
of larger to smaller factor lies in that interval.
-/

namespace PrimeFactors.QuotientStripLowWordAdvice

open Finset MixedPrefixSample
open scoped Classical

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
attribute [local irreducible] primes eligible

/-- A lower ratio endpoint is selected solely from the public product suffix. -/
noncomputable def hits (e : ℕ) (lower : ℕ → ℝ) : Finset (ℕ×ℕ) :=
  eligible.filter fun z =>
    let l := lower ((z.1*z.2)%2^e)
    l≤(z.2:ℝ)/z.1 ∧ (z.2:ℝ)/z.1≤l+1/(2:ℝ)^683

private theorem ratio_gap {p q s D : ℕ} {l : ℝ} (pp : 0<p) (dp : 0<D)
    (lo : l≤(s:ℝ)/p) (hi : (q:ℝ)/p≤l+1/(D:ℝ)) : q*D≤s*D+p := by
  have pp' : 0<(p:ℝ) := by exact_mod_cast pp
  have dp' : 0<(D:ℝ) := by exact_mod_cast dp
  have left := (le_div_iff₀ pp').mp lo
  have right := (div_le_iff₀ pp').mp hi
  have diff : (q:ℝ)-s≤p/D := by
    calc (q:ℝ)-s ≤ (l+1/(D:ℝ))*p-l*p := sub_le_sub right left
         _ = p/D := by ring
  have mult := (le_div_iff₀ dp').mp diff
  exact_mod_cast (show (q:ℝ)*D≤s*D+p by linarith only [mult])

/-- Two partners of a fixed first coordinate fitting the same interval differ
by less than `B` whenever `p < B*D` and the interval has width `1/D`. -/
theorem partner_lt_add {p q s B D : ℕ} {l : ℝ} (pp : 0<p) (dp : 0<D) (small : p<B*D)
    (lo : l≤(s:ℝ)/p) (hi : (q:ℝ)/p≤l+1/(D:ℝ)) : q<s+B := by
  have d := ratio_gap pp dp lo hi
  apply lt_of_not_ge
  intro far
  have mult := Nat.mul_le_mul_right D far
  rw [Nat.add_mul] at mult
  omega

/-- At a fixed first factor, product suffix and predicted interval, the
actual number of partners is bounded with the floor and endpoint included. -/
theorem one_residue {p M D n : ℕ} {l : ℝ} (pp : 0<p) (mp : 0<M) (dp : 0<D)
    (co : M.Coprime p) (Q : Finset ℕ)
    (ok : ∀ q∈Q, p*q%M=n ∧ l≤(q:ℝ)/p ∧ (q:ℝ)/p≤l+1/(D:ℝ)) :
    Q.card≤p/(D*M)+1 := by
  rcases Q.eq_empty_or_nonempty with h|ne
  · simp [h]
  let s := Q.min' ne
  have hs : s∈Q := Q.min'_mem ne
  apply FactorLaneAdvice.interval_residue_card (start:=s) (R:=M) (a:=s) mp
  intro q hq
  obtain ⟨word,_,upper⟩ := ok q hq
  obtain ⟨seed,low,_⟩ := ok s hs
  have delta := ratio_gap pp dp low upper
  have same : p*q ≡ p*s [MOD M] := word.trans seed.symm
  refine ⟨Q.min'_le q hq,?_,Nat.ModEq.cancel_left_of_coprime co same⟩
  by_contra! big
  have too := Nat.mul_le_mul_right D big
  have last := Nat.lt_div_mul_add (a:=p) (Nat.mul_pos dp mp)
  nlinarith only [delta,too,last]

/-- Odd multiplication permutes the dyadic suffixes. -/
theorem same_suffix_iff {p q t e : ℕ} (odd : Odd p) :
    (p*q)%2^e=(p*t)%2^e ↔ q%2^e=t%2^e :=
  ⟨Nat.ModEq.cancel_left_of_coprime (odd.coprime_two_left.pow_left e),fun h =>
    Nat.ModEq.mul_left p h⟩

private theorem mem_hits {e p q : ℕ} {lower : ℕ→ℝ} (mem : (p,q)∈hits e lower) :
    p∈primes ∧ 0<p ∧ p<2^1024 ∧ Odd q ∧
    lower ((p*q)%2^e)≤(q:ℝ)/p ∧ (q:ℝ)/p≤lower ((p*q)%2^e)+1/(2:ℝ)^683 := by
  obtain ⟨eligiblePair,ratio⟩ := Finset.mem_filter.mp mem
  rw [eligible,sample,mem_filter] at eligiblePair
  obtain ⟨pm,qm,_⟩ := mem_ordered.mp eligiblePair.1
  have pp := pm
  have qp := qm
  rw [primes] at pp qp
  obtain ⟨pg,primeP⟩ := mem_filter.mp pp
  obtain ⟨qg,primeQ⟩ := mem_filter.mp qp
  have upper := (mem_Ico.mp pg).2
  have lowerQ := (mem_Ico.mp qg).1
  have odd := primeQ.odd_of_ne_two (ne_of_gt ((by decide +kernel : 2<X).trans_le lowerQ))
  exact ⟨pm,primeP.pos,upper.trans_eq (by decide +kernel),odd,ratio⟩

attribute [local irreducible] hits

/-- A partner's larger residue identifies it if its interval width times
the first factor is strictly smaller than that residue's modulus. -/
private theorem count_on (S : Finset (ℕ×ℕ)) (P : Finset ℕ) (lower : ℕ→ℝ)
    {D B e f : ℕ} (dp : 0<D) (read : e≤f+1) (fits : B≤2^(f+1))
    (data : ∀ p q : ℕ, (p,q)∈S → p∈P ∧ 0<p ∧ p<B*D ∧ Odd q ∧
      lower (p*q%2^e)≤(q:ℝ)/p ∧ (q:ℝ)/p≤lower (p*q%2^e)+1/(D:ℝ)) :
    S.card≤P.card*2^f := by
  classical
  let m := 2^(f+1)
  let code (z : ℕ×ℕ) := (z.1, z.2%m/2)
  have size : m=2^f*2 := pow_succ 2 f
  have even : 2∣m := dvd_pow_self 2 (Nat.succ_ne_zero f)
  have upper {p q : ℕ} (ok : (p,q)∈S) : code (p,q)∈P ×ˢ range (2^f) := by
    refine mem_product.mpr ⟨(data p q ok).1,mem_range.mpr ?_⟩
    change q%m/2<2^f
    exact (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr ((Nat.mod_lt q (by dsimp [m]; positivity)).trans_eq size)
  have inject : Set.InjOn code (S : Set (ℕ×ℕ)) := by
    rintro ⟨p,q⟩ hq ⟨s,t⟩ ht eq
    have ps : p=s := congrArg Prod.fst eq
    subst s
    obtain ⟨_,pp,pcap,qo,ql,qh⟩ := data p q hq
    obtain ⟨_,_,_,to',tl,th⟩ := data p t ht
    have halves : q%m/2=t%m/2 := congrArg Prod.snd eq
    have parityQ := (Nat.mod_mod_of_dvd q even).trans (Nat.odd_iff.mp qo)
    have parityT := (Nat.mod_mod_of_dvd t even).trans (Nat.odd_iff.mp to')
    have same : q ≡ t [MOD m] := by change q%m=t%m; omega
    have low : p*q%2^e=p*t%2^e := (same.of_dvd (pow_dvd_pow 2 read)).mul_left p
    rw [low] at ql qh
    have short {u v : ℕ} (l : lower (p*t%2^e)≤(v:ℝ)/p)
        (h : (u:ℝ)/p≤lower (p*t%2^e)+1/(D:ℝ)) : u<v+m := by
      exact (partner_lt_add pp dp pcap l h).trans_le (Nat.add_le_add_left fits v)
    exact Prod.ext rfl (le_antisymm (same.le_of_lt_add (short tl qh))
      (same.symm.le_of_lt_add (short ql th)))
  have cap := card_le_card_of_injOn code (fun ⟨_,_⟩ h => upper h) inject
  simpa only [card_product,card_range] using cap

/-- At most `2^f` partners per smaller prime suffice across all suffixes. -/
theorem suffix_count (lower : ℕ→ℝ) {e f : ℕ} (read : e≤f+1) (precision : 341≤f+1) :
    (hits e lower).card≤primes.card*2^f := by
  apply count_on (D:=2^683) (B:=2^341) (e:=e) _ _ lower (by positivity) read
    (Nat.pow_le_pow_right (by decide) precision)
  intro p q ok
  obtain ⟨mp,pp,upper,odd,lo,hi⟩ := mem_hits ok
  refine ⟨mp,pp,upper.trans_eq (by decide +kernel),odd,lo,?_⟩
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using hi

/-- Any additional index, even one chosen separately on every actual input,
can select between a finite menu of suffix predictors. -/
theorem menu_count {ι : Type*} [DecidableEq ι] (I : Finset ι) (lower : ι→ℕ→ℝ) {e f : ℕ}
    (read : e≤f+1) (precision : 341≤f+1) :
    (I.biUnion (fun i => hits e (lower i))).card≤I.card*(primes.card*2^f) :=
  card_biUnion_le_card_mul _ _ _ (fun i _ => suffix_count (lower i) read precision)

/-- Full finite-population bound before rounding the power of two down. -/
theorem fraction {e f : ℕ} (lower : ℕ→ℝ) (read : e≤f+1) (precision : 341≤f+1) :
    X*(hits e lower).card<(41056*2^f)*eligible.card := by
  calc _ ≤ X*(primes.card*2^f) := Nat.mul_le_mul_left _ (suffix_count lower read precision)
       _ = (X*primes.card)*2^f := (Nat.mul_assoc ..).symm
       _ < (41056*eligible.card)*2^f :=
         Nat.mul_lt_mul_of_pos_right SquareRootPhasePopulation.marginal (by positivity)
       _ = _ := by ac_rfl

private theorem price : 2^1007*primes.card < eligible.card := by
  have margin : 41056*2^1007≤X := by decide +kernel
  have mult := (Nat.mul_le_mul_right primes.card margin).trans_lt SquareRootPhasePopulation.marginal
  exact Nat.lt_of_mul_lt_mul_left (a:=41056) (by simpa only [Nat.mul_assoc] using mult)

private theorem arithmetic {H P E d t : ℕ} (cnt : H≤P*2^t) (cost : 2^1007*P<E)
    (ex : d+t=1007) : 2^d*H<E := by
  calc 2^d*H ≤ 2^d*(P*2^t) := Nat.mul_le_mul_left _ cnt
       _ = (2^d*2^t)*P := by ac_rfl
       _ = 2^1007*P := by rw [←pow_add,ex]
       _ < E := cost

theorem low_341 (lower : ℕ→ℝ) {e : ℕ} (depth : e≤341) :
    2^667*(hits e lower).card<eligible.card :=
  arithmetic (suffix_count (f:=340) lower depth (by decide)) price (by decide)

theorem low_512 (lower : ℕ→ℝ) {e : ℕ} (depth : e≤512) :
    2^496*(hits e lower).card<eligible.card :=
  arithmetic (suffix_count (f:=511) lower depth (by decide)) price (by decide)

end PrimeFactors.QuotientStripLowWordAdvice
