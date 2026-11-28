import PrimeFactors.RationalPredictionTurns
import PrimeFactors.SquareRootPhasePopulation

/-!
# Predicting the prime ratio with a formula applied to the whole product

An interval lower endpoint may depend on every bit of the product. On a
nondecreasing piece we hold the larger prime fixed. On a nonincreasing
piece we hold the smaller prime fixed. A suffix may choose a separate
formula. Equal encoded partners then have the same suffix.
-/

namespace PrimeFactors.QuotientStripRatioPredictor

open Finset MixedPrefixSample Polynomial RationalPredictionTurns
open scoped Classical
abbrev Pair := ℕ × ℕ
set_option exponentiation.threshold 4096
attribute [local irreducible] primes eligible

def Fits (g : ℕ → ℕ → ℝ) (e : ℕ) (z : Pair) : Prop :=
  let N := z.1*z.2
  let L := g (N%2^e) N
  L≤(z.2:ℝ)/z.1 ∧ (z.2:ℝ)/z.1≤L+1/(2:ℝ)^683

private theorem prime_info {p : ℕ} (hp : p∈primes) : 0<p ∧ p<2^1024 ∧ Odd p := by
  rw [primes,mem_filter,mem_Ico] at hp
  exact ⟨hp.2.pos,hp.1.2.trans_eq (by decide +kernel),
    hp.2.odd_of_ne_two (ne_of_gt ((by decide +kernel : 2<X).trans_le hp.1.1))⟩

private theorem coordinates {p q : ℕ} (mem : (p,q)∈eligible) : p∈primes ∧ q∈primes ∧ p<q := by
  rw [eligible,sample,mem_filter] at mem
  obtain ⟨pm,qm,_⟩ := mem_ordered.mp mem.1
  exact ⟨pm,qm,mem.2⟩

/-- At fixed larger factor, a nondecreasing interval moves in the opposite
direction to the true ratio. The two success points have bounded separation. -/
theorem up_spacing {p s q D H : ℝ} (pp : 0<p) (ps : p≤s) (sq : s≤q) (dp : 0<D)
    (size : p<H*D) (ratio : q/p≤q/s+1/D) : s<p+H := by
  have sp := pp.trans_le ps
  have secant : s/p≤q/p-q/s+1 := by
    have identity : (q/p-q/s+1-s/p)*(p*s)=(s-p)*(q-s) := by
      field_simp [pp.ne',sp.ne']; ring
    have pos : 0≤(q/p-q/s+1-s/p)*(p*s) := identity ▸ mul_nonneg (sub_nonneg.mpr ps) (sub_nonneg.mpr sq)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left pos (mul_pos pp sp))
  have below : s/p≤1+1/D := by linarith only [secant,ratio]
  have upper := (div_le_iff₀ pp).mp below
  have h : p/D<H := (div_lt_iff₀ dp).mpr size
  linarith only [upper,h,show (1+1/D)*p=p+p/D by ring]

theorem down_spacing {p q t D H : ℝ} (pp : 0<p) (dp : 0<D)
    (size : p<H*D) (ratio : t/p≤q/p+1/D) : t<q+H := by
  have upper := (div_le_iff₀ pp).mp ratio
  have h : p/D<H := (div_lt_iff₀ dp).mpr size
  have eqn : (q/p+1/D)*p=q+p/D := by field_simp; ring
  linarith only [upper,h,eqn]

/-- A single monotonicity direction on a domain that may itself depend on
the suffix. Only successful inputs in that domain are counted. -/
def Moves (up : Bool) (g : ℕ→ℕ→ℝ) (S : ℕ→Set ℕ) : Prop :=
  ∀ w, if up then MonotoneOn (g w) (S w) else AntitoneOn (g w) (S w)

private def fixed (up : Bool) (z : Pair) := if up then z.2 else z.1
private def partner (up : Bool) (z : Pair) := if up then z.1 else z.2

private theorem identify {e f : ℕ} (read : e≤f+1) (prec : 341≤f+1)
    (up : Bool) (g : ℕ→ℕ→ℝ) (S : ℕ→Set ℕ) (moves : Moves up g S)
    {x y : Pair} (xe : x∈eligible) (ye : y∈eligible)
    (xs : x.1*x.2∈S ((x.1*x.2)%2^e)) (ys : y.1*y.2∈S ((y.1*y.2)%2^e))
    (xf : Fits g e x) (yf : Fits g e y)
    (fx : fixed up x=fixed up y) (res : partner up x ≡ partner up y [MOD 2^(f+1)]) :
    x=y := by
  have dp : (0:ℝ)<2^683 := by positivity
  have room : (2:ℝ)^1024≤(2:ℝ)^(f+1)*2^683 := by
    rw [←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨p,q⟩ := x
  obtain ⟨s,t⟩ := y
  obtain ⟨pm,qm,pq⟩ := coordinates xe
  obtain ⟨sm,tm,st⟩ := coordinates ye
  change _≤(q:ℝ)/p ∧ (q:ℝ)/p≤_ at xf
  change _≤(t:ℝ)/s ∧ (t:ℝ)/s≤_ at yf
  dsimp only [Fits] at xf yf
  cases up with
  | true =>
    change q=t at fx
    subst t
    change p ≡ s [MOD _] at res
    have w : (p*q)%2^e=(s*q)%2^e := (res.of_dvd (pow_dvd_pow 2 read)).mul_right q
    change p*q∈S ((p*q)%2^e) at xs
    change s*q∈S ((s*q)%2^e) at ys
    rw [←w] at ys yf
    have mono : MonotoneOn (g ((p*q)%2^e)) (S ((p*q)%2^e)) := moves _
    have close {a b : ℕ} (am : a∈primes) (ab : a≤b) (bq : b≤q)
        (gap : (q:ℝ)/a≤q/b+1/(2:ℝ)^683) : b<a+2^(f+1) := by
      obtain ⟨ap,hi,_⟩ := prime_info am
      exact_mod_cast up_spacing (by exact_mod_cast ap : 0<(a:ℝ)) (by exact_mod_cast ab : (a:ℝ)≤b)
        (by exact_mod_cast bq : (b:ℝ)≤q) dp ((show (a:ℝ)<2^1024 by exact_mod_cast hi).trans_le room) gap
    rcases le_total p s with ps|sp
    · have trend := mono xs ys (Nat.mul_le_mul_right q ps)
      exact Prod.ext (le_antisymm ps (res.symm.le_of_lt_add (close pm ps st.le (by linarith only [trend,xf.2,yf.1])))) rfl
    · have trend := mono ys xs (Nat.mul_le_mul_right q sp)
      exact Prod.ext (le_antisymm (res.le_of_lt_add (close sm sp pq.le (by linarith only [trend,yf.2,xf.1]))) sp) rfl
  | false =>
    change p=s at fx
    subst s
    change q ≡ t [MOD _] at res
    have w : (p*q)%2^e=(p*t)%2^e := (res.of_dvd (pow_dvd_pow 2 read)).mul_left p
    change p*q∈S ((p*q)%2^e) at xs
    change p*t∈S ((p*t)%2^e) at ys
    rw [←w] at ys yf
    have anti : AntitoneOn (g ((p*q)%2^e)) (S ((p*q)%2^e)) := moves _
    obtain ⟨pp,hi,_⟩ := prime_info pm
    have close {a b : ℕ} (gap : (b:ℝ)/p≤a/p+1/(2:ℝ)^683) : b<a+2^(f+1) := by
      exact_mod_cast down_spacing (by exact_mod_cast pp : 0<(p:ℝ)) dp
        ((show (p:ℝ)<2^1024 by exact_mod_cast hi).trans_le room) gap
    rcases le_total q t with qt|tq
    · have trend := anti xs ys (Nat.mul_le_mul_left p qt)
      exact Prod.ext rfl (le_antisymm qt (res.symm.le_of_lt_add (close (by linarith only [trend,xf.1,yf.2]))))
    · have trend := anti ys xs (Nat.mul_le_mul_left p tq)
      exact Prod.ext rfl (le_antisymm (res.le_of_lt_add (close (by linarith only [trend,xf.2,yf.1]))) tq)

/-- With fixed direction, suffix branching incurs no additional multiplicative
charge while the word is shorter than the precision-imposed partner code. -/
theorem piece_count {e f : ℕ} (read : e≤f+1) (prec : 341≤f+1) (up : Bool)
    (g : ℕ→ℕ→ℝ) (S : ℕ→Set ℕ) (moves : Moves up g S) (T : Finset Pair)
    (data : ∀ z∈T, z∈eligible ∧ z.1*z.2∈S ((z.1*z.2)%2^e) ∧ Fits g e z) :
    T.card≤primes.card*2^f := by
  classical
  let m := 2^(f+1)
  let code (z : Pair) := (fixed up z,partner up z%m/2)
  have bounds {z : Pair} (mem : z∈T) : fixed up z∈primes ∧ Odd (partner up z) := by
    obtain ⟨pm,qm,_⟩ := coordinates (data z mem).1
    cases up
    · exact ⟨pm,(prime_info qm).2.2⟩
    · exact ⟨qm,(prime_info pm).2.2⟩
  have into (z : Pair) (mem : z∈T) : code z∈primes ×ˢ range (2^f) := by
    refine mem_product.mpr ⟨(bounds mem).1,mem_range.mpr ?_⟩
    exact (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr
      ((Nat.mod_lt _ (show 0<m by dsimp [m]; positivity)).trans_eq (pow_succ 2 f))
  have even : 2∣m := dvd_pow_self 2 (Nat.succ_ne_zero f)
  have inj : Set.InjOn code (T:Set Pair) := by
    intro x xm y ym eqn
    have halves : partner up x%m/2=partner up y%m/2 := congrArg Prod.snd eqn
    have hx := (Nat.mod_mod_of_dvd (partner up x) even).trans (Nat.odd_iff.mp (bounds xm).2)
    have hy := (Nat.mod_mod_of_dvd (partner up y) even).trans (Nat.odd_iff.mp (bounds ym).2)
    apply identify read prec up g S moves (data _ xm).1 (data _ ym).1 (data _ xm).2.1
      (data _ ym).2.1 (data _ xm).2.2 (data _ ym).2.2 (congrArg Prod.fst eqn)
    change partner up x%m=partner up y%m
    omega
  simpa only [card_product,card_range] using card_le_card_of_injOn code into inj

/-- Each suffix may choose its own direction on this piece. Splitting the
successful inputs by direction costs a factor of at most two. -/
theorem mixed_piece_count {e f : ℕ} (read : e≤f+1) (prec : 341≤f+1)
    (g : ℕ→ℕ→ℝ) (S : ℕ→Set ℕ)
    (turn : ∀ w, MonotoneOn (g w) (S w) ∨ AntitoneOn (g w) (S w)) (T : Finset Pair)
    (data : ∀ z∈T, z∈eligible ∧ z.1*z.2∈S ((z.1*z.2)%2^e) ∧ Fits g e z) :
    T.card≤2*(primes.card*2^f) := by
  classical
  let dir (w : ℕ) : Bool := decide (MonotoneOn (g w) (S w))
  let domain (b : Bool) (w : ℕ) : Set ℕ := if b=dir w then S w else ∅
  let part (b : Bool) := T.filter fun z => b=dir ((z.1*z.2)%2^e)
  have mono (b : Bool) : Moves b g (domain b) := by
    intro w
    by_cases same : b=dir w
    · simp only [domain,if_pos same]
      cases b with
      | true => exact of_decide_eq_true same.symm
      | false => exact (turn w).resolve_left (of_decide_eq_false same.symm)
    · simp only [domain,if_neg same]
      cases b <;> intro x hx <;> exact False.elim hx
  have size (b : Bool) : (part b).card≤primes.card*2^f := by
    apply piece_count read prec b g (domain b) (mono b)
    intro z hz
    obtain ⟨zt,same⟩ := mem_filter.mp hz
    obtain ⟨ze,zs,zf⟩ := data z zt
    exact ⟨ze,by simpa only [domain,if_pos same] using zs,zf⟩
  have cover : T⊆part true∪part false := by
    intro z hz
    cases h : dir ((z.1*z.2)%2^e)
    · exact mem_union_right _ (mem_filter.mpr ⟨hz,h.symm⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,h.symm⟩)
  have bound := (card_le_card cover).trans (card_union_le ..)
  have left := size true
  have right := size false
  omega

noncomputable def rationalHits (e : ℕ) (A B : ℕ→ℝ[X]) : Finset Pair := by
  classical
  exact eligible.filter fun z =>
    let n := z.1*z.2
    (B (n%2^e)).eval (n:ℝ)≠0 ∧ Fits (fun w n => ratio (A w) (B w) n) e z

/-- A suffix-indexed table of rational functions may evaluate the selected
function on the entire exact product. Poles count as misses. -/
theorem rational_count {e f d : ℕ} (read : e≤f+1) (prec : 341≤f+1) (A B : ℕ→ℝ[X])
    (degrees : ∀ w, (A w).natDegree≤d ∧ (B w).natDegree≤d) :
    (rationalHits e A B).card≤(6*d+1)*(2*(primes.card*2^f)) := by
  classical
  let g (w n : ℕ) := ratio (A w) (B w) n
  let domain (i w : ℕ) := piece (A w) (B w) i
  let T (i : ℕ) := (rationalHits e A B).filter fun z => z.1*z.2∈domain i ((z.1*z.2)%2^e)
  let I := range (6*d+1)
  have cover : rationalHits e A B⊆I.biUnion T := by
    intro z hz
    have ok := (mem_filter.mp hz).2.1
    let n := z.1*z.2
    let w := n%2^e
    obtain ⟨i,inside,selected⟩ := covers (A w) (B w) n ok
    have idx := (mem_range.mp inside).trans_le (budget_le (degrees w).1 (degrees w).2)
    exact mem_biUnion.mpr ⟨i,mem_range.mpr idx,mem_filter.mpr ⟨hz,selected⟩⟩
  have size (i : ℕ) : (T i).card≤2*(primes.card*2^f) := by
    apply mixed_piece_count read prec g (domain i) (fun w => ratio_on (A w) (B w) i)
    intro z hz
    obtain ⟨hit,mem⟩ := mem_filter.mp hz
    obtain ⟨eligiblePair,_,ok⟩ := mem_filter.mp hit
    exact ⟨eligiblePair,mem,ok⟩
  have count := (card_le_card cover).trans (card_biUnion_le_card_mul I T _ (fun i _ => size i))
  simpa only [I,card_range] using count

private theorem normalization : 2^1007*primes.card<eligible.card := by
  have bound : 41056*2^1007≤MixedPrefixSample.X := by decide +kernel
  have step := (Nat.mul_le_mul_right primes.card bound).trans_lt SquareRootPhasePopulation.marginal
  exact Nat.lt_of_mul_lt_mul_left (a:=41056) (by simpa only [Nat.mul_assoc] using step)

/-- The degree limit applies independently to every numerator and denominator.
There is no bound on the real coefficients. -/
theorem degree_28 {e f h : ℕ} (read : e≤f+1) (prec : 341≤f+1) (balance : h+32+f=1007)
    (A B : ℕ→ℝ[X]) (degrees : ∀ w, (A w).natDegree≤2^28 ∧ (B w).natDegree≤2^28) :
    2^h*(rationalHits e A B).card<eligible.card := by
  have count := rational_count read prec A B degrees
  have pieces : (6*2^28+1)*2≤2^32 := by decide +kernel
  calc 2^h*(rationalHits e A B).card ≤ 2^h*((6*2^28+1)*(2*(primes.card*2^f))) :=
         Nat.mul_le_mul_left _ count
       _ = 2^h*(((6*2^28+1)*2)*(primes.card*2^f)) := by ring
       _ ≤ 2^h*(2^32*(primes.card*2^f)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ pieces)
       _ = 2^(h+32+f)*primes.card := by rw [pow_add,pow_add]; ring
       _ < eligible.card := balance ▸ normalization

theorem suffix_341_degree_28 {e : ℕ} (read : e≤341) (A B : ℕ→ℝ[X])
    (degrees : ∀ w, (A w).natDegree≤2^28 ∧ (B w).natDegree≤2^28) :
    2^635*(rationalHits e A B).card<eligible.card :=
  degree_28 (f:=340) read (by decide) (by decide) A B degrees

theorem suffix_512_degree_28 {e : ℕ} (read : e≤512) (A B : ℕ→ℝ[X])
    (degrees : ∀ w, (A w).natDegree≤2^28 ∧ (B w).natDegree≤2^28) :
    2^464*(rationalHits e A B).card<eligible.card :=
  degree_28 (f:=511) read (by decide) (by decide) A B degrees

end PrimeFactors.QuotientStripRatioPredictor
