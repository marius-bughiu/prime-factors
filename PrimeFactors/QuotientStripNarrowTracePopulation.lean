import PrimeFactors.QuotientStripLowWordAdvice
import PrimeFactors.QuotientStripPellWidth

/-!
# Prime pairs admitting a single integer trace on a supplied ratio interval

The population consists of two distinct sorted 1,024-bit primes whose product
has 2,048 bits. Allow each true pair its own real ratio interval and its own
nonnegative, nonzero integer weights. If the rounded trace interval has at
most one integer, the denominator and signed approximation error of the chosen
weights are small. For each denominator and error, the congruence fixes at
most one partner per smaller prime. Summing these counts bounds the fraction
of the entire eligible population.
-/

namespace PrimeFactors.QuotientStripNarrowTracePopulation
open Finset MixedPrefixSample
open scoped Classical
set_option exponentiation.threshold 4096
attribute [local irreducible] primes eligible

private theorem pair_info {p q : ℕ} (hpq : (p,q)∈eligible) :
    p∈primes ∧ p.Prime ∧ X≤p ∧ p<q ∧ q<2*p := by
  rw [eligible,sample,mem_filter] at hpq
  obtain ⟨pm,qm,_,_,_⟩ := mem_ordered.mp hpq.1
  have pp := pm
  rw [primes,mem_filter,mem_Ico] at pp qm
  exact ⟨pm,pp.2,pp.1.1,hpq.2,by omega⟩

noncomputable def fiber (b : ℕ) (d : ℤ) := eligible.filter fun z =>
  (b:ℤ)*z.2 ≡ d [ZMOD (z.1:ℤ)]

private theorem partner_unique {p q r b : ℕ} {d : ℤ} (pp : p.Prime) (bp : 0<b) (small : b<p)
    (pq : p<q) (qr : q<2*p) (pr : p<r) (rr : r<2*p)
    (qm : (b:ℤ)*q ≡ d [ZMOD (p:ℤ)]) (rm : (b:ℤ)*r ≡ d [ZMOD (p:ℤ)]) : q=r := by
  have cop := pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt bp small)
  have intcop : Int.gcd (p:ℤ) (b:ℤ)=1 := cop
  have eqn := qm.trans rm.symm
  have sm : (q:ℤ) ≡ (r:ℤ) [ZMOD (p:ℤ)] := by
    simpa only [intcop,Nat.cast_one,Int.ediv_one] using
      Int.ModEq.cancel_left_div_gcd (by exact_mod_cast pp.pos) eqn
  have nsm := Int.natCast_modEq_iff.mp sm
  exact le_antisymm (nsm.le_of_lt_add (by omega)) (nsm.symm.le_of_lt_add (by omega))

private theorem fiber_mem {b p q : ℕ} {d : ℤ} (hm : (p,q)∈fiber b d) :
    (p,q)∈eligible ∧ (b:ℤ)*q ≡ d [ZMOD (p:ℤ)] := Finset.mem_filter.mp hm

private theorem inject_fibers (S : Finset (ℕ×ℕ)) (P : Finset ℕ) (b : ℕ) (d : ℤ) (bp : 0<b)
    (data : ∀ p q : ℕ, (p,q)∈S → p∈P ∧ p.Prime ∧ b<p ∧ p<q ∧ q<2*p ∧ (b:ℤ)*q ≡ d [ZMOD (p:ℤ)]) :
    S.card≤P.card := by
  apply Finset.card_le_card_of_injOn (s:=S) (t:=P) Prod.fst
  · rintro ⟨p,q⟩ pm
    exact (data _ _ pm).1
  · rintro ⟨p,q⟩ qm ⟨s,r⟩ rm eq
    change p=s at eq
    subst s
    obtain ⟨_,pp,bp',pq,qr,qmod⟩ := data _ _ qm
    obtain ⟨_,_,_,pr,rr,rmod⟩ := data _ _ rm
    exact Prod.ext rfl (partner_unique pp bp bp' pq qr pr rr qmod rmod)

theorem fiber_card {b : ℕ} (bp : 0<b) (bs : b<X) (d : ℤ) :
    (fiber b d).card≤primes.card := by
  apply inject_fibers _ _ b d bp
  intro p q pm
  obtain ⟨e,mod⟩ := fiber_mem pm
  obtain ⟨pIn,pp,xp,pq,small⟩ := pair_info e
  exact ⟨pIn,pp,bs.trans_le xp,pq,small,mod⟩

noncomputable def admissible (B D : ℕ) := eligible.filter fun z =>
  ∃ b : ℕ, 0<b ∧ b≤B ∧ ∃ d : ℤ, -(D:ℤ)≤d ∧ d≤D ∧ (b:ℤ)*z.2 ≡ d [ZMOD (z.1:ℤ)]

theorem count (B D : ℕ) (small : B<X) :
    (admissible B D).card≤B*((2*D+1)*primes.card) := by
  classical
  let I := Icc 1 B
  let J := Icc (-(D:ℤ)) D
  let G (b : ℕ) := J.biUnion fun d => fiber b d
  have cover : admissible B D⊆I.biUnion G := by
    intro z hz
    obtain ⟨e,b,bp,bb,d,dl,dh,mod⟩ := mem_filter.mp hz
    exact mem_biUnion.mpr ⟨b,mem_Icc.mpr ⟨bp,bb⟩,
      mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨dl,dh⟩, mem_filter.mpr ⟨e,mod⟩⟩⟩
  have each (b : ℕ) (hb : b∈I) : (G b).card≤J.card*primes.card :=
    card_biUnion_le_card_mul J _ _ fun d _ => fiber_card (mem_Icc.mp hb).1 ((mem_Icc.mp hb).2.trans_lt small) d
  have ir : I.card=B := by simp [I,Nat.card_Icc]
  have jr : J.card=2*D+1 := by simp [J,Int.card_Icc]; omega
  simpa only [ir,jr] using (card_le_card cover).trans (card_biUnion_le_card_mul I G _ each)
open QuotientStripTraceWidth

/-- Any choice, including one made with the true prime pair in hand, of
an interval covering the hidden ratio and of one nonzero integer trace.
The interval is allowed to be wider than the requested minimum. -/
def Fits (Q : ℕ) (p q : ℕ) : Prop :=
  ∃ (lo hi : ℝ) (a b : ℕ), 1≤lo ∧ hi≤2 ∧ 1/(Q:ℝ)≤hi-lo ∧
    lo≤(q:ℝ)/p ∧ (q:ℝ)/p≤hi ∧ 0<a+b ∧
    upperTrace (Real.sqrt ((p:ℝ)*q)) lo hi a b≤lowerTrace (Real.sqrt ((p:ℝ)*q)) lo hi a b

noncomputable def successes (Q : ℕ) := eligible.filter fun z => Fits Q z.1 z.2

private theorem transfer {p q K lo hi Q X B : ℝ} {a b : ℕ} (xp : 0<X) (xcap : X≤p)
    (pk : p≤K) (qp : 0<Q) (work : 72*Q≤X) (height : 512*Q^2≤B*X)
    (one : 1≤lo) (two : hi≤2) (size : 1/Q≤hi-lo) (left : lo≤q/p) (right : q/p≤hi)
    (weights : 0<a+b) (single : upperTrace K lo hi a b≤lowerTrace K lo hi a b) :
    0<b ∧ (b:ℝ)<B ∧ |(b:ℝ)*q-a*p|<528*Q := by
  let δ := hi-lo
  let θ := Real.sqrt (lo*hi)
  let ρ := q/p
  have pp := xp.trans_le xcap
  have kp := pp.trans_le pk
  have dp : 0<δ := (one_div_pos.mpr qp).trans_le size
  have order := left.trans right
  have wk : 72*Q≤K := work.trans (xcap.trans pk)
  have qδ : 1≤δ*Q := (div_le_iff₀ qp).mp size
  have kd : 72≤K*δ := by nlinarith only [mul_le_mul_of_nonneg_right wk dp.le,qδ]
  obtain ⟨hb,he⟩ := QuotientStripPellWidth.one_trace kp one order two kd single
  change (b:ℝ)*K*δ^2<512 at hb
  change K*δ*|(a:ℝ)-θ*b|<16 at he
  have bp : 0<b := by
    by_contra! neg
    have zero : b=0 := by omega
    have pos : (1:ℝ)≤a := by exact_mod_cast (show 1≤a by omega)
    simp only [zero,Nat.cast_zero,mul_zero,sub_zero,abs_of_nonneg (Nat.cast_nonneg a : 0≤(a:ℝ))] at he
    nlinarith only [he,kd,mul_le_mul_of_nonneg_left pos (mul_nonneg kp.le dp.le)]
  have bn : 0≤(b:ℝ) := by positivity
  have small : (b:ℝ)<B := by
    have full := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) qδ 2
    have bx := mul_le_mul_of_nonneg_left (xcap.trans pk) bn
    have scaled := mul_le_mul_of_nonneg_left full (mul_nonneg bn kp.le)
    have extra := mul_lt_mul_of_pos_right hb (sq_pos_of_pos qp)
    apply lt_of_mul_lt_mul_right (a:=X) _ xp.le
    nlinarith only [bx,scaled,extra,height]
  have lower : lo≤θ := (Real.le_sqrt (by linarith) (by exact mul_nonneg (by linarith) (by linarith))).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left order (show 0≤lo by linarith)])
  have upper : θ≤hi := Real.sqrt_le_iff.mpr ⟨by linarith,by
    nlinarith only [mul_le_mul_of_nonneg_right order (show 0≤hi by linarith)]⟩
  have apart : |θ-ρ|≤δ := abs_le.mpr ⟨by dsimp [ρ,δ]; linarith,by dsimp [ρ,δ]; linarith⟩
  have dist : |(a:ℝ)-b*ρ|≤|(a:ℝ)-θ*b|+δ*b := calc
    _ = |((a:ℝ)-θ*b)+(θ-ρ)*b| := by congr 1; ring
    _ ≤ _ := abs_add_le ..
    _ ≤ _ := by rw [abs_mul,abs_of_nonneg bn]; exact add_le_add_left (mul_le_mul_of_nonneg_right apart bn) _
  have fromRatio : |(b:ℝ)*q-a*p|=p*|(a:ℝ)-b*ρ| := by
    have same : (b:ℝ)*q-a*p= -(p*((a:ℝ)-b*ρ)) := by dsimp [ρ]; field_simp
    rw [same,abs_neg,abs_mul,abs_of_pos pp]
  have nonneg := add_nonneg (abs_nonneg ((a:ℝ)-θ*b)) (mul_nonneg dp.le bn)
  have lift := mul_le_mul pk dist (abs_nonneg _) kp.le
  have den := mul_le_mul_of_nonneg_left qδ (mul_nonneg kp.le nonneg)
  have price : K*δ*(|(a:ℝ)-θ*b|+δ*b)<528 := by nlinarith only [hb,he]
  refine ⟨bp,small,?_⟩
  rw [fromRatio]
  nlinarith only [lift,den,mul_lt_mul_of_pos_right price qp]

/-- The chosen trace weights for an actual eligible prime pair obey both a
denominator cap and an absolute error bound against the hidden ratio. -/
theorem actual_height_error {Q B p q a b : ℕ} {lo hi : ℝ} (member : (p,q)∈eligible)
    (qp : 0<Q) (room : 72*Q≤X) (height : 512*Q^2≤B*X)
    (one : 1≤lo) (two : hi≤2) (size : 1/(Q:ℝ)≤hi-lo)
    (left : lo≤(q:ℝ)/p) (right : (q:ℝ)/p≤hi) (weights : 0<a+b)
    (single : upperTrace (Real.sqrt ((p:ℝ)*q)) lo hi a b≤lowerTrace (Real.sqrt ((p:ℝ)*q)) lo hi a b) :
    0<b ∧ b<B ∧ |(b:ℤ)*q-a*p|<(528*Q:ℕ) := by
  obtain ⟨_,_,xp,pq,_⟩ := pair_info member
  have pcap : (p:ℝ)≤Real.sqrt ((p:ℝ)*q) := Real.le_sqrt_of_sq_le (by
    have le : (p:ℝ)≤q := by exact_mod_cast pq.le
    nlinarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg p)])
  have positive : 0<X := by dsimp [X]; positivity
  obtain ⟨bp,small,bound⟩ := transfer (X:=(X:ℝ)) (Q:=(Q:ℝ)) (B:=(B:ℝ))
    (by exact_mod_cast positive) (by exact_mod_cast xp) pcap (by exact_mod_cast qp)
    (by exact_mod_cast room) (by exact_mod_cast height) one two size left right weights single
  exact ⟨bp,by exact_mod_cast small,by exact_mod_cast bound⟩

/-- The divisor class attached to any successful eligible pair uses only
the public budgets and the signed linear error. -/
theorem cover (Q B : ℕ) (qp : 0<Q) (room : 72*Q≤X) (height : 512*Q^2≤B*X) :
    successes Q⊆admissible B (528*Q) := by
  rintro ⟨p,q⟩ hm
  obtain ⟨eligible',lo,hi,a,b,one,two,size,left,right,weights,single⟩ := mem_filter.mp hm
  obtain ⟨bp,small,bound⟩ := actual_height_error eligible' qp room height one two size left right weights single
  let d : ℤ := (b:ℤ)*q-a*p
  have cap : |d|≤(528*Q:ℕ) := bound.le
  have same : (b:ℤ)*q ≡ d [ZMOD (p:ℤ)] := Int.modEq_iff_dvd.mpr ⟨-(a:ℤ),by dsimp [d]; ring⟩
  exact mem_filter.mpr ⟨eligible',b,bp,small.le,d,(abs_le.mp cap).1,(abs_le.mp cap).2,same⟩

open private PrimeFactors.QuotientStripLowWordAdvice.price from PrimeFactors.QuotientStripLowWordAdvice

theorem fraction (Q B R : ℕ) (qp : 0<Q) (room : 72*Q≤X) (height : 512*Q^2≤B*X)
    (small : B<X) (budget : R*(B*(2*(528*Q)+1))≤2^1007) :
    R*(successes Q).card<eligible.card := by
  have price := PrimeFactors.QuotientStripLowWordAdvice.price
  have cov := (card_le_card (cover Q B qp room height)).trans (count B _ small)
  calc R*(successes Q).card ≤ R*(B*((2*(528*Q)+1)*primes.card)) := Nat.mul_le_mul_left _ cov
       _ = (R*(B*(2*(528*Q)+1)))*primes.card := by ring
       _ ≤ 2^1007*primes.card := Nat.mul_le_mul_right _ budget
       _ < eligible.card := price

/-- Across every eligible actual prime pair, even oracle choices can achieve
one integer trace on a width-2^-650 interval on less than a 2^-60 fraction. -/
theorem at_650 : 2^60*(successes (2^650)).card<eligible.card := by
  apply fraction _ (2^286) <;> decide +kernel

theorem at_669 : 2^3*(successes (2^669)).card<eligible.card := by
  apply fraction _ (2^324) <;> decide +kernel

end PrimeFactors.QuotientStripNarrowTracePopulation
