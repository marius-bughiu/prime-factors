import PrimeFactors.FixedRatioPublicEdgeContract
import PrimeFactors.FixedRatioFamilySieve
import PrimeFactors.FixedRatioPublicEdgeBounds

/-!
# Frequency of correct ordered outputs in the public 3:2 window

The event allows the public label to lie outside the original row. Exact
agreement of the two natural quotients with the smaller and larger primes
forces the label to be the genuine sum. This limits the larger prime to the
last 13 · 2^497 positions below its upper bit bound. At each such prime, the
two public product cutoffs give a short interval for the smaller partner.
-/

namespace PrimeFactors.FixedRatioPublicEdge
open Finset QuotientStripFixedRationalPrimeBand MixedPrefixSample
open scoped Classical
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
attribute [local irreducible] eligible primes sample ordered

/-- Success means exact agreement with both ordered primes, including when the
public candidate lies outside the original trace row. No square check is assumed. -/
def Correct (p q : ℕ) : Prop :=
  let z := forcedLabel (p*q)
  let d := (z^2-24*(p*q)).sqrt
  ((z+d)/6,(z-d)/4)=(p,q)

private theorem sum_le {p q : ℕ} (hit : Correct p q) : 3*p+2*q≤forcedLabel (p*q) := by
  let z := forcedLabel (p*q)
  let d := (z^2-24*(p*q)).sqrt
  have le : d≤z := (Nat.sqrt_le_sqrt (Nat.sub_le (z^2) (24*(p*q)))).trans_eq (Nat.sqrt_eq' _)
  change ((z+d)/6,(z-d)/4)=(p,q) at hit
  obtain ⟨hp,hq⟩ := Prod.mk.inj hit
  change 3*p+2*q≤z
  omega

private noncomputable abbrev minP : ℝ := U/(lower+delta)
private abbrev H : ℕ := 13*2^497

private theorem minp {p q : ℕ} (qu : q<U) (edge : Edge (p*q)) : minP≤p := by
  have er : (U:ℝ)^2≤(lower+delta)*((p:ℝ)*q) := by simpa only [Edge,Nat.cast_mul] using edge
  have ep : 0<lower+delta := by norm_num [lower,delta,radius]
  have lim : (q:ℝ)≤U := by exact_mod_cast qu.le
  apply (div_le_iff₀ ep).mpr
  apply (mul_le_mul_iff_of_pos_left (by norm_num [U] : 0<(U:ℝ))).mp
  nlinarith only [er,mul_le_mul_of_nonneg_left lim (mul_nonneg ep.le (Nat.cast_nonneg p))]

/-- Even when division is allowed to truncate, a correct ordered output
requires the forced label to equal the genuine sum. -/
theorem true_sum_of_correct {p q : ℕ} (qu : q<U) (edge : Edge (p*q))
    (hit : Correct p q) : 3*p+2*q=forcedLabel (p*q) := by
  apply le_antisymm (sum_le hit)
  have pl := minp qu edge
  have pos : (2:ℝ)*U<3*p := (by norm_num [minP,U,lower,delta,radius] : (2:ℝ)*U<3*minP).trans_le
    (mul_le_mul_of_nonneg_left pl (by norm_num))
  have lim : (q:ℝ)<U := by exact_mod_cast qu
  have area := mul_pos (sub_pos.mpr lim) (sub_pos.mpr pos)
  have dlo : 3*(p*q)/U*U≤3*(p*q) := Nat.div_mul_le_self _ _
  have frank : (2*U+3*(p*q)/U)*U<(3*p+2*q)*U := by
    have h : ((2*U+3*(p*q)/U)*U:ℕ) < 2*U^2+3*(p*q)+1 := by
      nlinarith only [dlo]
    have h2 : 2*U^2+3*(p*q)<(3*p+2*q)*U := by
      exact_mod_cast (show 2*(U:ℝ)^2+3*((p:ℝ)*q)<(3*p+2*q)*U by nlinarith only [area])
    omega
  have start := Nat.lt_of_mul_lt_mul_right frank
  unfold forcedLabel
  omega

/-- Global bound for the upper endpoint deficit when the split is correct. -/
theorem last_factor {p q : ℕ} (qu : q<U) (edge : Edge (p*q))
    (hit : Correct p q) : (U:ℝ)-H≤q := by
  have pl := minp qu edge
  have minSlope : (U:ℝ)/H<3*p-2*U :=
    (by norm_num [U,H,minP,lower,delta,radius] : (U:ℝ)/H<3*minP-2*U).trans_le (by linarith only [pl])
  have prom : (3*p+2*q)*U≤2*U^2+3*(p*q)+U := by
    have t := Nat.mul_le_mul_right U (sum_le hit)
    have div := Nat.div_mul_le_self (3*(p*q)) U
    dsimp only [forcedLabel] at t
    nlinarith only [t,div]
  have pr : (3*(p:ℝ)+2*q)*U≤2*(U:ℝ)^2+3*(p*q)+U := by exact_mod_cast prom
  by_contra! small
  have gu : (H:ℝ)<U-q := by linarith only [small]
  have hp : 0<(H:ℝ) := by norm_num [H]
  have up : 0<(U:ℝ) := by norm_num [U]
  have product := mul_lt_mul_of_pos_right gu ((div_pos up hp).trans minSlope)
  have slope := (div_lt_iff₀ hp).mp minSlope
  nlinarith only [product,slope,pr]

noncomputable def decoded := eligible.filter fun t =>
  Edge (t.1*t.2) ∧ lower*((t.1:ℝ)*t.2)<(U:ℝ)^2 ∧ Correct t.1 t.2

private theorem data {p q : ℕ} (m : (p,q)∈decoded) :
    p∈primes ∧ q∈primes ∧ (U:ℝ)-H≤q ∧ (q:ℝ)≤U ∧
    (U:ℝ)^2/((lower+delta)*q)≤p ∧ (p:ℝ)≤(U:ℝ)^2/(lower*q) := by
  obtain ⟨el,edge,top,hit⟩ := mem_filter.mp m
  rw [eligible,sample,mem_filter] at el
  obtain ⟨pm,qm,_,_,_⟩ := mem_ordered.mp el.1
  refine ⟨pm,qm,?_⟩
  rw [primes,mem_filter,mem_Ico] at pm qm
  have qu : q<U := by simpa only [X,U] using qm.1.2
  have pos : 0<(q:ℝ) := by exact_mod_cast qm.2.pos
  have lo : 0<lower := by norm_num [lower,radius]
  have ep : 0<lower+delta := by norm_num [lower,radius,delta]
  have er : (U:ℝ)^2≤(lower+delta)*((p:ℝ)*q) := by simpa only [Edge,Nat.cast_mul] using edge
  refine ⟨last_factor qu edge hit,by exact_mod_cast qu.le,
    (div_le_iff₀ (mul_pos ep pos)).mpr ?_, (le_div_iff₀ (mul_pos lo pos)).mpr ?_⟩
  · nlinarith only [er]
  · change lower*((p:ℝ)*q)<(U:ℝ)^2 at top
    nlinarith only [top]


/-- A fixed larger prime has only a short interval of smaller partners
because both public cutoffs constrain the same product. -/
private theorem partner_span {q : ℕ} (bq : (U:ℝ)-H≤q) :
    (U:ℝ)^2/(lower*q)-(U:ℝ)^2/((lower+delta)*q)≤(57:ℝ)*2^493 := by
  let t : ℝ := (U:ℝ)^2/lower-(U:ℝ)^2/(lower+delta)
  have pos : 0<(q:ℝ) := (by norm_num [U,H] : 0<(U:ℝ)-H).trans_le bq
  have e : (U:ℝ)^2/(lower*q)-(U:ℝ)^2/((lower+delta)*q)=t/q := by
    simp only [t,sub_div,div_div]
  rw [e]
  apply (div_le_iff₀ pos).mpr
  have lim : t≤57*(2:ℝ)^493*((U:ℝ)-H) := by norm_num [t,U,H,lower,delta,radius]
  exact lim.trans (mul_le_mul_of_nonneg_left bq (by norm_num))

/-- At most 19·2^493 larger primes can occur in a correct ordered decode.
For each there are at most 21·2^491 smaller partners in the public window. -/
theorem decoded_cap : decoded.card≤(19*2^493)*(21*2^491) := by
  let Q := decoded.image Prod.snd
  let P (q : ℕ) := primes.filter fun p => (p,q)∈decoded
  have Qdata : ∀ q∈Q,q∈primes ∧ (U:ℝ)-H≤q ∧ (q:ℝ)≤U := by
    rintro q hq
    obtain ⟨⟨p,q⟩,h,rfl⟩ := mem_image.mp hq
    have f := data h
    exact ⟨f.2.1,f.2.2.1,f.2.2.2.1⟩
  have qlen := FixedRatioFamilySieve.single (p:=1) (by decide)
    (show (U:ℝ)-H≤U by exact sub_le_self _ (Nat.cast_nonneg H)) Q (by
      intro q hq
      simpa only [Nat.cast_one,div_one,Set.mem_Icc] using Qdata q hq)
  have qcard : Q.card≤19*2^493 := by
    have exact : ((1:ℕ):ℝ)*((U:ℝ)-(U-H))=H := by ring
    rw [exact] at qlen
    exact_mod_cast qlen.trans (by norm_num [H] : ((H:ℝ)+1)/11+2^323≤19*2^493)
  have pcard : ∀ q∈Q,(P q).card≤21*2^491 := by
    intro q hq
    have q0 := (Qdata q hq).2.1
    obtain ⟨⟨w,q⟩,m,rfl⟩ := mem_image.mp hq
    have ord := (data m).2.2.2.2.1.trans (data m).2.2.2.2.2
    have s := FixedRatioFamilySieve.single (p:=1) (by decide) ord (P q) (by
      intro p hp
      obtain ⟨pm,del⟩ := mem_filter.mp hp
      exact ⟨pm,by simpa only [Nat.cast_one,div_one,Set.mem_Icc] using (data del).2.2.2.2⟩)
    simp only [Nat.cast_one,one_mul] at s
    have lim : ((57:ℝ)*2^493+1)/11+2^323≤21*2^491 := by norm_num
    exact_mod_cast s.trans (le_trans (by linarith only [partner_span q0]) lim)
  let pairs (q : ℕ) := (P q).image fun p => (p,q)
  have sub : decoded⊆Q.biUnion pairs := by
    rintro ⟨p,q⟩ m
    exact mem_biUnion.mpr ⟨q,mem_image_of_mem Prod.snd m,
      mem_image_of_mem _ (mem_filter.mpr ⟨(data m).1,m⟩ : p∈P q)⟩
  calc
    _ ≤ ∑ q∈Q,(pairs q).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _q∈Q,(21*2^491) := sum_le_sum (fun q h => card_image_le.trans (pcard q h))
    _ = Q.card*(21*2^491) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ qcard

/-- Unconditional frequency amongst all eligible ordered prime pairs of the
raw division returning both primes correctly in the full public window. -/
theorem decoded_rare : 2^1029*decoded.card<eligible.card := by
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000)
  exact (Nat.mul_le_mul_left 21000000 (Nat.mul_le_mul_left (2^1029) decoded_cap)).trans_lt
    ((by decide +kernel : 21000000*(2^1029*((19*2^493)*(21*2^491)))≤2^2046).trans_lt
      ChebyshevPrimeSample.eligible_count)

/-- Every square covered by the original row also returns the correct ordered
split in the full public product window. -/
theorem edgeSquares_subset_decoded : edgeSquares⊆decoded := by
  rintro ⟨p,q⟩ h
  obtain ⟨sq,edge⟩ := mem_filter.mp h
  have sqdata := mem_filter.mp sq
  have el : (p,q)∈eligible := sqdata.1
  have row : RowHit (p*q) := sqdata.2
  rw [FixedRatioSquareOccurrences.squarePairs_eq] at sq
  have genuine := (mem_filter.mp sq).2
  refine mem_filter.mpr ⟨el,edge,?_,decode_of_row_hit el edge row⟩
  rw [eligible,sample,mem_filter] at el
  obtain ⟨pm,qm,_,_,_⟩ := mem_ordered.mp el.1
  rw [primes,mem_filter,mem_Ico] at pm qm
  exact upper_cut pm.2.pos qm.2.pos (by simpa only [X,U] using qm.1.2) genuine

/-- The same frequency cap also bounds every square hit in the original row. -/
theorem edgeSquares_rare : 2^1029*edgeSquares.card<eligible.card :=
  (Nat.mul_le_mul_left _ (card_le_card edgeSquares_subset_decoded)).trans_lt decoded_rare

end PrimeFactors.FixedRatioPublicEdge
