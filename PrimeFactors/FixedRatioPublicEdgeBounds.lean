import PrimeFactors.FixedRatioPublicEdge
import PrimeFactors.ChebyshevPrimeSample
import PrimeFactors.WeightedBands
import PrimeFactors.FixedRatioBandRanks

/-!
# The two possible ranks and the size of the eligible edge population

The factor-coordinate rectangle bounds the excess above the first 3:2 trace
and the number of prime pairs that can occur in the public product slab.
Ranks count consecutive integers in the entire original band before screening.
-/

namespace PrimeFactors.FixedRatioPublicEdge
open Finset QuotientStripFixedRationalPrimeBand MixedPrefixSample
open scoped Classical
open private PrimeFactors.card_le_real_diameter from PrimeFactors.WeightedBands
open private PrimeFactors.FixedRatioBandRanks.first_integer from PrimeFactors.FixedRatioBandRanks
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
attribute [local irreducible] eligible primes ordered sample

private noncomputable abbrev pl : ℝ := U/(lower+delta)
private noncomputable abbrev pu : ℝ := U/lower
private noncomputable abbrev ql : ℝ := lower*U/(lower+delta)

private theorem bounds {p q : ℕ} (pp : 0<p) (qp : 0<q) (qu : q<U)
    (m : ((3*p+2*q:ℕ):ℤ)∈labels (p*q) 15) (edge : Edge (p*q)) :
    pl≤p ∧ (p:ℝ)<pu ∧ ql≤q ∧ (q:ℝ)<U := by
  have pr : 0<(p:ℝ) := by exact_mod_cast pp
  have loc := (QuotientStripFixedRationalMirror.necessary pp qp m).1
  obtain ⟨p0,p1,q0,q1,_⟩ := rectangle (U:=(U:ℝ)) (l:=lower) (e:=delta) pr
    (by exact_mod_cast qu) (by norm_num [U]) (by norm_num [lower,radius])
    (by norm_num [delta]) ((le_div_iff₀ pr).mp loc) (by simpa only [Edge,Nat.cast_mul] using edge)
  exact ⟨p0,p1,q0,q1⟩

private theorem rank_geometry {p q : ℝ} (p0 : pl≤p) (p1 : p<pu) (q0 : ql≤q) (q1 : q<U) :
    819199<3*p+2*q-Real.sqrt (24*(p*q)) ∧ 3*p+2*q-Real.sqrt (24*(p*q))<819201 := by
  let dl := 3*pl-2*(U:ℝ)
  let du := 3*pu-2*ql
  let zl := 3*pl+2*ql
  let zu := 3*pu+2*(U:ℝ)
  let d := 3*p-2*q
  let z := 3*p+2*q
  have dn : 0≤dl := by norm_num [dl,pl,lower,delta,radius,U]
  have d0 : dl≤d := by dsimp [dl,d]; linarith only [p0,q1]
  have d1 : d≤du := by dsimp [du,d]; linarith only [p1,q0]
  have z0 : zl≤z := by dsimp [zl,z]; linarith only [p0,q0]
  have z1 : z≤zu := by dsimp [zu,z]; linarith only [p1,q1]
  have big : 819201<zl := by norm_num [zl,pl,ql,lower,delta,radius,U]
  have cmp0 : (2:ℝ)*819199*zu<dl^2+819199^2 := by
    norm_num [zu,pu,dl,pl,lower,delta,radius,U]
  have cmp1 : du^2+(819201:ℝ)^2<2*819201*zl := by
    norm_num [du,pu,ql,zl,pl,lower,delta,radius,U]
  have pow0 := pow_le_pow_left₀ dn d0 2
  have pow1 := pow_le_pow_left₀ (dn.trans d0) d1 2
  have id : z^2-d^2=24*(p*q) := by dsimp [z,d]; ring
  have low : Real.sqrt (24*(p*q))<z-819199 := by
    apply (Real.sqrt_lt' (by linarith only [big,z0] : 0<z-819199)).mpr
    nlinarith only [id,pow0,z1,cmp0]
  have hi : z-819201<Real.sqrt (24*(p*q)) := by
    apply (Real.lt_sqrt (by linarith only [z0,big] : 0≤z-819201)).mpr
    nlinarith only [id,pow1,z0,cmp1]
  change 819199<z-_ ∧ z-_<819201
  exact ⟨by linarith only [low],by linarith only [hi]⟩

/-- Across the entire product slab, every genuine trace lies at one of
these two one-based positions in the original interval. -/
theorem two_ranks {p q : ℕ} (full : 2^2047≤p*q) (pp : 0<p) (qp : 0<q) (qu : q<U)
    (m : ((3*p+2*q:ℕ):ℤ)∈labels (p*q) 15) (edge : Edge (p*q)) :
    FixedRatioBandRanks.position p q 15=819200 ∨ FixedRatioBandRanks.position p q 15=819201 := by
  obtain ⟨p0,p1,q0,q1⟩ := bounds pp qp qu m edge
  obtain ⟨lo,hi⟩ := rank_geometry p0 p1 q0 q1
  have big : (2:ℝ)^1023≤Real.sqrt ((p*q:ℕ):ℝ) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr
      ((by norm_num : ((2:ℝ)^1023)^2≤2^2047).trans (by exact_mod_cast full))
  have room : 6≤Real.sqrt ((p*q:ℕ):ℝ)*radius 15 :=
    (by norm_num [radius] : (6:ℝ)≤2^1023*radius 15).trans
      (mul_le_mul_of_nonneg_right big (by norm_num [radius]))
  have bottom := FixedRatioBandRanks.bottom (r:=radius 15) (Nat.mul_pos pp qp)
    (by norm_num [radius]) (by norm_num [radius]) room
  let z : ℤ := (3*p+2*q:ℕ)
  let B := Real.sqrt (24*((p*q:ℕ):ℝ))
  have low : ⌈B⌉≤z-819199 := Int.ceil_le.mpr (by dsimp [z,B]; push_cast; linarith only [lo])
  have high : z-819201<⌈B⌉ := Int.lt_ceil.mpr (by dsimp [z,B]; push_cast; linarith only [hi])
  unfold FixedRatioBandRanks.position
  rw [bottom]
  change z-⌈B⌉+1=_ ∨ z-⌈B⌉+1=_
  omega

/-- Actual square inputs in the whole publicly defined slab. -/
noncomputable def edgeSquares := FixedRatioSquareOccurrences.squarePairs.filter fun t => Edge (t.1*t.2)

private theorem pair_data {p q : ℕ} (m : (p,q)∈edgeSquares) :
    pl≤p ∧ (p:ℝ)<pu ∧ ql≤q ∧ (q:ℝ)<U := by
  obtain ⟨sq,edge⟩ := mem_filter.mp m
  rw [FixedRatioSquareOccurrences.squarePairs_eq] at sq
  obtain ⟨el,live⟩ := mem_filter.mp sq
  rw [eligible,sample,mem_filter] at el
  obtain ⟨pm,qm,_,_,_⟩ := mem_ordered.mp el.1
  rw [primes,mem_filter,mem_Ico] at pm qm
  exact bounds pm.2.pos qm.2.pos (by simpa only [X,U] using qm.1.2) live edge

/-- Counts across every product satisfying the public lower cutoff. Without
any prime-distribution assumption the two short coordinate projections suffice. -/
theorem rare : 2^1021*edgeSquares.card<eligible.card := by
  let P := edgeSquares.image Prod.fst
  let Q := edgeSquares.image Prod.snd
  have hP : ∀ i∈P, pl ≤ (i:ℝ) ∧ (i:ℝ)≤pu := by
    rintro i hi
    obtain ⟨⟨p,q⟩,hm,rfl⟩ := mem_image.mp hi
    have h := pair_data hm
    exact ⟨h.1,h.2.1.le⟩
  have hQ : ∀ i∈Q, ql ≤ (i:ℝ) ∧ (i:ℝ)≤U := by
    rintro i hi
    obtain ⟨⟨p,q⟩,hm,rfl⟩ := mem_image.mp hi
    exact ⟨(pair_data hm).2.2.1,(pair_data hm).2.2.2.le⟩
  have count {S : Finset ℕ} {u v : ℝ} (data : ∀ i∈S,u ≤ (i:ℝ) ∧ (i:ℝ)≤v)
      (span : v-u≤2^500) : S.card≤2^500+1 := by
    have hc := PrimeFactors.card_le_real_diameter S (D:=(2:ℝ)^500) (by positivity) (by
      intro x hx y hy _
      linarith only [(data x hx).1,(data y hy).2,span])
    exact_mod_cast hc
  have cp := count hP (by norm_num [pu,pl,U,lower,delta,radius])
  have cq := count hQ (by norm_num [ql,U,lower,delta,radius])
  have sub : edgeSquares⊆P×ˢQ := fun t ht => mem_product.mpr ⟨mem_image_of_mem _ ht,mem_image_of_mem _ ht⟩
  have bound := card_le_card sub
  rw [card_product] at bound
  have total := bound.trans (Nat.mul_le_mul cp cq)
  have strict := ChebyshevPrimeSample.eligible_count
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000)
  exact (Nat.mul_le_mul_left 21000000 (Nat.mul_le_mul_left (2^1021) total)).trans_lt
    ((by decide +kernel : 21000000*(2^1021*((2^500+1)*(2^500+1)))≤2^2046).trans_lt strict)

/-- There is also a strict public upper product cutoff for every genuine
occurrence. The equal endpoint would require q=U. -/
theorem upper_cut {p q : ℕ} (pp : 0<p) (qp : 0<q) (qu : q<U)
    (m : ((3*p+2*q:ℕ):ℤ)∈labels (p*q) 15) : lower*((p:ℝ)*q)<(U:ℝ)^2 := by
  have pr : 0<(p:ℝ) := by exact_mod_cast pp
  have qr : 0<(q:ℝ) := by exact_mod_cast qp
  have lim : (q:ℝ)<U := by exact_mod_cast qu
  have ratio := (le_div_iff₀ pr).mp (QuotientStripFixedRationalMirror.necessary pp qp m).1
  change lower*(p:ℝ)≤(q:ℝ) at ratio
  have sq := pow_lt_pow_left₀ lim qr.le (by decide : 2≠0)
  nlinarith only [mul_le_mul_of_nonneg_right ratio qr.le,sq]

/-- A deliberately selected 34-bit product at the upper edge of the
radius-1/64 band. The relative edge thickness is 1/4096. -/
theorem classroom_input :
    Nat.Prime 88289 ∧ Nat.Prime 131071 ∧
    2^16 ≤ 88289 ∧ 88289 < 131071 ∧ 131071 < 2^17 ∧
    88289*131071=11572127519 ∧ 2^33 ≤ 11572127519 ∧ 11572127519 < 2^34 ∧
    (131071:ℝ)/88289∈Set.Icc (95/64) (97/64) ∧
    ((2:ℝ)^17)^2≤(95/64+1/4096)*(11572127519:ℝ) ∧
    (2*2^17+3*11572127519/2^17+1:ℕ)=527009 ∧ 3*88289+2*131071=527009 := by
  norm_num [Set.mem_Icc]

/-- The public endpoint formula singles out the eighth label in this toy
row. Lean checks that this label belongs to the actual rounded enclosure. -/
theorem classroom_position :
    FixedRatioBandRanks.position 88289 131071 (2^499)=8 ∧
    (527009:ℤ)∈labels 11572127519 (2^499) ∧
    IsSquare ((527009:ℤ)^2-24*11572127519) := by
  have rad : radius (2^499)=(1:ℝ)/64 := by norm_num [radius]
  have scale : 384≤Real.sqrt (11572127519:ℝ) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have bottom := FixedRatioBandRanks.bottom (N:=11572127519) (r:=(1:ℝ)/64)
    (by decide) (by norm_num) (by norm_num) (by linarith only [scale])
  have first := bottom.trans (PrimeFactors.FixedRatioBandRanks.first_integer
    (N:=11572127519) (v:=527002) (by decide) (by decide) (by decide))
  refine ⟨?_,?_,?_⟩
  · unfold FixedRatioBandRanks.position
    rw [rad]
    change (527009:ℤ)-QuotientStripTraceWidth.lowerTrace (Real.sqrt (11572127519:ℕ))
      (3/2-1/64) (3/2+1/64) 3 2+1=8
    rw [first]
    decide
  · rw [labels,rad]
    change ((3*88289+2*131071:ℕ):ℤ)∈_
    apply QuotientStripAdaptiveTrace.factor_mem (p:=88289) (q:=131071) 3 2
      (Real.sqrt_pos.mpr (by norm_num)) (by norm_num) (by norm_num) (by decide)
    · rw [Real.sq_sqrt (by norm_num)]
      norm_num
    · norm_num
    · norm_num
  · use (3*(88289:ℤ)-2*131071)
    norm_num

end PrimeFactors.FixedRatioPublicEdge
