import PrimeFactors.GroupedPrefixCertificate
import PrimeFactors.GeometricWheelBlocks
import Mathlib.Data.Nat.ModEq

/-! An affine-floor block needs one Euclidean moment evaluation. Each increase
of the integer shear label changes only one linear congruence. Its folded-row
corrections are affine along that progression. -/

namespace PrimeFactors.ReciprocalThresholdCorrection

open Finset ReciprocalFloorMoments

/-- The folded weight evaluated at one integer shear level. -/
def atLevel (x p q c : ℤ) := twiceRow x ((c-p*x)/q)

/-- The change from level c−1 to c. The upper quotient is used on a hit. -/
def pulse (x p q c : ℤ) :=
  if q ∣ c-p*x then 2*(x+(c-p*x)/q) else 0

private theorem lower_floor (z : ℤ) {q : ℤ} (qp : 0<q) :
    (z-1)/q = z/q-(if q∣z then 1 else 0) := by
  have eq : z%q+z/q*q=z := by simpa [mul_comm] using Int.emod_add_ediv z q
  have lo := Int.emod_nonneg z qp.ne'
  have hi := Int.emod_lt_of_pos z qp
  split_ifs with hit
  · have zero := Int.emod_eq_zero_of_dvd hit
    apply (Int.ediv_eq_iff_of_pos qp).mpr
    constructor <;> nlinarith only [eq,zero,qp]
  · have ne : z%q≠0 := fun h => hit (Int.dvd_of_emod_eq_zero h)
    apply (Int.ediv_eq_iff_of_pos qp).mpr
    simp only [sub_zero]
    omega

theorem step (x p c : ℤ) {q : ℤ} (qp : 0<q) :
    atLevel x p q c = atLevel x p q (c-1)+pulse x p q c := by
  simp only [atLevel,pulse,show c-1-p*x=c-p*x-1 by ring,lower_floor _ qp]
  split_ifs <;> unfold twiceRow <;> ring

/-- Telescoping with an arbitrary number of candidate levels. Only thresholds
actually reached by k contribute, including when several fit a single row. -/
theorem telescope (x p b k : ℤ) {q : ℤ} (qp : 0<q) (s : ℕ)
    (low : b≤k) (high : k≤b+s) :
    atLevel x p q k = atLevel x p q b +
      ∑ t ∈ range s, if b+t+1≤k then pulse x p q (b+t+1) else 0 := by
  induction s generalizing k with
  | zero =>
    have e : k=b := by omega
    simp [e]
  | succ s ih =>
    rw [sum_range_succ]
    by_cases hit : b+s+1≤k
    · have eq : k=b+s+1 := by omega
      have prev := ih (b+s) (by omega) le_rfl
      subst k
      rw [step _ _ (b+s+1) qp,show b+(s:ℤ)+1-1=b+s by ring,prev]
      simp [add_assoc]
      apply sum_congr rfl
      intro t ht
      have lt := mem_range.mp ht
      rw [if_pos (by omega),if_pos (by omega)]
    · simpa [hit] using ih k low (by omega)

def correction (D p q c x : ℕ) : ℤ :=
  if c≤p*x+(q*D)/x then pulse x p q c else 0

/-- The whole block uses one complete affine floor moment. For the dyadic
schedule s=3, the three remaining summands are threshold corrections. -/
theorem block (D p b left n s : ℕ) {q : ℕ} (qp : 0<q)
    (labels : ∀ i<n, b≤p*(left+i)+(q*D)/(left+i) ∧ p*(left+i)+(q*D)/(left+i)≤b+s) :
    (∑ i ∈ range n, twiceRow ((left:ℤ)+i) (D/(left+i):ℕ)) =
      blockMass left n (evaluate n (-(p:ℤ)) ((b:ℤ)-p*left) q) +
      ∑ t ∈ range s, ∑ i ∈ range n, correction D p q (b+t+1) (left+i) := by
  rw [folded_evaluation,sum_comm,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  let x := left+i
  let k := p*x+q*D/x
  have bounds := labels i (mem_range.mp hi)
  have sum := telescope (x:ℤ) p b k (by exact_mod_cast qp : (0:ℤ)<q) s
    (by exact_mod_cast bounds.1) (by exact_mod_cast bounds.2)
  have quotient : ((k:ℤ)-(p:ℤ)*x)/(q:ℤ)=(D/x:ℕ) := by
    have shape : p*x≤k := Nat.le_add_right ..
    rw [←Nat.cast_mul,←Nat.cast_sub shape,←Int.natCast_ediv]
    exact_mod_cast (ReciprocalPrefixBlocks.quotient qp (show k=p*x+q*D/x from rfl)).symm
  unfold atLevel at sum
  rw [quotient] at sum
  have affine : -(p:ℤ)*i+((b:ℤ)-p*left)=b-(p:ℤ)*x := by dsimp [x]; push_cast; ring
  rw [affine]
  have xx : (x:ℤ)=(left:ℤ)+i := by simp [x]
  rw [←xx,sum]
  congr 1
  apply sum_congr rfl
  intro t ht
  unfold correction
  change _ = if b+t+1≤k then pulse x p q (b+t+1:ℕ) else 0
  push_cast
  split_ifs <;> first | rfl | omega

/-- The correction on a published threshold's exterior is supported on at
most two intervals, with disjoint endpoints even if the strict sublevel is empty. -/
def offsets (D p q c left n : ℕ) : ℕ × ℕ :=
  let edge := GroupedPrefixCertificate.band D p q c
  let a := min n (edge.1-left).toNat
  let b := min n (edge.2+1-left).toNat
  (a,max a b)

theorem offsets_spec (D q c : ℕ) {p left n i : ℕ} (pp : 0<p) (lp : 0<left) (ii : i<n) :
    let bounds := offsets D p q c left n
    bounds.1≤bounds.2 ∧ bounds.2≤n ∧
      (c≤p*(left+i)+(q*D)/(left+i) ↔ i < bounds.1 ∨ bounds.2 ≤ i) := by
  have band := GroupedPrefixCertificate.band_iff D q c pp (by omega : 0<left+i)
  unfold offsets
  dsimp only
  push_cast at band
  omega


/-- The reduced period and the first zero-based position in an interval.
The extended-gcd inverse can be shared by all thresholds on a single block. -/
def period (p q : ℕ) := q/(p.gcd q)
def firstOffset (p q c left : ℕ) :=
  let g := p.gcd q
  let m := q/g
  let inv := (p/g).gcdA m
  ((inv*(c/g)-(left:ℤ))%m).toNat

private theorem bezout {a m b x inv v : ℤ} (unit : a*inv+m*v=1) :
    m∣b-a*x ↔ m∣inv*b-x := by
  constructor
  · rintro ⟨k,eq⟩
    refine ⟨inv*k-v*x,?_⟩
    linear_combination inv*eq+x*unit
  · rintro ⟨k,eq⟩
    refine ⟨a*k+v*b,?_⟩
    linear_combination a*eq-b*unit

theorem offset_lt (p c left : ℕ) {q : ℕ} (qp : 0<q) :
    firstOffset p q c left < period p q := by
  have pos : 0<period p q := Nat.div_pos (Nat.le_of_dvd qp (Nat.gcd_dvd_right ..))
    (Nat.gcd_pos_of_pos_right _ qp)
  exact (Int.toNat_lt (Int.emod_nonneg _ (by exact_mod_cast pos.ne'))).mpr
    (Int.emod_lt_of_pos _ (by exact_mod_cast pos))

/-- The affine numerator changes its quotient exactly on one residue class of
indices. Incompatible levels have no correction, including for a nonunit slope. -/
theorem lane_iff (p c left i : ℕ) {q : ℕ} (qp : 0<q) :
    (q:ℤ)∣(c:ℤ)-p*(left+i : ℕ) ↔ p.gcd q∣c ∧ i%(period p q)=firstOffset p q c left := by
  let g := p.gcd q
  let a := p/g
  let m := q/g
  let b := c/g
  let inv := a.gcdA m
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ qp
  have divp : g∣p := Nat.gcd_dvd_left ..
  have divq : g∣q := Nat.gcd_dvd_right ..
  have mp : 0<m := Nat.div_pos (Nat.le_of_dvd qp divq) gp
  have natural : ((q:ℤ)∣(c:ℤ)-p*(left+i : ℕ)) ↔ p*(left+i) ≡ c [MOD q] := by
    rw [Nat.modEq_iff_dvd,Nat.cast_mul]
  rw [natural]
  by_cases divc : g∣c
  · have cg : g*b=c := Nat.mul_div_cancel' divc
    have pg : g*a=p := Nat.mul_div_cancel' divp
    have qg : g*m=q := Nat.mul_div_cancel' divq
    have reduced : p*(left+i) ≡ c [MOD q] ↔ a*(left+i) ≡ b [MOD m] := by
      simpa only [←Nat.mul_assoc,pg,cg,qg] using
        (Nat.ModEq.mul_left_cancel_iff' (a:=a*(left+i)) (b:=b) (m:=m) gp.ne')
    have unit := Nat.gcd_eq_gcd_ab a m
    have cop : a.Coprime m := Nat.coprime_div_gcd_div_gcd gp
    rw [show a.gcd m=1 from cop] at unit
    have z : (a:ℤ)*inv+(m:ℤ)*a.gcdB m=1 := by simpa using unit.symm
    change _ ↔ g∣c ∧ i%m=firstOffset p q c left
    rw [and_iff_right divc,reduced,Nat.modEq_iff_dvd,Nat.cast_mul,bezout z]
    have rem : (m:ℤ) ∣ inv*(b:ℤ)-(left+i:ℕ) ↔ (i:ℤ)≡inv*(b:ℤ)-left [ZMOD (m:ℤ)] := by
      push_cast
      rw [Int.modEq_iff_dvd,sub_add_eq_sub_sub]
    rw [rem]
    change (i:ℤ)%(m:ℤ) = (inv*(b:ℤ)-left)%m ↔ i%m=((inv*(b:ℤ)-left)%m).toNat
    rw [←Int.natCast_emod,←Int.natCast_inj,Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast mp.ne'))]
  · change _ ↔ g∣c ∧ _
    simp only [divc,false_and,iff_false]
    intro h
    exact divc ((h.dvd_iff divq).mp (dvd_mul_of_dvd_left divp _))

/-- Scaled mass of all hits on a single progressing lane, after which only a
single exact division by q remains. The signed slope q−p can be negative. -/
def closedLane (p q c first stride count : ℕ) : ℤ :=
  2*((count:ℤ)*c+((q:ℤ)-p)*((count:ℤ)*first+stride*linearSum count))/q

private theorem progression (p c first stride count : ℕ) {q : ℕ} (qp : 0<q)
    (hits : ∀ i<count, (q:ℤ)∣(c:ℤ)-p*(first+stride*i:ℕ)) :
    (∑ i ∈ range count, pulse (first+stride*i:ℕ) p q c) = closedLane p q c first stride count := by
  have nz : (q:ℤ)≠0 := by exact_mod_cast qp.ne'
  apply Eq.symm
  apply Int.ediv_eq_of_eq_mul_left nz
  rw [sum_mul]
  have row (i : ℕ) (hi : i∈range count) : pulse (first+stride*i:ℕ) p q c * q =
      2*((c:ℤ)+((q:ℤ)-p)*(first+stride*(i:ℤ))) := by
    have hit := hits i (mem_range.mp hi)
    rw [pulse,if_pos hit]
    have eq := Int.ediv_mul_cancel hit
    push_cast at eq ⊢
    linear_combination 2*eq
  rw [sum_congr rfl row]
  simp only [←mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,linear_eq]

/-- A zero check on the gcd precedes one closed arithmetic-progression sum. -/
def intervalPulse (p q c left n : ℕ) : ℤ :=
  if p.gcd q ∣ c then
    let m := period p q
    let o := firstOffset p q c left
    closedLane p q c (left+o) m (GeometricWheelBlocks.laneLength m n o)
  else 0

theorem interval (p c left n : ℕ) {q : ℕ} (qp : 0<q) :
    (∑ i ∈ range n, pulse (left+i:ℕ) p q c) = intervalPulse p q c left n := by
  let m := period p q
  let o := firstOffset p q c left
  let len := GeometricWheelBlocks.laneLength m n o
  have small : o<m := offset_lt p c left qp
  by_cases divc : p.gcd q ∣ c
  · let indices := (range n).filter (fun i => i%m=o)
    have eq : indices=(range len).image (fun j => o+m*j) := by
      ext i
      simp only [indices,mem_filter,mem_image,mem_range]
      constructor
      · rintro ⟨lt,mod⟩
        have form : o+m*(i/m)=i := by simpa [mod] using Nat.mod_add_div i m
        exact ⟨i/m,(GeometricWheelBlocks.index_lt small ..).mp (form.trans_lt lt),form⟩
      · rintro ⟨j,lt,rfl⟩
        exact ⟨(GeometricWheelBlocks.index_lt small ..).mpr lt,by simp [Nat.mod_eq_of_lt small]⟩
    have gone : (∑ i ∈ range n, pulse (left+i:ℕ) p q c) =
        ∑ i ∈ indices, pulse (left+i:ℕ) p q c := by
      symm
      apply sum_subset (filter_subset ..)
      intro i inrange outside
      have bad : i%m≠o := fun h => outside (mem_filter.mpr ⟨inrange,h⟩)
      have no := mt (lane_iff p c left i qp).mp (show ¬(p.gcd q∣c ∧ i%m=o) by tauto)
      rw [pulse,if_neg no]
    rw [gone,eq,sum_image (fun _ _ _ _ h => Nat.mul_left_cancel (by omega : 0<m) (Nat.add_left_cancel h))]
    simp only [intervalPulse,if_pos divc,←Nat.add_assoc]
    apply progression _ _ _ _ _ qp
    intro i _
    rw [Nat.add_assoc]
    apply (lane_iff p c left (o+m*i) qp).mpr
    exact ⟨divc,by change (o+m*i)%m=o; simp [Nat.mod_eq_of_lt small]⟩
  · rw [intervalPulse,if_neg divc]
    apply sum_eq_zero
    intro i _
    have no := mt (lane_iff p c left i qp).mp (show ¬(p.gcd q∣c ∧ _) from fun h => divc h.1)
    rw [pulse,if_neg no]


private theorem exterior (f : ℕ → ℤ) {a b n : ℕ} (ab : a≤b) (bn : b≤n) :
    (∑ i ∈ range n, if i < a ∨ b ≤ i then f i else 0) =
      (∑ i ∈ range a, f i) + ∑ i ∈ range (n-b), f (b+i) := by
  let w (i : ℕ) := if i < a ∨ b ≤ i then f i else 0
  have start : (∑ i ∈ range a, w i) = ∑ i ∈ range a, f i :=
    sum_congr rfl fun i hi => if_pos (Or.inl (mem_range.mp hi))
  have middle : (∑ i ∈ range (b-a), w (a+i))=0 := by
    apply sum_eq_zero
    intro i hi
    have h := mem_range.mp hi
    exact if_neg (by omega)
  have finish : (∑ i ∈ range (n-b), w (b+i))=∑ i ∈ range (n-b), f (b+i) :=
    sum_congr rfl fun i _ => if_pos (Or.inr (Nat.le_add_right ..))
  change (∑ i ∈ range n, w i) = _
  have first := sum_range_add w a (b-a)
  have whole := sum_range_add w b (n-b)
  rw [show a+(b-a)=b by omega,start,middle,add_zero] at first
  rwa [show b+(n-b)=n by omega,first,finish] at whole

/-- Two disjoint exterior intervals per threshold. Even an empty strict
sublevel has its endpoints arranged so no row can be counted twice. -/
def thresholdMass (D p q c left n : ℕ) : ℤ :=
  let cuts := offsets D p q c left n
  intervalPulse p q c left cuts.1 + intervalPulse p q c (left+cuts.2) (n-cuts.2)

theorem threshold_mass (D c n : ℕ) {p q left : ℕ} (pp : 0<p) (qp : 0<q) (lp : 0<left) :
    (∑ i ∈ range n, correction D p q c (left+i)) = thresholdMass D p q c left n := by
  let cuts := offsets D p q c left n
  have ab : cuts.1≤cuts.2 := by dsimp [cuts,offsets]; exact le_max_left ..
  have bn : cuts.2≤n := by dsimp [cuts,offsets]; exact max_le (min_le_left ..) (min_le_left ..)
  calc
    _ = ∑ i ∈ range n, if i < cuts.1 ∨ cuts.2 ≤ i then pulse (left+i:ℕ) p q c else 0 := by
      apply sum_congr rfl
      intro i hi
      unfold correction
      simp only [(offsets_spec D q c pp lp (mem_range.mp hi)).2.2,cuts]
    _ = _ := by
      rw [exterior (fun i => pulse (left+i:ℕ) p q c) ab bn,thresholdMass,
        ←interval p c left cuts.1 qp,←interval p c (left+cuts.2) (n-cuts.2) qp]
      simp [Nat.add_assoc,cuts]

/-- Threshold evaluation after the common gcd, period and inverse have been
computed. Each compatible threshold needs one residue and at most one integer
square root. Each exterior interval needs a count and a closed sum. -/
private def preparedThreshold (g m : ℕ) (inv : ℤ) (D p q c left n : ℕ) : ℤ :=
  if g∣c then
    let residue := inv*(c/g : ℕ)
    let onInterval (start width : ℕ) :=
      let off := ((residue-start)%m).toNat
      closedLane p q c (start+off) m (GeometricWheelBlocks.laneLength m width off)
    let cuts := offsets D p q c left n
    onInterval left cuts.1 + onInterval (left+cuts.2) (n-cuts.2)
  else 0

private theorem prepared_correct (D p q c left n : ℕ) :
    let g := p.gcd q
    let m := q/g
    preparedThreshold g m ((p/g).gcdA m) D p q c left n = thresholdMass D p q c left n := by
  by_cases h : p.gcd q ∣ c
  · simp only [preparedThreshold,thresholdMass,intervalPulse,firstOffset,period,h,if_true,Int.natCast_ediv]
  · simp [preparedThreshold,thresholdMass,intervalPulse,h]

private def corrections (g m : ℕ) (inv : ℤ) (D p q b left n : ℕ) : ℕ → ℤ
  | 0 => 0
  | s+1 => corrections g m inv D p q b left n s +
      preparedThreshold g m inv D p q (b+s+1) left n

private theorem corrections_eq (g m : ℕ) (inv : ℤ) (D p q b left n s : ℕ) :
    corrections g m inv D p q b left n s =
      ∑ t ∈ range s, preparedThreshold g m inv D p q (b+t+1) left n := by
  induction s with
  | zero => simp [corrections]
  | succ s ih => rw [corrections,ih,sum_range_succ]

/-- A block with s+1 possible levels uses a single Euclidean floor-moment
evaluation and at most 2s arithmetic-progression totals. At s=3 there are
three sublevel tests and at most six totals, independent of the row count. -/
def evaluateBlock (D p q b left n s : ℕ) : ℤ :=
  let g := p.gcd q
  let m := q/g
  let inv := (p/g).gcdA m
  blockMass left n (evaluate n (-(p:ℤ)) ((b:ℤ)-p*left) q) +
  corrections g m inv D p q b left n s

theorem evaluateBlock_correct (D b n s : ℕ) {p q left : ℕ} (pp : 0<p) (qp : 0<q) (lp : 0<left)
    (labels : ∀ i<n, b≤p*(left+i)+(q*D)/(left+i) ∧ p*(left+i)+(q*D)/(left+i)≤b+s) :
    evaluateBlock D p q b left n s =
      ∑ i ∈ range n, twiceRow ((left:ℤ)+i) (D/(left+i):ℕ) := by
  rw [block D p b left n s qp labels,evaluateBlock,corrections_eq]
  congr 1
  apply sum_congr rfl
  intro t _
  exact (prepared_correct D p q (b+t+1) left n).trans (threshold_mass D (b+t+1) n pp qp lp).symm


/-- Every active dyadic block admits the four-level evaluator. The final block
may be truncated. The slope, level, and bounds use only its public cutoff. -/
theorem scheduled {D T j i n : ℕ} (tp : 0<T) (cap : D≤T^3)
    (active : (ReciprocalPrefixBlocks.start T j i)^2 ≤ D) (width : n≤2^j) :
    let A := ReciprocalPrefixBlocks.start T j i
    ∃ p q : ℕ, 0<p ∧ 0<q ∧ q≤2^j ∧
      evaluateBlock D p q (p*A+(q*D)/A-1) A n 3 =
        ∑ h ∈ range n, twiceRow ((A:ℤ)+h) (D/(A+h):ℕ) := by
  let A := ReciprocalPrefixBlocks.start T j i
  have ap : 0<A := by dsimp [A,ReciprocalPrefixBlocks.start]; positivity
  obtain ⟨p,q,pp,qp,small,levels⟩ := ReciprocalPrefixBlocks.scheduled tp cap active
  refine ⟨p,q,pp,qp,small,evaluateBlock_correct D _ n 3 pp qp ap ?_⟩
  intro h hn
  have got := levels h (hn.trans_le width)
  have left := GroupedDivisorPrefix.label D p q A
  have right := GroupedDivisorPrefix.label D p q (A+h)
  push_cast only [Nat.cast_add] at right
  change ⌊ReciprocalPrefixBlocks.shear D p q (A:ℚ)⌋-1 ≤
      ⌊ReciprocalPrefixBlocks.shear D p q ((A:ℚ)+h)⌋ ∧
    ⌊ReciprocalPrefixBlocks.shear D p q ((A:ℚ)+h)⌋ ≤
      ⌊ReciprocalPrefixBlocks.shear D p q (A:ℚ)⌋+2 at got
  rw [left,right] at got
  have pos : 0<p*A := Nat.mul_pos pp ap
  let u := p*A+(q*D)/A
  let v := p*(A+h)+(q*D)/(A+h)
  change (u:ℤ)-1≤v ∧ (v:ℤ)≤u+2 at got
  change u-1≤v ∧ v≤u-1+3
  have up : 0<u := Nat.lt_of_lt_of_le pos (Nat.le_add_right ..)
  exact ⟨by omega,by omega⟩

/-- On eight rows of a coprime slope, all three corrections contribute. The
middle threshold takes one hit on each exterior interval. -/
theorem example_corrections :
    thresholdMass 1200 5 3 269 23 8 = 146 ∧
    thresholdMass 1200 5 3 270 23 8 = 288 ∧
    thresholdMass 1200 5 3 271 23 8 = 150 ∧
    evaluateBlock 1200 5 3 268 23 8 3 = 19290 := by
  simp only [←threshold_mass (p:=5) (q:=3) (left:=23) _ _ _ (by decide) (by decide) (by decide)]
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  rw [evaluateBlock_correct 1200 268 8 3 (p:=5) (q:=3) (left:=23) (by decide) (by decide) (by decide) (by
    intro i hi
    interval_cases i <;> decide +kernel)]
  decide +kernel

/-- An incompatible middle threshold contributes zero when the slope shares
a factor with its denominator. -/
theorem example_nonunit :
    thresholdMass 1200 6 4 340 25 7 = 284 ∧
    thresholdMass 1200 6 4 341 25 7 = 0 ∧
    thresholdMass 1200 6 4 342 25 7 = 146 := by
  simp only [←threshold_mass (p:=6) (q:=4) (left:=25) _ _ _ (by decide) (by decide) (by decide)]
  decide +kernel

end PrimeFactors.ReciprocalThresholdCorrection
