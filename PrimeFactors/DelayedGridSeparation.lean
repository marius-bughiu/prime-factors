import PrimeFactors.DyadicParityLaneCollapse
import PrimeFactors.JacobiResidueLift

/-! # How late two residue pairs first differ on the fixed-denominator raw grid

At L=8D compare slopes (a,8−a) with the repeated slope 4, using
residues 1+sD. Three choices of a give lower bounds on the largest
numerator among positive-square sites, negative-square sites, or all odd sites. -/

namespace PrimeFactors.DelayedGridSeparation

open DyadicParityLaneCollapse
open private PrimeFactors.JacobiResidueLift.half_congr from PrimeFactors.JacobiResidueLift

def factor (D a : ℕ) := 1+a*D

private theorem product_shape {D a c : ℕ} (div : 16∣D) (sum : a+c=8) :
    factor D a*factor D c ≡ 1+8*D [MOD 2*(8*D)] := by
  obtain ⟨t,rfl⟩:=div
  have e : factor (16*t) a*factor (16*t) c =
      1+8*(16*t) + (2*(8*(16*t)))*(a*c*t) := by
    dsimp [factor]
    nlinarith only [congrArg (·*(16*t)) sum]
  change _%(2*(8*(16*t)))=_
  rw [e,Nat.add_mul_mod_self_left]

/-- The distinguishing rows have the same public product remainder, one. -/
theorem panel {D a : ℕ} (pos : 0<D) (div : 16∣D) (bound : a≤8) :
    (factor D a*factor D (8-a))%(8*D)=1 ∧ (factor D 4*factor D 4)%(8*D)=1 := by
  have base : (1+8*D)%(8*D)=1 := by
    simp only [Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : 1<8*D)]
  have sub : 8*D∣2*(8*D) := dvd_mul_left ..
  exact ⟨Eq.trans ((product_shape div (show a+(8-a)=8 by omega)).of_dvd sub) base,
    Eq.trans ((product_shape div (by decide : 4+4=8)).of_dvd sub) base⟩

/-- All residues used by the separating examples lie in the canonical
orientation and are units modulo the width. -/
theorem valid_factor {D a : ℕ} (pos : 0<D) (div : 16∣D) (bound : a≤7) :
    factor D a<8*D ∧ factor D a%4=1 ∧ (factor D a).Coprime (8*D) := by
  have size:=Nat.le_of_dvd pos div
  have mult:=Nat.mul_le_mul_right D bound
  have orient : factor D a%4=1 := by
    obtain ⟨t,rfl⟩:=div
    rw [factor,show 1+a*(16*t)=1+4*(a*(4*t)) by ring,Nat.add_mul_mod_self_left]
  have hodd := Nat.odd_iff.mpr (show factor D a%2=1 by omega)
  have cop : (factor D a).Coprime D := by
    simpa only [factor,Nat.mul_comm a D,Nat.coprime_add_mul_left_left] using Nat.coprime_one_left D
  exact ⟨by unfold factor; omega,orient,Nat.coprime_mul_iff_right.mpr
    ⟨hodd.coprime_two_right.pow_right 3,cop⟩⟩

/-- Ordering the two residues leaves different smaller coordinates whenever
the two slopes in 1,…,4 are different. -/
theorem distinct_states {D a c : ℕ} (pos : 0<D) (lt : a<c) (hi : c≤4) :
    factor D a<factor D c ∧ factor D a≤factor D (8-a) ∧ factor D c≤factor D (8-c) := by
  exact ⟨Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right lt pos) _,
    Nat.add_le_add_left (Nat.mul_le_mul_right D (by omega)) _,
    Nat.add_le_add_left (Nat.mul_le_mul_right D (by omega)) _⟩

/-- Divide one affine factor term. Its extra unit comes from whether b has
passed the next multiple of D above the residue (k*b)%8. -/
private theorem sloped {D b : ℕ} (pos : 0<D) (short : b<4*D) (k : ℕ) :
    b*factor D k/(8*D) = k*b/8 + if (8-(k*b)%8)*D≤b then 1 else 0 := by
  let r:=k*b%8
  have small : r<8 := Nat.mod_lt _ (by decide)
  have sum : (8-r)*D+r*D=8*D := by rw [←Nat.add_mul,Nat.sub_add_cancel small.le]
  have bound : r*D≤8*D := Nat.mul_le_mul_right _ small.le
  have e : b*factor D k=b+r*D+(8*D)*(k*b/8) := by
    have parts:=congrArg (·*D) (Nat.mod_add_div (k*b) 8)
    dsimp [factor,r]
    nlinarith only [parts]
  rw [e,Nat.add_mul_div_left _ _ (by omega : 0<8*D)]
  change (b+r*D)/(8*D)+_= _ + if (8-r)*D≤b then 1 else 0
  split_ifs with cross
  · rw [Nat.div_eq_of_lt_le (k:=1) (by omega) (by omega)]
    omega
  · rw [Nat.div_eq_of_lt (by omega)]
    omega

/-- For an odd numerator the two complementary factor-floor terms have even
base sum. Only a single carry at the nearer threshold can change parity. -/
private theorem factor_pair {D a c b : ℕ} (pos : 0<D) (short : b<4*D)
    (sum : a+c=8) (nz : a*b%8≠0) :
    b*factor D a/(8*D) + b*factor D c/(8*D) =
      b-1 + if min (a*b%8) (8-(a*b%8))*D ≤ b then 1 else 0 := by
  let r:=a*b%8
  have rs : r<8 := Nat.mod_lt _ (by decide)
  have vr : 0<r := Nat.pos_of_ne_zero nz
  have x:=Nat.mod_add_div (a*b) 8
  have y:=Nat.mod_add_div (c*b) 8
  have ys:=Nat.mod_lt (c*b) (by decide : 0<8)
  have joined : a*b+c*b=8*b := by rw [←Nat.add_mul,sum]
  have cr : c*b%8=8-r := by dsimp [r]; omega
  have quot : a*b/8+c*b/8=b-1 := by dsimp [r] at cr; omega
  rw [sloped pos short a,sloped pos short c,cr]
  change _+ (if (8-r)*D≤b then 1 else 0) + (_ + if (8-(8-r))*D≤b then 1 else 0) =
    b-1 + if min r (8-r)*D≤b then 1 else 0
  interval_cases r <;> norm_num <;> split_ifs <;> omega

/-- A closed formula for every numerator in the first half-period, including
zero and even numerators. At a*b≡0 mod 8 it always gives zero. -/
theorem reading {D a b : ℕ} (pos : 0<D) (div : 16∣D) (bound : a≤8) (short : b<4*D) :
    threeFloors (8*D) (factor D a) (factor D (8-a)) b % 2 =
      if b < min (a*b%8) (8-(a*b%8))*D then 1 else 0 := by
  let c:=8-a
  let P:=factor D a*factor D c
  have sum : a+c=8 := by dsimp [c]; omega
  have prod : P≡1+8*D [MOD 2*(8*D)] := product_shape div sum
  have eq:=PrimeFactors.JacobiResidueLift.half_congr (prod.mul_left b)
  change (b*P/(8*D))%2=(b*(1+8*D)/(8*D))%2 at eq
  have ep : b*(1+8*D)/(8*D)=b := by
    rw [show b*(1+8*D)=b+(8*D)*b by ring,Nat.add_mul_div_left _ _ (by omega : 0<8*D),
      Nat.div_eq_of_lt (by omega : b<8*D),zero_add]
  rw [ep] at eq
  change (b*P/(8*D)+b*factor D a/(8*D)+b*factor D c/(8*D))%2=_
  by_cases zero : a*b%8=0
  · have both : a*b+c*b=8*b := by rw [←Nat.add_mul,sum]
    have x:=Nat.mod_add_div (a*b) 8
    have y:=Nat.mod_add_div (c*b) 8
    have ys:=Nat.mod_lt (c*b) (by decide : 0<8)
    have cz : c*b%8=0 := by omega
    rw [sloped pos short a,sloped pos short c,zero,cz]
    simp only [Nat.sub_zero,zero_min,zero_mul,Nat.not_lt_zero,if_false,
      if_neg (by omega : ¬8*D≤b),add_zero]
    omega
  · have f:=factor_pair pos short sum zero
    have bp : 0<b := Nat.pos_of_ne_zero (fun h => zero (by rw [h]; simp))
    split_ifs at f ⊢ <;> omega

/-- The true raw bit of the slope a residue pair at a given grid numerator. -/
def raw (D a b : ℕ) := threeFloors (8*D) (factor D a) (factor D (8-a)) b % 2

def positive (b : ℕ) := b%8=1 ∨ b%8=7
def negative (b : ℕ) := b%8=3 ∨ b%8=5

private def distance (a b : ℕ) := min (a*b%8) (8-a*b%8)

private theorem lanes (b : ℕ) :
    (positive b → distance 1 b=1 ∧ distance 2 b=2 ∧ distance 3 b=3 ∧ distance 4 b=4) ∧
    (negative b → distance 1 b=3 ∧ distance 2 b=2 ∧ distance 3 b=1 ∧ distance 4 b=4) ∧
    (Even b → distance 1 b=distance 3 b) := by
  have test : ∀ i : Fin 8,
      (positive i → distance 1 i=1 ∧ distance 2 i=2 ∧ distance 3 i=3 ∧ distance 4 i=4) ∧
      (negative i → distance 1 i=3 ∧ distance 2 i=2 ∧ distance 3 i=1 ∧ distance 4 i=4) ∧
      (i.val%2=0 → distance 1 i=distance 3 i) := by unfold positive negative; decide +kernel
  have eq:=test ⟨b%8,Nat.mod_lt _ (by decide)⟩
  simpa only [positive,negative,distance,Nat.mod_mod,Nat.mul_mod_mod,
    Nat.mod_mod_of_dvd b (by decide : 2∣8),Nat.even_iff] using eq

private theorem expose {D a b : ℕ} (pos : 0<D) (div : 16∣D) (bound : a≤8) (short : b<4*D) :
    raw D a b=if b<distance a b*D then 1 else 0 := reading pos div bound short

/-- On the positive-square sites the (3,5) slope pair stays hidden until
3D, and on the negative-square sites the (1,7) pair stays hidden just as long. -/
theorem positive_negative {D b : ℕ} (pos : 0<D) (div : 16∣D) (short : b<4*D) :
    (positive b → (raw D 3 b≠raw D 4 b ↔ 3*D≤b) ∧ (raw D 1 b≠raw D 4 b ↔ D≤b)) ∧
    (negative b → (raw D 3 b≠raw D 4 b ↔ D≤b) ∧ (raw D 1 b≠raw D 4 b ↔ 3*D≤b)) := by
  rw [expose pos div (by decide : 3≤8) short,expose pos div (by decide : 1≤8) short,
    expose pos div (by decide : 4≤8) short]
  constructor <;> intro h
  · obtain ⟨a,_,c,e⟩:=(lanes b).1 h
    rw [a,c,e,if_pos short,one_mul]
    split_ifs <;> omega
  · obtain ⟨a,_,c,e⟩:=(lanes b).2.1 h
    rw [a,c,e,if_pos short,one_mul]
    split_ifs <;> omega

private theorem odd_lane {b : ℕ} (odd : Odd b) : positive b ∨ negative b := by
  have bo:=Nat.odd_iff.mp odd
  unfold positive negative
  omega

/-- Even after both square lanes are combined, the (2,6) and (4,4) states
remain indistinguishable at every odd numerator below 2D. -/
theorem odd_sites {D b : ℕ} (pos : 0<D) (div : 16∣D) (short : b<4*D) (odd : Odd b) :
    raw D 2 b≠raw D 4 b ↔ 2*D≤b := by
  have e : distance 2 b=2 ∧ distance 4 b=4 := by
    rcases odd_lane odd with h|h
    · have t:=(lanes b).1 h; exact ⟨t.2.1,t.2.2.2⟩
    · have t:=(lanes b).2.1 h; exact ⟨t.2.1,t.2.2.2⟩
  rw [expose pos div (by decide : 2≤8) short, expose pos div (by decide : 4≤8) short,
    e.1,e.2,if_pos short]
  split_ifs <;> omega

/-- The two unequal-ending states (1,7) and (3,5) agree at all even sites.
Their difference is precisely the odd part of the middle band [D,3D). -/
theorem all_sites {D b : ℕ} (pos : 0<D) (div : 16∣D) (short : b<4*D) :
    raw D 1 b≠raw D 3 b ↔ Odd b ∧ D≤b ∧ b<3*D := by
  rw [expose pos div (by decide : 1≤8) short,expose pos div (by decide : 3≤8) short]
  by_cases odd : Odd b
  · rcases odd_lane odd with h|h
    · have t:=(lanes b).1 h
      rw [t.1,t.2.2.1,one_mul]
      simp only [odd,true_and]
      split_ifs <;> omega
    · have t:=(lanes b).2.1 h
      rw [t.1,t.2.2.1,one_mul]
      simp only [odd,true_and]
      split_ifs <;> omega
  · rw [(lanes b).2.2 (Nat.not_odd_iff_even.mp odd)]
    simp [odd]

/-- The least eligible numerator where two words differ. -/
def First (v w : ℕ → ℕ) (eligible : ℕ → Prop) (k : ℕ) : Prop :=
  eligible k ∧ v k≠w k ∧ ∀ b<k,eligible b → v b=w b

private theorem first_threshold {v w : ℕ → ℕ} {eligible : ℕ → Prop} {h k m : ℕ}
    (inRange : k<m) (member : eligible k) (reached : h≤k)
    (gap : ∀ b<k,eligible b → b<h)
    (state : ∀ b<m,eligible b → (v b≠w b ↔ h≤b)) : First v w eligible k := by
  refine ⟨member,(state k inRange member).mpr reached,?_⟩
  intro b bk sel
  by_contra ne
  exact (not_le.mpr (gap b bk sel)) ((state b (bk.trans inRange) sel).mp ne)

/-- Sharp first numerators for the original unequal-versus-equal pair on
each of the two square lanes. -/
theorem first_original {D : ℕ} (pos : 0<D) (div : 16∣D) :
    First (raw D 3) (raw D 4) positive (3*D+1) ∧
    First (raw D 3) (raw D 4) negative (D+3) ∧
    First (raw D 3) (raw D 4) Odd (D+3) := by
  have size:=Nat.le_of_dvd pos div
  constructor
  · apply first_threshold (h:=3*D) (m:=4*D) (by omega) (by dsimp [positive]; omega) (by omega)
    · intro b lt h; dsimp [positive] at h; omega
    · exact fun b hi h => ((positive_negative pos div hi).1 h).1
  constructor
  · apply first_threshold (h:=D) (m:=4*D) (by omega) (by dsimp [negative]; omega) (by omega)
    · intro b lt h; dsimp [negative] at h; omega
    · exact fun b hi h => ((positive_negative pos div hi).2 h).1
  · refine ⟨Nat.odd_iff.mpr (by omega),?_,?_⟩
    · have h : negative (D+3) := by dsimp [negative]; omega
      exact (((positive_negative pos div (by omega : D+3<4*D)).2 h).1).mpr (by omega)
    · intro b hb odd
      by_contra ne
      rcases odd_lane odd with h|h
      · have m:=(((positive_negative pos div (by omega : b<4*D)).1 h).1).mp ne
        omega
      · have m:=(((positive_negative pos div (by omega : b<4*D)).2 h).1).mp ne
        dsimp [negative] at h
        omega

/-- Each richer menu has its own lower-bound witness. The last one allows
every natural numerator, including the even numerators and zero. -/
theorem first_menus {D : ℕ} (pos : 0<D) (div : 16∣D) :
    First (raw D 1) (raw D 4) negative (3*D+3) ∧
    First (raw D 2) (raw D 4) Odd (2*D+1) ∧
    First (raw D 1) (raw D 3) (fun _ => True) (D+1) := by
  have size:=Nat.le_of_dvd pos div
  constructor
  · apply first_threshold (h:=3*D) (m:=4*D) (by omega) (by dsimp [negative]; omega) (by omega)
    · intro b lt h; dsimp [negative] at h; omega
    · exact fun b hi h => ((positive_negative pos div hi).2 h).2
  constructor
  · apply first_threshold (h:=2*D) (m:=4*D) (by omega) (Nat.odd_iff.mpr (by omega)) (by omega)
    · intro b lt h; have := Nat.odd_iff.mp h; omega
    · exact fun b hi h => odd_sites pos div hi h
  · refine ⟨trivial,(all_sites pos div (by omega : D+1<4*D)).mpr
      ⟨Nat.odd_iff.mpr (by omega),by omega,by omega⟩,?_⟩
    intro b hb _
    by_contra ne
    obtain ⟨odd,low,_⟩:=(all_sites pos div (by omega : b<4*D)).mp ne
    have := Nat.odd_iff.mp odd
    omega

/-- Allowing even numerators immediately distinguishes the original (3,5)
vs (4,4) example at b=2. The all-numerator lower bound uses (1,7) vs (3,5). -/
theorem even_control {D : ℕ} (pos : 0<D) (div : 16∣D) :
    First (raw D 3) (raw D 4) (fun _ => True) 2 := by
  have size:=Nat.le_of_dvd pos div
  have shape (a b : ℕ) (ha : a≤8) (hb : b≤2) := expose pos div ha (by omega : b<4*D)
  refine ⟨trivial,?_,?_⟩
  · rw [shape 3 2 (by decide) (by decide),shape 4 2 (by decide) (by decide)]
    norm_num [distance]
    omega
  · intro b hb _
    interval_cases b <;> rw [shape 3 _ (by decide) (by decide),shape 4 _ (by decide) (by decide)] <;>
      norm_num [distance] <;> split_ifs <;> omega

end PrimeFactors.DelayedGridSeparation
