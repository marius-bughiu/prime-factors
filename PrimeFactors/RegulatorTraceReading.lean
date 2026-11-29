import PrimeFactors.RealQuadraticClassFour
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Data.Real.Pi.Bounds

/-! # A trace reading of the ordinary class number times the regulator

All real numbers use the embedding in which the positive fundamental unit
exceeds one, including when it has norm minus one.
-/

namespace PrimeFactors.RegulatorTraceReading

/-- A root of a monic integral quadratic with constant term ±1. -/
def UnitTrace (x : ℝ) : Prop :=
  ∃ t s : ℤ, (s = 1 ∨ s = -1) ∧ x^2 = (t : ℝ)*x - s

/-- The defining generator property for positive units in a real quadratic
maximal order, expressed in its chosen real embedding. -/
structure Fundamental (K : IntermediateField ℚ ℝ) (ε : ℝ) : Prop where
  one_lt : 1 < ε
  mem : ε ∈ K
  unit : UnitTrace ε
  generates : ∀ x ∈ K, 1 < x → UnitTrace x → ∃ j : ℕ, x = ε^j

private theorem affine_power (t s : ℤ) (k : ℕ) :
    ∃ a b : ℤ, ∀ x : ℝ, x^2 = (t : ℝ)*x - s → x^k = a*x + b := by
  induction k with
  | zero => exact ⟨0,1,by simp⟩
  | succ k ih =>
    obtain ⟨a,b,h⟩ := ih
    refine ⟨a*t+b,-(a*s),?_⟩
    intro x hx
    rw [pow_succ,h x hx]
    push_cast
    linear_combination (a:ℝ)*hx

theorem unitTrace_pow {x : ℝ} (hx : UnitTrace x) (k : ℕ) : UnitTrace (x^k) := by
  obtain ⟨t,s,hs,hx⟩ := hx
  let y := (t:ℝ)-x
  have hy : y^2 = t*y-s := by dsimp [y]; linarith only [hx]
  have prod : x*y = s := by dsimp [y]; linarith only [hx]
  obtain ⟨a,b,rem⟩ := affine_power t s k
  have sum : x^k+y^k = (a*t+2*b:ℤ) := by
    rw [rem x hx,rem y hy]; dsimp [y]; push_cast; ring
  have mul : x^k*y^k = (s^k:ℤ) := by rw [←mul_pow,prod]; push_cast; rfl
  refine ⟨a*t+2*b,s^k,?_,?_⟩
  · rcases hs with rfl|rfl
    · left; simp
    · exact neg_one_pow_eq_or ..
  · rw [←sum,←mul]; ring

private theorem not_integer {x : ℝ} (gt : 1 < x) (hx : UnitTrace x) (z : ℤ) :
    x ≠ z := by
  rintro rfl
  obtain ⟨t,s,hs,h⟩ := hx
  have eq : z*(t-z)=s := by exact_mod_cast (show (z:ℝ)*((t:ℝ)-z) = s by linarith only [h])
  have two : (1:ℤ) < z := by exact_mod_cast gt
  have absz := congrArg Int.natAbs eq
  rw [Int.natAbs_mul] at absz
  have one : s.natAbs=1 := by rcases hs with rfl|rfl <;> decide
  have zd : z.natAbs ∣ 1 := ⟨(t-z).natAbs,by simpa [one] using absz.symm⟩
  have := Nat.dvd_one.mp zd
  omega

/-- The quadratic equation lets us recover field membership from a power
that is already in the field and cannot be an integer. -/
private theorem mem_of_pow {K : IntermediateField ℚ ℝ} {x : ℝ} {k : ℕ}
    (hx : UnitTrace x) (mem : x^k ∈ K) (irr : ∀ z : ℤ, x^k ≠ z) : x ∈ K := by
  obtain ⟨t,s,_,rel⟩ := hx
  obtain ⟨a,b,red⟩ := affine_power t s k
  have eq := red x rel
  have ne : (a:ℝ) ≠ 0 := by
    intro zero
    exact irr b (by simpa [zero] using eq)
  have recover : x = (x^k-(b:ℝ))/(a:ℝ) := (eq_div_iff ne).mpr (by linarith only [eq])
  rw [recover]
  exact K.div_mem (K.sub_mem mem (K.intCast_mem _)) (K.intCast_mem _)

private theorem exp_quot_pow {h k : ℕ} {ε : ℝ} (kp : 0 < k) (ep : 0 < ε) :
    Real.exp ((h:ℝ)*Real.log ε/k)^k = ε^h := by
  rw [←Real.exp_nat_mul,show (k:ℝ)*((h:ℝ)*Real.log ε/k) = h*Real.log ε by
    field_simp,Real.exp_nat_mul,Real.exp_log ep]

/-- A single exact real observation supplies the integer trace iff the
ordinary exponent h is divisible by k. The tested trace needs no field
membership oracle. -/
theorem exact_trace {K : IntermediateField ℚ ℝ} {ε : ℝ} (fund : Fundamental K ε)
    {h k : ℕ} (hp : 0 < h) (kp : 0 < k) :
    UnitTrace (Real.exp ((h:ℝ)*Real.log ε/k)) ↔ k ∣ h := by
  let x := Real.exp ((h:ℝ)*Real.log ε/k)
  have ep : 0 < ε := zero_lt_one.trans fund.one_lt
  have power : x^k = ε^h := exp_quot_pow kp ep
  constructor
  · intro hx
    have large : 1 < x := Real.one_lt_exp_iff.mpr
      (div_pos (mul_pos (by exact_mod_cast hp) (Real.log_pos fund.one_lt)) (by exact_mod_cast kp))
    have irrational := not_integer (one_lt_pow₀ fund.one_lt hp.ne') (unitTrace_pow fund.unit h)
    have inside : x ∈ K := mem_of_pow hx (power ▸ K.pow_mem fund.mem h) (power ▸ irrational)
    obtain ⟨j,hj⟩ := fund.generates x inside large hx
    have same := (pow_right_inj₀ ep fund.one_lt.ne').mp
      (show ε^(k*j) = ε^h by rw [Nat.mul_comm, pow_mul,←hj,power])
    exact ⟨j,same.symm⟩
  · rintro ⟨j,rfl⟩
    have posx : 0 ≤ x := (Real.exp_pos _).le
    have eq : x = ε^j := (pow_left_inj₀ posx (pow_nonneg ep.le _) kp.ne').mp
      (power.trans (by rw [Nat.mul_comm k j,pow_mul]))
    change UnitTrace x
    rw [eq]; exact unitTrace_pow fund.unit j

/-- Ordinary class number in the actual field ℚ(√(2pq)), on the branch
pq ≡ 1 modulo eight, under the repository's stated narrow-genus input. -/
theorem ordinary_four (genus : RealQuadraticClassFour.NarrowGenusInput) {p q : ℕ}
    (pp : p.Prime) (qp : q.Prime) (ne : p ≠ q) (po : p ≠ 2) (qo : q ≠ 2)
    (one : p*q%8 = 1) {ε : ℝ}
    (fund : Fundamental (SelectedSquareClassRank.realQuadratic (2*(p*q))) ε) :
    UnitTrace (Real.exp ((RealQuadraticClassFour.ordinary (p*q):ℝ)*Real.log ε/4)) ↔ p%8 ≠ 3 := by
  have hp : 0 < RealQuadraticClassFour.ordinary (p*q) := Fintype.card_pos
  exact (exact_trace fund hp (by decide : 0<4)).trans
    (RealQuadraticClassFour.four_iff genus pp qp ne po qo one)

/-- Written as an integer on either side of the positive root. -/
theorem trace_iff {x : ℝ} (pos : 0 < x) :
    UnitTrace x ↔ (∃ t : ℤ, x+x⁻¹ = t) ∨ (∃ t : ℤ, x-x⁻¹ = t) := by
  constructor
  · rintro ⟨t,s,hs,eq⟩
    rcases hs with rfl|rfl
    · left; refine ⟨t,?_⟩; field_simp; push_cast at eq; linarith only [eq]
    · right; refine ⟨t,?_⟩; field_simp; push_cast at eq; linarith only [eq]
  · rintro (⟨t,eq⟩|⟨t,eq⟩)
    · refine ⟨t,1,Or.inl rfl,?_⟩; field_simp at eq; push_cast; linarith only [eq]
    · refine ⟨t,-1,Or.inr rfl,?_⟩; field_simp at eq; push_cast; linarith only [eq]

/-- The exact real test in hyperbolic-function notation. -/
theorem hyperbolic_trace (z : ℝ) : UnitTrace (Real.exp z) ↔
    (∃ t : ℤ, 2*Real.cosh z = t) ∨ (∃ t : ℤ, 2*Real.sinh z = t) := by
  rw [trace_iff (Real.exp_pos _),
    show 2*Real.cosh z = Real.exp z + (Real.exp z)⁻¹ by rw [Real.cosh_eq,Real.exp_neg]; ring,
    show 2*Real.sinh z = Real.exp z - (Real.exp z)⁻¹ by rw [Real.sinh_eq,Real.exp_neg]; ring]

/-- A certified interval narrower than one regulator can contain at most
one log of a positive unit. The rounded test uses membership in the known
field, which is essential when testing a range of candidates. -/
theorem rounded_trace {K : IntermediateField ℚ ℝ} {ε : ℝ} (fund : Fundamental K ε)
    {h k : ℕ} (hp : 0 < h) {L U : ℝ}
    (lo : L ≤ (h:ℝ)*Real.log ε) (hi : (h:ℝ)*Real.log ε ≤ U)
    (width : U-L < Real.log ε) :
    (∃ x ∈ K, 1 < x ∧ UnitTrace x ∧ L ≤ (k:ℝ)*Real.log x ∧ (k:ℝ)*Real.log x ≤ U) ↔
      k ∣ h := by
  have rp := Real.log_pos fund.one_lt
  constructor
  · rintro ⟨x,inside,gt,hx,lo',hi'⟩
    obtain ⟨j,rfl⟩ := fund.generates x inside gt hx
    rw [Real.log_pow] at lo' hi'
    have low : (h:ℝ)-1 < ↑k*↑j := by
      apply lt_of_mul_lt_mul_right (a:=Real.log ε) _ rp.le
      linarith only [hi,lo',width]
    have high : ↑k*↑j < (h:ℝ)+1 := by
      apply lt_of_mul_lt_mul_right (a:=Real.log ε) _ rp.le
      linarith only [lo,hi',width]
    have a : h < k*j+1 := by exact_mod_cast (show (h:ℝ)<k*j+1 by linarith)
    have b : k*j < h+1 := by exact_mod_cast high
    exact ⟨j,by omega⟩
  · rintro ⟨j,rfl⟩
    have jp : j≠0 := by intro z; simp [z] at hp
    refine ⟨(ε^j : ℝ),K.pow_mem fund.mem j,one_lt_pow₀ fund.one_lt jp,unitTrace_pow fund.unit j,?_,?_⟩
    all_goals rw [Real.log_pow]; push_cast at lo hi; nlinarith only [lo,hi]

/-- The larger root in the integer order ℤ[√d], whose discriminant is 4d.
The norm sign and discriminant equation can be checked with integers. -/
def Candidate (d : ℕ) (x : ℝ) : Prop :=
  ∃ t y s : ℤ, 0 < y ∧ (s=1 ∨ s= -1) ∧ t^2-4*s = 4*(d:ℤ)*y^2 ∧
    2*x = t+2*(y:ℝ)*Real.sqrt d

private theorem coordinates (d : ℕ) (a b : ℤ) (j : ℕ) :
    ∃ u v : ℤ,
      ((a:ℝ)+b*Real.sqrt d)^j = u+v*Real.sqrt d ∧
      ((a:ℝ)-b*Real.sqrt d)^j = u-v*Real.sqrt d := by
  induction j with
  | zero => exact ⟨1,0,by simp⟩
  | succ j ih =>
    obtain ⟨u,v,plus,minus⟩ := ih
    refine ⟨u*a+v*b*d,u*b+v*a,?_,?_⟩
    · rw [pow_succ,plus]; push_cast
      linear_combination (v:ℝ)*b*(Real.sq_sqrt (Nat.cast_nonneg d))
    · rw [pow_succ,minus]; push_cast
      linear_combination (v:ℝ)*b*(Real.sq_sqrt (Nat.cast_nonneg d))

private theorem difference_squares (u v : ℝ) : (u+v)*(u-v)=u^2-v^2 := by ring

private theorem pow_candidate {d : ℕ} {a b s : ℤ} (sign : s=1 ∨ s= -1)
    (norm : a^2-(d:ℤ)*b^2=s) {ε : ℝ} (co : ε=(a:ℝ)+b*Real.sqrt d)
    (j : ℕ) (gt : 1 < ε^j) : Candidate d (ε^j) := by
  obtain ⟨u,v,plus,minus⟩ := coordinates d a b j
  rw [←co] at plus
  let y := ((a:ℝ)-b*Real.sqrt d)^j
  have prod : ε^j*y=(s^j:ℤ) := by
    dsimp [y]; rw [←mul_pow, co,difference_squares]
    have eq : (a:ℝ)^2-d*b^2 = s := by exact_mod_cast norm
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d),mul_comm ((b:ℝ)^2),eq,Int.cast_pow]
  have ss : s^j=1 ∨ s^j= -1 := by
    rcases sign with rfl|rfl
    · left; simp
    · exact neg_one_pow_eq_or ..
  have less : y < ε^j := by
    apply lt_of_not_ge
    intro hy
    have sq := mul_le_mul_of_nonneg_left hy (le_trans zero_le_one gt.le)
    rcases ss with e|e <;> rw [e] at prod <;> norm_num at prod <;> nlinarith only [sq,gt,prod]
  change y = _ at minus
  have vp : 0 < (v:ℝ)*Real.sqrt d := by linarith only [plus,minus,less]
  have pv : 0 < (v:ℝ) := pos_of_mul_pos_left vp (Real.sqrt_nonneg _)
  refine ⟨2*u,v,s^j,by exact_mod_cast pv,ss,?_,?_⟩
  · have sq : (u:ℝ)^2 - (d:ℝ)*(v:ℝ)^2 = (s^j:ℤ) := by
      rw [plus,minus,difference_squares,mul_pow,Real.sq_sqrt (Nat.cast_nonneg d)] at prod
      linarith only [prod]
    exact_mod_cast (show (2*(u:ℝ))^2-4*(s^j:ℤ) = 4*(d:ℝ)*(v:ℝ)^2 by linarith only [sq])
  · push_cast; linarith only [plus]

private theorem candidate_sound {d : ℕ} {x : ℝ} (candidate : Candidate d x) :
    x ∈ SelectedSquareClassRank.realQuadratic d ∧ UnitTrace x := by
  obtain ⟨t,y,s,_,sign,disc,co⟩ := candidate
  let K := SelectedSquareClassRank.realQuadratic d
  have root : Real.sqrt d ∈ K :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  constructor
  · have expr : x = (t+2*(y:ℝ)*Real.sqrt d)/2 := by linarith
    rw [expr]
    exact K.div_mem (K.add_mem (K.intCast_mem _) (K.mul_mem
      (K.mul_mem (K.natCast_mem 2) (K.intCast_mem _)) root)) (K.natCast_mem 2)
  · refine ⟨t,s,sign,?_⟩
    have eq : (t:ℝ)^2-4*s=4*d*(y:ℝ)^2 := by exact_mod_cast disc
    have sq : (2*x-(t:ℝ))^2=(2*y*Real.sqrt d)^2 := by
      rw [show 2*x-(t:ℝ)=2*y*Real.sqrt d by linarith only [co]]
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg d)] at sq
    linarith only [sq,eq]

/-- For d=2N with N odd squarefree, ℤ[√d] is the maximal order. Knowing
that the actual fundamental unit belongs to that order makes the rounded
reading an explicit integer-discriminant test. Its coordinates are used
in the proof, while the tested candidates depend only on d,k,L,U. -/
theorem rounded_coordinates {d : ℕ} {ε : ℝ}
    (fund : Fundamental (SelectedSquareClassRank.realQuadratic d) ε)
    {a b s : ℤ} (co : ε=(a:ℝ)+b*Real.sqrt d) (sign : s=1 ∨ s= -1)
    (norm : a^2-(d:ℤ)*b^2=s) {h k : ℕ} (hp : 0 < h) {L U : ℝ}
    (lo : L ≤ (h:ℝ)*Real.log ε) (hi : (h:ℝ)*Real.log ε ≤ U)
    (width : U-L < Real.log ε) :
    (∃ x : ℝ, 1 < x ∧ Candidate d x ∧ L ≤ (k:ℝ)*Real.log x ∧ (k:ℝ)*Real.log x ≤ U) ↔
    k ∣ h := by
  rw [←rounded_trace fund hp lo hi width]
  constructor
  · rintro ⟨x,gt,c,l,u⟩
    exact ⟨x,(candidate_sound c).1,gt,(candidate_sound c).2,l,u⟩
  · rintro ⟨x,inside,gt,unit,l,u⟩
    obtain ⟨j,eq⟩ := fund.generates x inside gt unit
    rw [eq] at gt
    exact ⟨ε^j,gt,pow_candidate sign norm co j gt,eq ▸ l,eq ▸ u⟩

/-- Replacing the regulator by a discriminant-only lower bound in the width
test is sound as soon as the fundamental unit is an integer-order unit. -/
theorem width_from_discriminant {d : ℕ} {ε : ℝ} {a b s : ℤ}
    (gt : 1 < ε) (co : ε=(a:ℝ)+b*Real.sqrt d) (sign : s=1 ∨ s= -1)
    (norm : a^2-(d:ℤ)*b^2=s) (dp : 0<d) :
    Real.log (2*Real.sqrt d-1) < Real.log ε := by
  have one := pow_candidate sign norm co 1 (by simpa using gt)
  rw [pow_one] at one
  obtain ⟨t,y,s',py,sg,di,form⟩ := one
  have lower : 1≤(y:ℝ) := by exact_mod_cast (show (1:ℤ)≤y by omega)
  have root : 1≤Real.sqrt d := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ)≤d by exact_mod_cast dp)
  have id : ε*(ε-2*y*Real.sqrt d)=s' := by
    have disc : (t:ℝ)^2-4*s'=4*d*(y:ℝ)^2 := by exact_mod_cast di
    have sq : (2*ε-2*y*Real.sqrt d)^2=(t:ℝ)^2 := by
      rw [show 2*ε-2*y*Real.sqrt d=t by linarith only [form]]
    linear_combination sq/4 + disc/4 - (y:ℝ)^2*(Real.sq_sqrt (Nat.cast_nonneg d))
  apply Real.log_lt_log (by linarith only [root])
  have yroot := mul_le_mul_of_nonneg_right lower (Real.sqrt_nonneg (d:ℝ))
  by_contra! bad
  have neg : ε-2*y*Real.sqrt d ≤ -1 := by linarith only [bad,yroot]
  have bound := mul_le_mul_of_nonneg_left neg (zero_lt_one.trans gt).le
  rcases sg with e|e <;> rw [e] at id <;> norm_num at id <;> linarith only [bound,id,gt]

/-- With log interval [a,b], every possible integer trace lies in this
common envelope, including both signs of the norm. -/
theorem envelope {a b z : ℝ} (lo : a≤z) (hi : z≤b) {t : ℤ}
    (trace : Real.exp z+Real.exp (-z)=t ∨ Real.exp z-Real.exp (-z)=t) :
    Real.exp a-Real.exp (-a) ≤ t ∧ (t:ℝ) ≤ Real.exp b+Real.exp (-a) := by
  have h₁ := Real.exp_le_exp.mpr lo
  have h₂ := Real.exp_le_exp.mpr hi
  have h₃ := Real.exp_le_exp.mpr (neg_le_neg lo)
  have h₄ := Real.exp_pos (-z)
  rcases trace with plus|minus <;> constructor <;> linarith

/-- The integer-trace envelope has width below one when the quotient log
has exponential-scale precision. At most one integer needs testing. -/
theorem one_candidate {a b : ℝ} (scale : (b-a)*Real.exp b ≤ 1/4)
    (large : Real.exp (-a) ≤ 1/4) {t u : ℤ}
    (tl : Real.exp a-Real.exp (-a)≤t) (tu : (t:ℝ)≤Real.exp b+Real.exp (-a))
    (ul : Real.exp a-Real.exp (-a)≤u) (uu : (u:ℝ)≤Real.exp b+Real.exp (-a)) :
    t=u := by
  have tangent := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a-b)) (Real.exp_pos b).le
  rw [←Real.exp_add,sub_add_cancel] at tangent
  have s : (t:ℝ)<(u:ℝ)+1 := by linarith
  have v : (u:ℝ)<(t:ℝ)+1 := by linarith
  have s' : t<u+1 := by exact_mod_cast s
  have v' : u<t+1 := by exact_mod_cast v
  omega

/-- The explicit reciprocal L-value inequality of Lamzouri, Li and
Soundararajan, Theorem 1.5. It applies under Dirichlet GRH to a primitive
character of conductor D at least 10^10. Here V is its positive real L(1).
The Lean lemma below assumes this precise analytic inequality. -/
noncomputable def LLS (D V : ℝ) : Prop :=
  1/V ≤ (12*Real.exp Real.eulerMascheroniConstant/Real.pi^2)*
    (Real.log (Real.log D)-Real.log 2+1/2+1/Real.log (Real.log D)+
      14*Real.log (Real.log D)/Real.log D)

/-- Exact width implies both the conductor size threshold and the coarse
positive lower bound for L(1,χ_D). -/
theorem lls_at_width {D V : ℝ} (lower : (2:ℝ)^2050≤D) (upper : D<(2:ℝ)^2051)
    (vp : 0<V) (estimate : LLS D V) : 10^10≤D ∧ 1/20<V := by
  have small := Real.log_le_log (show (0:ℝ)<2^2050 by positivity) lower
  have bd := Real.log_lt_log (lt_of_lt_of_le (by positivity : (0:ℝ)<2^2050) lower) upper
  rw [Real.log_pow] at small bd
  have twolo := Real.log_two_gt_d9
  have twohi := Real.log_two_lt_d9
  have dl : (2:ℝ)^10≤Real.log D := by norm_num at small ⊢; linarith
  have du : Real.log D≤(2:ℝ)^11 := by norm_num at bd ⊢; linarith
  have ll := Real.log_le_log (by positivity : (0:ℝ)<2^10) dl
  have lu := Real.log_le_log (lt_of_lt_of_le (by positivity : (0:ℝ)<2^10) dl) du
  rw [Real.log_pow] at ll lu
  have low : 6 ≤ Real.log (Real.log D) := by norm_num at ll; linarith
  have high : Real.log (Real.log D) ≤ 77/10 := by norm_num at lu; linarith
  have inv : 1/Real.log (Real.log D)≤1/6 := by
    exact one_div_le_one_div_of_le (by norm_num) low
  have tail : 14*Real.log (Real.log D)/Real.log D ≤ 1/8 := by
    apply (div_le_iff₀ (lt_of_lt_of_le (by positivity) dl)).mpr
    norm_num at dl; linarith only [dl,high]
  have bracket : Real.log (Real.log D)-Real.log 2+1/2+1/Real.log (Real.log D)+
      14*Real.log (Real.log D)/Real.log D < 8 := by linarith
  have gamma : Real.exp Real.eulerMascheroniConstant < 2 :=
    (Real.exp_lt_exp.mpr (Real.eulerMascheroniConstant_lt_two_thirds.trans
      (by linarith only [twolo]))).trans_eq (Real.exp_log (by norm_num))
  have pref : 12*Real.exp Real.eulerMascheroniConstant/Real.pi^2 ≤ 5/2 := by
    apply (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
    nlinarith only [Real.pi_gt_d2, gamma, sq_nonneg (Real.pi-3.14)]
  have up : 1/V < 20 := by
    apply lt_of_le_of_lt estimate
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_left bracket (by positivity))
    linarith only [pref]
  constructor
  · exact le_trans (by norm_num) lower
  · have := (div_lt_iff₀ vp).mp up; linarith

private theorem trace_lower {C : ℝ} {b : ℕ} {t : ℤ}
    (large : ((b:ℝ)+1)*Real.log 2 < C/4) (pos : 0 < C/4)
    (trace : Real.exp (C/4)+Real.exp (-(C/4))=t ∨ Real.exp (C/4)-Real.exp (-(C/4))=t) :
    (2:ℝ)^b < (t:ℝ) := by
  have exp := Real.exp_lt_exp.mpr large
  rw [add_mul,one_mul,Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num)] at exp
  have inv := Real.exp_le_one_iff.mpr (neg_nonpos.mpr pos.le)
  have basic : (1:ℝ)≤2^b := one_le_pow₀ (by norm_num)
  rcases trace with plus|minus
  · linarith only [exp,basic,plus,Real.exp_pos (-(C/4))]
  · linarith only [exp,inv,basic,minus]

/-- Under the real class-number formula and the stated primitive-character
estimate, any successful explicit fourth-root trace exceeds a binary
word with 2^1018 bits. No claim on compressed representations is made. -/
theorem full_size_trace {N : ℕ} (lower : 2^2047 ≤ N) (upper : N < 2^2048)
    {C V : ℝ} (vp : 0<V) (formula : C=Real.sqrt (8*(N:ℝ))*V/2)
    (estimate : LLS (8*(N:ℝ)) V) {t : ℤ}
    (trace : Real.exp (C/4)+Real.exp (-(C/4))=t ∨ Real.exp (C/4)-Real.exp (-(C/4))=t) :
    (2:ℝ)^(2^1018:ℕ) < (t:ℝ) := by
  have lo : (2:ℝ)^2050 ≤ 8*(N:ℝ) := by
    exact_mod_cast (show 2^2050 ≤ 8*N by omega)
  have hi : 8*(N:ℝ) < (2:ℝ)^2051 := by
    exact_mod_cast (show 8*N < 2^2051 by omega)
  have v := (lls_at_width lo hi vp estimate).2
  have sq : (2:ℝ)^1025 ≤ Real.sqrt (8*(N:ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    convert lo using 1
    norm_num
  have size : (2:ℝ)^1025/40<C := by
    rw [formula]
    have prod := mul_lt_mul_of_pos_left v (by positivity : (0:ℝ)<2^1025)
    linarith only [prod,mul_le_mul_of_nonneg_right sq vp.le]
  let b := (2^1018:ℕ)
  have blog : ((b:ℝ)+1)*Real.log 2 < C/4 := by
    have lg := mul_lt_mul_of_pos_left Real.log_two_lt_d9
      (show 0<(b:ℝ)+1 by positivity)
    have num : ((b:ℝ)+1)*0.6931471808 ≤ (2:ℝ)^1025/160 := by norm_num [b]
    linarith only [size,lg,num]
  exact trace_lower blog (by linarith only [size,show (0:ℝ)<2^1025/40 by positivity]) trace

/-- In the actual field for conductor 8N, a successful divisibility reading
requires at least one integer of the stated size in ordinary binary. -/
theorem ordinary_trace_height {N : ℕ} (lower : 2^2047 ≤ N) (upper : N < 2^2048)
    {ε : ℝ} (fund : Fundamental (SelectedSquareClassRank.realQuadratic (2*N)) ε)
    (divides : 4 ∣ RealQuadraticClassFour.ordinary N) {V : ℝ} (vp : 0 < V)
    (formula : (RealQuadraticClassFour.ordinary N:ℝ)*Real.log ε = Real.sqrt (8*(N:ℝ))*V/2)
    (estimate : LLS (8*(N:ℝ)) V) :
    let z := (RealQuadraticClassFour.ordinary N:ℝ)*Real.log ε/4
    ∃ t : ℤ, (Real.exp z + Real.exp (-z) = t ∨ Real.exp z - Real.exp (-z) = t) ∧
      (2:ℝ)^(2^1018:ℕ) < (t:ℝ) := by
  dsimp only
  have hp : 0 < RealQuadraticClassFour.ordinary N := Fintype.card_pos
  obtain hx := (trace_iff (Real.exp_pos _)).mp ((exact_trace fund hp (by decide)).mpr divides)
  simp only [←Real.exp_neg] at hx
  rcases hx with ⟨t,h⟩|⟨t,h⟩
  · exact ⟨t,Or.inl h,full_size_trace lower upper vp formula estimate (Or.inl h)⟩
  · exact ⟨t,Or.inr h,full_size_trace lower upper vp formula estimate (Or.inr h)⟩

end PrimeFactors.RegulatorTraceReading
