import PrimeFactors.QuotientStripTraceWidth
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Width of an adaptively weighted trace on a supplied ratio interval

Choosing primitive integer weights near the endpoint secant bounds the full
real trace diameter. The choice uses only the ratio interval and the specified
denominator budget. Inward rounding also bounds its integer enclosure.
-/

namespace PrimeFactors.QuotientStripAdaptiveTrace
open QuotientStripTraceWidth

/-- Normalized trace at t=K/x. -/
noncomputable def profile (a b t : ℝ) := a/t+b*t

/-- Deviation of the reciprocal curve from its endpoint chord. -/
noncomputable def defect (u v t : ℝ) := (t-u)*(v-t)/t

/-- Split the normalized trace into its secant term and the chord defect. -/
theorem profile_id {u v t : ℝ} (a b : ℝ) (tp : 0<t) :
    profile a b t=b*(u+v)+(a-b*u*v)/t-b*defect u v t := by
  unfold profile defect
  field_simp
  ring

/-- The chord defect is nonnegative and bounded uniformly on the arc. -/
theorem defect_bounds {u v t : ℝ} (up : 0<u) (ut : u≤t) (tv : t≤v) :
    0≤defect u v t ∧ defect u v t≤(v-u)^2/(4*u) := by
  have tp := up.trans_le ut
  have nn := mul_nonneg (sub_nonneg.mpr ut) (sub_nonneg.mpr tv)
  have sq : (t-u)*(v-t)≤(v-u)^2/4 := by nlinarith only [sq_nonneg (2*t-u-v)]
  unfold defect
  refine ⟨div_nonneg nn tp.le,?_⟩
  calc
    _ ≤ ((v-u)^2/4)/t := div_le_div_of_nonneg_right sq tp.le
    _ ≤ ((v-u)^2/4)/u := div_le_div_of_nonneg_left (by positivity) up ut
    _ = _ := by ring

/-- The exact range of the chord defect includes zero at both ends and its
real maximum at the geometric mean of the endpoints. -/
theorem exact_chord_defect {u v : ℝ} (up : 0<u) (order : u≤v) :
    let r := Real.sqrt u*Real.sqrt v
    r∈Set.Icc u v ∧
    (r-u)*(v-r)/r=(Real.sqrt v-Real.sqrt u)^2 ∧
    ∀ t ∈ Set.Icc u v, (t-u)*(v-t)/t≤(Real.sqrt v-Real.sqrt u)^2 := by
  let p := Real.sqrt u
  let q := Real.sqrt v
  have ps : p^2=u := Real.sq_sqrt up.le
  have qs : q^2=v := Real.sq_sqrt (up.le.trans order)
  have pp : 0<p := Real.sqrt_pos.mpr up
  have qp : 0<q := Real.sqrt_pos.mpr (up.trans_le order)
  have pq : p≤q := Real.sqrt_le_sqrt order
  have eq {t : ℝ} (tp : 0<t) :
      ((q-p)^2-(t-u)*(v-t)/t)*t=(t-p*q)^2 := by
    rw [←ps,←qs]
    field_simp
    ring
  have a := eq (mul_pos pp qp)
  have inside : p*q∈Set.Icc u v := by
    rw [←ps,←qs,pow_two,pow_two]
    exact ⟨mul_le_mul_of_nonneg_left pq pp.le,mul_le_mul_of_nonneg_right pq qp.le⟩
  refine ⟨inside,?_,?_⟩
  · change (p*q-u)*(v-p*q)/(p*q)=(q-p)^2
    rw [sub_self,zero_pow (by decide)] at a
    linarith only [sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_right (mul_pos pp qp).ne')]
  · intro t ht
    have tp := up.trans_le ht.1
    have nn : 0≤((q-p)^2-(t-u)*(v-t)/t)*t := (sq_nonneg _).trans_eq (eq tp).symm
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left nn tp)

/-- This bound keeps the full unrounded real endpoints. -/
theorem secant_bound {a b u v E s t : ℝ} (up : 0<u) (bp : 0≤b)
    (us : u≤s) (sv : s≤v) (ut : u≤t) (tv : t≤v)
    (tol : |a-b*(u*v)|≤E) :
    |(a/s+b*s)-(a/t+b*t)|≤E*(1/u-1/v)+b*((v-u)^2/(4*u)) := by
  have sp := up.trans_le us
  have tp := up.trans_le ut
  have rls := one_div_le_one_div_of_le sp sv
  have rhs := one_div_le_one_div_of_le up us
  have rlt := one_div_le_one_div_of_le tp tv
  have rht := one_div_le_one_div_of_le up ut
  have inv : |1/s-1/t|≤1/u-1/v := by rw [abs_le]; constructor <;> linarith
  obtain ⟨sn,sb⟩ := defect_bounds up us sv
  obtain ⟨tn,tb⟩ := defect_bounds up ut tv
  have curve : |defect u v s-defect u v t|≤(v-u)^2/(4*u) := by
    rw [abs_le]; constructor <;> linarith
  have identity : (a/s+b*s)-(a/t+b*t) =
      (a-b*(u*v))*(1/s-1/t)-b*(defect u v s-defect u v t) := by
    change profile a b s-profile a b t=_
    rw [profile_id (u:=u) (v:=v) a b sp,profile_id (u:=u) (v:=v) a b tp]
    ring
  rw [identity]
  calc
    _ ≤ |(a-b*(u*v))*(1/s-1/t)|+|b*(defect u v s-defect u v t)| := abs_sub ..
    _ ≤ _ := by
      rw [abs_mul,abs_mul,abs_of_nonneg bp]
      exact add_le_add (mul_le_mul tol inv (abs_nonneg _) ((abs_nonneg _).trans tol))
        (mul_le_mul_of_nonneg_left curve bp)

/-- The secant slope uv is the unique ratio a/b giving equal endpoint
values on a nondegenerate arc. -/
theorem equal_endpoints {u v : ℝ} (up : 0<u) (uv : u<v) (a b : ℝ) :
    a/u+b*u=a/v+b*v ↔ a=b*(u*v) := by
  have vp := up.trans uv
  have identity : ((a/u+b*u)-(a/v+b*v))*(u*v)=(v-u)*(a-b*(u*v)) := by
    field_simp
    ring
  constructor
  · intro same
    rw [same,sub_self,zero_mul] at identity
    exact sub_eq_zero.mp ((mul_eq_zero.mp identity.symm).resolve_left (sub_ne_zero.mpr uv.ne'))
  · intro same
    rw [same,sub_self,mul_zero] at identity
    rw [same]
    exact sub_eq_zero.mp ((mul_eq_zero.mp identity).resolve_right (mul_ne_zero up.ne' vp.ne'))

/-- The Dirichlet denominator bound can be imposed on primitive positive weights.
The numerator lies between b and 2b, even when θ equals an endpoint. -/
theorem positive_dirichlet {θ : ℝ} (one : 1≤θ) (two : θ≤2) {B : ℕ} (budget : 0<B) :
    ∃ a b : ℕ, 0<b ∧ b≤B ∧ b≤a ∧ a≤2*b ∧ a.Coprime b ∧
      |(a:ℝ)-b*θ|≤1/((B:ℝ)+1) := by
  obtain ⟨q,near,cap⟩ := Real.exists_rat_abs_sub_le_and_den_le θ budget
  have qp : (0:ℝ)<q.den := by exact_mod_cast q.pos
  have qp' : (1:ℝ)≤q.den := by exact_mod_cast q.pos
  have pos : (0:ℝ)<(B:ℝ)+1 := by positivity
  have bn : (1:ℝ)≤B := by exact_mod_cast budget
  have rat : (q:ℝ)*q.den=q.num := by rw [Rat.cast_def,div_mul_cancel₀ _ qp.ne']
  have err : |(q.num:ℝ)-q.den*θ|≤1/((B:ℝ)+1) := by
    rw [←rat,mul_comm (q.den:ℝ) θ,←sub_mul]
    rw [abs_mul,abs_of_pos qp,abs_sub_comm]
    rw [←le_div_iff₀ qp,div_div]
    exact near
  have tiny : (1:ℝ)/((B:ℝ)+1)<1 := (div_lt_one pos).mpr (by linarith)
  have ne := err.trans_lt tiny
  have lb := mul_le_mul_of_nonneg_left one qp.le
  have ub := mul_le_mul_of_nonneg_left two qp.le
  have low : (q.den:ℤ)≤q.num := by
    have h : (q.den:ℝ)<q.num+1 := by linarith only [(abs_lt.mp ne).1,lb]
    have : (q.den:ℤ)<q.num+1 := by exact_mod_cast h
    omega
  have high : q.num≤2*(q.den:ℤ) := by
    have h : (q.num:ℝ)<2*q.den+1 := by linarith only [(abs_lt.mp ne).2,ub]
    have : q.num<2*(q.den:ℤ)+1 := by exact_mod_cast h
    omega
  have nn : 0≤q.num := (Int.natCast_nonneg _).trans low
  have nc := Int.toNat_of_nonneg nn
  refine ⟨q.num.toNat,q.den,q.pos,cap,?_,?_,?_,?_⟩
  · omega
  · omega
  · have red := q.reduced
    have hn := Int.natAbs_of_nonneg nn
    rwa [show q.num.toNat=q.num.natAbs by omega]
  · have num : (q.num.toNat:ℝ)=q.num := by exact_mod_cast nc
    rwa [num]

private theorem bound_coefficients {u v : ℝ} (one : 1≤u) (order : u≤v) :
    1/u-1/v≤(v^2-u^2)/2 ∧ (v-u)^2/(4*u)≤(v^2-u^2)^2/16 := by
  have up : 0<u := by linarith
  have vp := up.trans_le order
  have diff : 0≤v-u := sub_nonneg.mpr order
  have den : 1≤u*v := by
    simpa using mul_le_mul one (one.trans order) (by norm_num : (0:ℝ)≤1) up.le
  have small : 2*(v-u)≤v^2-u^2 := by nlinarith only [mul_nonneg diff (show 0≤u+v-2 by linarith)]
  have id : 1/u-1/v=(v-u)/(u*v) := by field_simp
  constructor
  · rw [id]
    linarith only [div_le_self diff den,small]
  · have squared := pow_le_pow_left₀ (by positivity : 0≤2*(v-u)) small 2
    have raw : (v-u)^2/(4*u)≤(v-u)^2/4 := by
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
      linarith
    linarith only [squared,raw]

/-- One reduced row, chosen using only the ratio endpoints and denominator
budget, works for every positive scale and every pair of real arc points. -/
theorem chosen {lo hi : ℝ} (one : 1≤lo) (order : lo≤hi) (two : hi≤2)
    {B : ℕ} (budget : 0<B) :
    ∃ a b : ℕ, 0<b ∧ b≤B ∧ b≤a ∧ a≤2*b ∧ a.Coprime b ∧
      ∀ (K : ℝ), 0<K → ∀ x ∈ Set.Icc (K/Real.sqrt hi) (K/Real.sqrt lo),
      ∀ y ∈ Set.Icc (K/Real.sqrt hi) (K/Real.sqrt lo),
      |trace K a b x-trace K a b y|≤
       K*((hi-lo)/(2*((B:ℝ)+1))+(B:ℝ)*(hi-lo)^2/16) := by
  let u := Real.sqrt lo
  let v := Real.sqrt hi
  have ur : 1≤u := Real.le_sqrt_of_sq_le (by simpa using one)
  have up : 0<u := by linarith
  have uv : u≤v := Real.sqrt_le_sqrt order
  have vp := up.trans_le uv
  have ulo : u^2=lo := Real.sq_sqrt (by linarith)
  have vhi : v^2=hi := Real.sq_sqrt (by linarith)
  have usv : 1≤u*v := by
    simpa using mul_le_mul ur (ur.trans uv) (by norm_num : (0:ℝ)≤1) up.le
  have v2 : u*v≤2 := by nlinarith only [mul_le_mul_of_nonneg_right uv vp.le,vhi,two]
  obtain ⟨a,b,bp,cap,ab,ba,co,tol⟩ := positive_dirichlet usv v2 budget
  refine ⟨a,b,bp,cap,ab,ba,co,?_⟩
  intro K kp
  have coords (x : ℝ) (h : x∈Set.Icc (K/v) (K/u)) :
      u≤K/x ∧ K/x≤v ∧
      trace K a b x=K*((a:ℝ)/(K/x)+(b:ℝ)*(K/x)) := by
    have xp := (div_pos kp vp).trans_le h.1
    have left := (le_div_iff₀ up).mp h.2
    have right := (div_le_iff₀ vp).mp h.1
    refine ⟨(le_div_iff₀ xp).2 (by linarith),(div_le_iff₀ xp).2 (by linarith),?_⟩
    unfold trace
    field_simp; ring
  intro x hx y hy
  obtain ⟨ux,xv,xx⟩ := coords x hx
  obtain ⟨uy,yv,yy⟩ := coords y hy
  have bound := secant_bound up (by positivity : 0≤(b:ℝ)) ux xv uy yv tol
  obtain ⟨ds,cs⟩ := bound_coefficients ur uv
  rw [ulo,vhi] at ds cs
  have bc : (b:ℝ)≤B := by exact_mod_cast cap
  have bn : (0:ℝ)≤B := by positivity
  have dn : 0≤(v-u)^2/(4*u) := by positivity
  have slopes := mul_le_mul_of_nonneg_left ds (by positivity : (0:ℝ)≤1/((B:ℝ)+1))
  have curves := mul_le_mul bc cs dn bn
  rw [xx,yy,←mul_sub,abs_mul,abs_of_pos kp]
  apply mul_le_mul_of_nonneg_left _ kp.le
  calc
    _ ≤ _ := bound
    _ ≤ (1/((B:ℝ)+1))*((hi-lo)/2)+(B:ℝ)*((hi-lo)^2/16) := add_le_add slopes curves
    _ = _ := by field_simp; ring

/-- Passing to the interval whose two coordinate endpoints are inward-rounded
to integers and then rounding both trace bounds inward preserves an upper
diameter bound, including the empty-interval convention. -/
theorem rounded_of_pairwise {K lo hi R : ℝ} {a b : ℕ} (rn : 0≤R)
    (arc : ∀ x ∈ Set.Icc (K/Real.sqrt hi) (K/Real.sqrt lo),
      ∀ y ∈ Set.Icc (K/Real.sqrt hi) (K/Real.sqrt lo),
      |trace K a b x-trace K a b y|≤R) :
    (upperTrace K lo hi a b:ℝ)-
      (lowerTrace K lo hi a b:ℝ)≤R := by
  let V := values K lo hi a b
  change (⌊sSup V⌋:ℝ)-(⌈sInf V⌉:ℝ)≤R
  by_cases non : V.Nonempty
  · have lift {x : ℝ}
        (h : x∈Set.Icc (firstX K hi:ℝ) (lastX K lo:ℝ)) :
        x∈Set.Icc (K/Real.sqrt hi) (K/Real.sqrt lo) := ⟨(Int.le_ceil _).trans h.1,h.2.trans (Int.floor_le _)⟩
    have pair {z w : ℝ} (hz : z∈V) (hw : w∈V) : z-w≤R := by
      obtain ⟨x,hx,rfl⟩ := hz
      obtain ⟨y,hy,rfl⟩ := hw
      exact (le_abs_self _).trans (arc x (lift hx) y (lift hy))
    have bound : sSup V≤sInf V+R := by
      apply csSup_le non
      intro z hz
      have lb : z-R≤sInf V := by
        apply le_csInf non
        intro w hw
        linarith only [pair hz hw]
      linarith only [lb]
    linarith only [bound,Int.floor_le (sSup V),Int.le_ceil (sInf V)]
  · have empty : V=∅ := Set.not_nonempty_iff_eq_empty.mp non
    simp [empty,rn]

/-- The floor in the denominator budget does not worsen the constant, because
the Dirichlet error uses B+1 and the curvature term uses B. -/
theorem optimized {lo hi : ℝ} (one : 1≤lo) (order : lo<hi) (two : hi≤2) :
    ∃ a b : ℕ, 0<b ∧ b≤⌊2/Real.sqrt (hi-lo)⌋₊ ∧ b≤a ∧ a≤2*b ∧ a.Coprime b ∧
      ∀ (K : ℝ), 0<K → ∀ x ∈ Set.Icc (K/Real.sqrt hi) (K/Real.sqrt lo),
      ∀ y ∈ Set.Icc (K/Real.sqrt hi) (K/Real.sqrt lo),
      |trace K a b x-trace K a b y|≤
        3*K*(hi-lo)*Real.sqrt (hi-lo)/8 := by
  let δ := hi-lo
  have dp : 0<δ := sub_pos.mpr order
  let t := Real.sqrt δ
  have tp : 0<t := Real.sqrt_pos.mpr dp
  have ts : t^2=δ := Real.sq_sqrt dp.le
  have tone : t≤1 := (Real.sqrt_le_iff).2 ⟨by norm_num,by dsimp [δ]; linarith only [one,two]⟩
  let B := ⌊2/t⌋₊
  have low : 1≤2/t := (le_div_iff₀ tp).2 (by linarith)
  have bn : 0<B := Nat.le_floor (by simpa using low)
  have left : (B:ℝ)*t≤2 := (le_div_iff₀ tp).mp (Nat.floor_le (by positivity))
  have right : 2<((B:ℝ)+1)*t := (div_lt_iff₀ tp).mp (Nat.lt_floor_add_one (2/t))
  have den : 0<2*((B:ℝ)+1) := by positivity
  have e : δ/(2*((B:ℝ)+1))≤δ*t/4 := by
    have h : 1/(2*((B:ℝ)+1))≤t/4 := (div_le_iff₀ den).2 (by nlinarith only [right.le])
    calc
      _ = δ*(1/(2*((B:ℝ)+1))) := by ring
      _ ≤ δ*(t/4) := mul_le_mul_of_nonneg_left h dp.le
      _ = _ := by ring
  have c : (B:ℝ)*δ^2/16≤δ*t/8 := by
    rw [←ts]
    nlinarith only [mul_le_mul_of_nonneg_right left (show 0≤t^3 by positivity)]
  obtain ⟨a,b,bp,cap,ab,ba,co,arc⟩ := chosen one order.le two bn
  refine ⟨a,b,bp,cap,ab,ba,co,?_⟩
  intro K kp x hx y hy
  apply (arc K kp x hx y hy).trans
  change K*(δ/(2*((B:ℝ)+1))+B*δ^2/16)≤3*K*δ*t/8
  calc
    _ ≤ K*(δ*t/4+δ*t/8) := mul_le_mul_of_nonneg_left (add_le_add e c) kp.le
    _ = _ := by ring

/-- Given fixed width and scale bounds, the same row bounds the full real
trace diameter and the span of the integer enclosure. -/
theorem capped {lo hi Kmax Δ R : ℝ} (one : 1≤lo) (order : lo≤hi) (two : hi≤2)
    (narrow : hi-lo≤Δ) {B : ℕ} (bp : 0<B) (rp : 0<R)
    (bound : Δ/(2*((B:ℝ)+1))+B*Δ^2/16≤R) :
    ∃ a b : ℕ, 0<b ∧ b≤B ∧ b≤a ∧ a≤2*B ∧ a.Coprime b ∧
      ∀ (K : ℝ), 0<K → K<Kmax →
        (∀ x ∈ Set.Icc (K/Real.sqrt hi) (K/Real.sqrt lo),
         ∀ y ∈ Set.Icc (K/Real.sqrt hi) (K/Real.sqrt lo),
         |trace K a b x-trace K a b y|<Kmax*R) ∧
        (upperTrace K lo hi a b:ℝ)-(lowerTrace K lo hi a b:ℝ)<Kmax*R := by
  obtain ⟨a,b,bpos,cap,ab,ba,co,arc⟩ := chosen one order two bp
  refine ⟨a,b,bpos,cap,ab,ba.trans (Nat.mul_le_mul_left 2 cap),co,?_⟩
  have sq := pow_le_pow_left₀ (sub_nonneg.mpr order) narrow 2
  have approx := div_le_div_of_nonneg_right narrow (by positivity : 0≤2*((B:ℝ)+1))
  have curvature := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sq
    (by positivity : (0:ℝ)≤B)) (by norm_num : (0:ℝ)≤16)
  intro K kp size
  have arcBound : ∀ x ∈ Set.Icc (K/Real.sqrt hi) (K/Real.sqrt lo),
      ∀ y ∈ Set.Icc (K/Real.sqrt hi) (K/Real.sqrt lo), |trace K a b x-trace K a b y|≤K*R :=
    fun x hx y hy => (arc K kp x hx y hy).trans
      (mul_le_mul_of_nonneg_left ((add_le_add approx curvature).trans bound) kp.le)
  have strict := mul_lt_mul_of_pos_right size rp
  exact ⟨fun x hx y hy => (arcBound x hx y hy).trans_lt strict,
    (rounded_of_pairwise (mul_nonneg kp.le rp.le) arcBound).trans_lt strict⟩

/-- All integer labels in the two inward-rounded trace endpoints. -/
noncomputable def enclosure (K lo hi : ℝ) (a b : ℕ) : Finset ℤ :=
  Finset.Icc (lowerTrace K lo hi a b) (upperTrace K lo hi a b)

/-- The weighted sum of an actual integer pair belongs to the enclosure
whenever its product and ratio meet the real arc specifications. -/
theorem factor_mem {K lo hi : ℝ} {p q : ℕ} (a b : ℕ) (kp : 0<K)
    (lp : 0<lo) (hp : 0<hi) (pp : 0<p) (prod : K^2=(p:ℝ)*q)
    (left : lo*p≤q) (right : (q:ℝ)≤hi*p) :
    ((a*p+b*q:ℕ):ℤ)∈enclosure K lo hi a b := by
  have pos : (0:ℝ)<p := by exact_mod_cast pp
  have lr := Real.sqrt_pos.mpr lp
  have hr := Real.sqrt_pos.mpr hp
  have lower : K/Real.sqrt hi≤p := by
    apply (div_le_iff₀ hr).2
    apply (sq_le_sq₀ kp.le (mul_nonneg pos.le hr.le)).mp
    rw [prod,mul_pow,Real.sq_sqrt hp.le]
    nlinarith only [mul_le_mul_of_nonneg_left right pos.le]
  have upper : (p:ℝ)≤K/Real.sqrt lo := by
    apply (le_div_iff₀ lr).2
    apply (sq_le_sq₀ (mul_nonneg pos.le lr.le) kp.le).mp
    rw [prod,mul_pow,Real.sq_sqrt lp.le]
    nlinarith only [mul_le_mul_of_nonneg_left left pos.le]
  have low : firstX K hi≤(p:ℤ) := Int.ceil_le.mpr (by simpa using lower)
  have high : (p:ℤ)≤lastX K lo := Int.le_floor.mpr (by simpa using upper)
  let V := values K lo hi a b
  have hit : ((a:ℝ)*p+b*q)∈V := by
    refine ⟨p,⟨by exact_mod_cast low,by exact_mod_cast high⟩,?_⟩
    unfold trace
    rw [prod]
    field_simp
    ring
  have start : 0<(firstX K hi:ℝ) := (div_pos kp hr).trans_le (Int.le_ceil _)
  have bottom : BddBelow V := by
    refine ⟨0,?_⟩
    rintro _ ⟨t,⟨tl,_⟩,rfl⟩
    have tp := start.trans_le tl
    unfold trace
    positivity
  have top : BddAbove V := by
    refine ⟨(a:ℝ)*lastX K lo+(b:ℝ)*K^2/(firstX K hi),?_⟩
    rintro _ ⟨t,⟨tl,th⟩,rfl⟩
    exact add_le_add (mul_le_mul_of_nonneg_left th (by positivity))
      (div_le_div_of_nonneg_left (by positivity) start tl)
  apply Finset.mem_Icc.mpr
  exact ⟨Int.ceil_le.mpr (by simpa using csInf_le bottom hit),
    Int.le_floor.mpr (by simpa using le_csSup top hit)⟩

set_option exponentiation.threshold 4096 in
/-- Any supplied interval of width at most 2⁻⁶⁸² admits one choice of
primitive weights for all scales below 2¹⁰²⁴. There is at most one integer
label. If factors satisfy the interval, their weighted sum is this label. -/
theorem dyadic_682 {lo hi : ℝ} (one : 1≤lo) (order : lo≤hi) (two : hi≤2)
    (narrow : hi-lo≤1/2^682) :
    ∃ a b : ℕ, 0<b ∧ b≤2^342 ∧ b≤a ∧ a≤2^343 ∧ a.Coprime b ∧
      ∀ (K : ℝ), 0<K → K<2^1024 →
        (∀ x ∈ Set.Icc (K/Real.sqrt hi) (K/Real.sqrt lo),
         ∀ y ∈ Set.Icc (K/Real.sqrt hi) (K/Real.sqrt lo), |trace K a b x-trace K a b y|<3/4) ∧
        (enclosure K lo hi a b).card≤1 ∧
        ∀ p q : ℕ, 0<p → K^2=(p:ℝ)*q → lo*p≤q → (q:ℝ)≤hi*p →
          enclosure K lo hi a b={((a*p+b*q:ℕ):ℤ)} := by
  obtain ⟨a,b,bp,cap,ab,ba,co,all⟩ := capped (Kmax:=2^1024) (B:=2^342)
    (R:=3/(4*2^1024)) one order two narrow (by positivity) (by positivity) (by norm_num)
  simp only [show (2:ℕ)*2^342=2^343 by norm_num,
    show (2:ℝ)^1024*(3/(4*2^1024))=3/4 by norm_num] at ba all
  refine ⟨a,b,bp,cap,ab,ba,co,?_⟩
  intro K kp size
  obtain ⟨arc,span⟩ := all K kp size
  have small : upperTrace K lo hi a b-lowerTrace K lo hi a b<1 := by
    exact_mod_cast (show (upperTrace K lo hi a b:ℝ)-(lowerTrace K lo hi a b:ℝ)<1 by linarith only [span])
  have card : (enclosure K lo hi a b).card≤1 := by rw [enclosure,Int.card_Icc]; omega
  refine ⟨arc,card,?_⟩
  intro p q pp prod left right
  have hit := factor_mem a b kp (by linarith only [one]) (by linarith only [one,order]) pp prod left right
  exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hit,fun z hz => Finset.card_le_one.mp card z hz _ hit⟩

set_option exponentiation.threshold 4096 in
/-- At double that width a single row still leaves at most two integer labels. -/
theorem dyadic_681 {lo hi : ℝ} (one : 1≤lo) (order : lo≤hi) (two : hi≤2)
    (narrow : hi-lo≤1/2^681) :
    ∃ a b : ℕ, 0<b ∧ b≤2^342 ∧ b≤a ∧ a≤2^343 ∧ a.Coprime b ∧
      ∀ (K : ℝ), 0<K → K<2^1024 →
        (∀ x ∈ Set.Icc (K/Real.sqrt hi) (K/Real.sqrt lo),
         ∀ y ∈ Set.Icc (K/Real.sqrt hi) (K/Real.sqrt lo), |trace K a b x-trace K a b y|<2) ∧
        (enclosure K lo hi a b).card≤2 := by
  obtain ⟨a,b,bp,cap,ab,ba,co,all⟩ := capped (Kmax:=2^1024) (B:=2^342)
    (R:=2/2^1024) one order two narrow (by positivity) (by positivity) (by norm_num)
  simp only [show (2:ℕ)*2^342=2^343 by norm_num,
    show (2:ℝ)^1024*(2/2^1024)=2 by norm_num] at ba all
  refine ⟨a,b,bp,cap,ab,ba,co,?_⟩
  intro K kp size
  obtain ⟨arc,span⟩ := all K kp size
  have small : upperTrace K lo hi a b-lowerTrace K lo hi a b<2 := by exact_mod_cast span
  refine ⟨arc,?_⟩
  rw [enclosure,Int.card_Icc]
  omega

end PrimeFactors.QuotientStripAdaptiveTrace
