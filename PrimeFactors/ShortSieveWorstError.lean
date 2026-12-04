import PrimeFactors.QuotientStripFareyRuns
import PrimeFactors.SmallCosetSlopeWitness

/-! # The worst error after denominators divisible by seven are excluded

All errors are the absolute projected remainder of a unit slope, prior to lifting
to a quadratic row. The calculations concern approximation on public lanes. -/
namespace PrimeFactors.ShortSieveWorstError

def Usable (T K s a t : ℤ) : Prop :=
  0<a ∧ a≤K ∧ ¬7 ∣ a ∧ 7*T ∣ a*s-t

def Minimum (T K s v : ℤ) : Prop :=
  (∃ a t, Usable T K s a t ∧ |t|=v) ∧ ∀ a t, Usable T K s a t → v≤|t|

private theorem seven_coprime {h : ℤ} (nz : ¬7 ∣ h) : IsCoprime 7 h :=
  ((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)).irreducible.isCoprime_or_dvd h).resolve_right nz

/-- The largest coefficient in the requested nonzero residue class is in the
last seven places of the cap. The construction uses a single inverse modulo 7. -/
theorem last_coefficient {K h : ℤ} (cap : 7≤K) (nz : ¬7 ∣ h) :
    ∃ A : ℤ, 0<A ∧ K-6≤A ∧ A≤K ∧ ¬7∣A ∧ 7∣h*A+1 ∧
      ∀ a : ℤ, a≤K → 7∣h*a+1 → a≤A := by
  obtain ⟨u,v,bez⟩ := seven_coprime nz
  let A := K-(K+v)%7
  have limits : K-6≤A ∧ A≤K := by dsimp [A]; omega
  have amod : (7:ℤ) ∣ A+v := ⟨(K+v)/7,by dsimp [A]; omega⟩
  obtain ⟨j,hj⟩ := amod
  have hit : (7:ℤ) ∣ h*A+1 := ⟨h*j+u,by linear_combination h*hj - bez⟩
  refine ⟨A,by omega,limits.1,limits.2,?_,hit,?_⟩
  · rintro ⟨k,hk⟩
    obtain ⟨i,hi⟩ := hit
    have eq : (1:ℤ)=7*(i-h*k) := by linear_combination hi-h*hk
    omega
  · intro a bound ha
    have both : (7:ℤ) ∣ h*(a-A) := by convert dvd_sub ha hit using 1; ring
    obtain ⟨x,hx⟩ := (seven_coprime nz).dvd_of_dvd_mul_left both
    omega

/-- Exact error on an oriented exceptional slope. The extremal coefficient is
the last admissible solution of `h*A≡−1 mod 7`. -/
theorem local_minimum {T K e h A : ℤ} (ep : 0<e) (short : e*K<T)
    (nz : ¬7 ∣ h) (apos : 0<A) (acap : A≤K) (au : ¬7∣A)
    (hit : 7∣h*A+1) (last : ∀ a : ℤ, a≤K → 7∣h*a+1 → a≤A) :
    Minimum T K (e+T*h) (T-e*A) := by
  have endpoint : e*A<T := (mul_le_mul_of_nonneg_left acap ep.le).trans_lt short
  have tp : 0<T := (mul_pos ep apos).trans endpoint
  constructor
  · obtain ⟨z,hz⟩ := hit
    exact ⟨A,e*A-T,⟨apos,acap,au,z,by linear_combination T*hz⟩,
      by rw [abs_of_nonpos (by omega)]; ring⟩
  · rintro a t ⟨ap,ak,unit,z,hz⟩
    let k := h*a-7*z
    have eq : t=e*a+T*k := by dsimp [k]; linear_combination -hz
    have notzero : k≠0 := by
      intro wrong
      have prod : (7:ℤ) ∣ h*a := ⟨z,by dsimp [k] at wrong; omega⟩
      exact unit ((seven_coprime nz).dvd_of_dvd_mul_left prod)
    have ea := (mul_le_mul_of_nonneg_left ak ep.le).trans_lt short
    have pos := mul_pos ep ap
    rcases lt_trichotomy k (-1) with neg|ne|nonneg
    · have small := mul_le_mul_of_nonneg_left (show k≤ -2 by omega) tp.le
      exact (show T-e*A ≤ -t by nlinarith only [eq,small,ea,mul_pos ep apos]).trans (neg_le_abs _)
    · have ah : (7:ℤ) ∣ h*a+1 := ⟨z,by dsimp [k] at ne; omega⟩
      have u := mul_le_mul_of_nonneg_left (last a ak ah) ep.le
      exact (show T-e*A ≤ -t by rw [eq,ne]; linarith).trans (neg_le_abs _)
    · have grow := mul_le_mul_of_nonneg_left (show 1≤k by omega) tp.le
      exact (show T-e*A ≤ t by nlinarith only [eq,grow,pos,mul_pos ep apos]).trans (le_abs_self _)

theorem reflect {T K s v : ℤ} (cert : Minimum T K (-s) v) : Minimum T K s v := by
  obtain ⟨⟨a,t,⟨ap,cap,unit,cong⟩,eq⟩,least⟩ := cert
  constructor
  · exact ⟨a,-t,⟨ap,cap,unit,by convert dvd_neg.mpr cong using 1; ring⟩,by simpa using eq⟩
  · rintro a t ⟨ap,cap,unit,cong⟩
    simpa using least a (-t) ⟨ap,cap,unit,by convert dvd_neg.mpr cong using 1; ring⟩

/-- Either orientation of the representative has its exact error within six
steps of `T−|e|K`. -/
theorem structured {T K e h : ℤ} (cap : 7≤K) (enz : e≠0) (short : |e| *K<T)
    (nz : ¬7∣h) : ∃ A : ℤ, K-6≤A ∧ A≤K ∧ Minimum T K (e+T*h) (T-|e| *A) := by
  rcases lt_or_gt_of_ne enz with en|ep
  · rw [abs_of_neg en] at short ⊢
    obtain ⟨A,ap,lo,hi,au,hit,last⟩ := last_coefficient cap (show ¬7∣ -h by simpa)
    refine ⟨A,lo,hi,reflect ?_⟩
    rw [show -(e+T*h)= -e+T*(-h) by ring]
    exact local_minimum (neg_pos.mpr en) short (by simpa using nz) ap hi au hit last
  · rw [abs_of_pos ep] at short ⊢
    obtain ⟨A,ap,lo,hi,au,hit,last⟩ := last_coefficient cap nz
    exact ⟨A,lo,hi,local_minimum ep short nz ap hi au hit last⟩

/-- A terminal Farey bracket either supplies a usable short row, or its
winning endpoint has denominator exactly seven and gives a structured slope. -/
def Alternatives (T K s : ℤ) : Prop :=
  (∃ a t, Usable T K s a t ∧ |t| * (K+1)≤7*T) ∨
  (∃ a t, Usable T K s a t ∧ 2*|t|<T) ∨
  ∃ e h, s=e+T*h ∧ e≠0 ∧ ¬7∣h ∧ |e| * K<T

private theorem from_endpoint {T K s a t b v : ℤ} (kp : 7≤K) (width : K<7*T)
    (unit : IsCoprime (7*T) s) (ap : 0<a) (ac : a≤K) (bp : 0<b) (bc : b≤K)
    (cop : IsCoprime a b) (row : 7*T∣a*s-t) (other : 7*T∣b*s-v)
    (mass : a*|v|+b*|t|=7*T) (small : |t| * (K+1)≤7*T) : Alternatives T K s := by
  by_cases au : 7∣a
  · have bu : ¬7∣b := by
      intro dv
      obtain ⟨x,y,bez⟩ := cop
      have impossible : (7:ℤ) ∣ 1 := bez ▸ dvd_add (dvd_mul_of_dvd_right au _) (dvd_mul_of_dvd_right dv _)
      norm_num at impossible
    have tn : t ≠ 0 := by
      rintro rfl
      have divides : 7*T∣a := unit.dvd_of_dvd_mul_right (by simpa using row)
      have := Int.le_of_dvd ap divides
      omega
    by_cases first : a=7
    · subst a
      obtain ⟨h,hh⟩ := row
      let e := s-T*h
      have te : t=7*e := by dsimp [e]; linear_combination -hh
      have en : e≠0 := by intro z; rw [te,z] at tn; simp at tn
      have eq : s=e+T*h := by dsimp [e]; ring
      rw [te,abs_mul,abs_of_pos (by decide : (0:ℤ)<7)] at small
      have short : |e| * K<T := by nlinarith only [small,abs_pos.mpr en]
      by_cases hz : 7∣h
      · obtain ⟨w,hw⟩ := hz
        exact Or.inl ⟨1,e,⟨by decide,by omega,by decide,w,by rw [eq,hw]; ring⟩,
          by nlinarith only [small,abs_nonneg e, mul_nonneg (abs_nonneg e) (show 0≤K+1 by omega)]⟩
      · exact Or.inr (Or.inr ⟨e,h,eq,en,hz,short⟩)
    · have large : 14≤a := by omega
      have positive := mul_pos bp (abs_pos.mpr tn)
      have scale := mul_le_mul_of_nonneg_right large (abs_nonneg v)
      exact Or.inr (Or.inl ⟨b,v,⟨bp,bc,bu,other⟩,by linarith⟩)
  · exact Or.inl ⟨a,t,⟨ap,ac,au,row⟩,small⟩

/-- This classification holds for every normalized unit slope. The bracket is
constructed from the slope and the denominator cap. -/
theorem classify {T K s : ℕ} (kp : 7≤K) (width : K<7*T) (sn : s≤7*T)
    (unit : IsCoprime (7*(T:ℤ)) (s:ℤ)) : Alternatives T K s := by
  obtain ⟨u,b,v,d,B⟩ := QuotientStripFareyRuns.exists_bracket (N:=s+7*T) (S:=7*T) (Q:=K)
      (by omega) (by omega) (by omega)
  let m := 7*(T:ℤ)
  let x := b*((s:ℤ)+m)-u*m
  let y := v*m-d*((s:ℤ)+m)
  have xp : 0≤x := by dsimp [x,m]; exact_mod_cast sub_nonneg.mpr B.left
  have yp : 0≤y := by dsimp [y,m]; exact_mod_cast sub_nonneg.mpr B.right
  have mass : d*x+b*y=m := by dsimp [x,y]; linear_combination m*B.det
  have lx : m∣b*s-x := ⟨u-b,by dsimp [x]; ring⟩
  have ry : m∣d*s-(-y) := ⟨v-d,by dsimp [y]; ring⟩
  have cop : IsCoprime b d := ⟨v,-u,by linear_combination B.det⟩
  have small : min x y * ((K:ℤ)+1)≤m := by
    have range : (K:ℤ)+1≤b+d := by have := B.terminal; omega
    have c := mul_le_mul_of_nonneg_right range (le_min xp yp)
    have l := mul_le_mul_of_nonneg_left (min_le_left x y) B.dpos.le
    have r := mul_le_mul_of_nonneg_left (min_le_right x y) B.bpos.le
    nlinarith only [l,r,c,mass]
  have kpi : 7≤(K:ℤ) := by exact_mod_cast kp
  have wi : (K:ℤ)<m := by dsimp [m]; exact_mod_cast width
  change d*x+b*y=7*(T:ℤ) at mass
  rcases le_total x y with left | right
  · apply from_endpoint kpi wi unit B.bpos B.bcap B.dpos B.dcap cop lx ry
    · rw [abs_neg,abs_of_nonneg xp,abs_of_nonneg yp]; linarith only [mass]
    · simpa only [abs_of_nonneg xp,min_eq_left left] using small
  · apply from_endpoint kpi wi unit B.dpos B.dcap B.bpos B.bcap cop.symm ry lx
    · rw [abs_neg,abs_of_nonneg xp,abs_of_nonneg yp]; linarith only [mass]
    · simpa only [abs_neg,abs_of_nonneg yp,min_eq_right right] using small

/-- The excluded denominators can never force a projected error as large as T. -/
theorem fallback {T K s : ℕ} (kp : 7≤K) (width : K<7*T) (sn : s≤7*T)
    (unit : IsCoprime (7*(T:ℤ)) (s:ℤ)) :
    ∃ a t : ℤ, Usable T K s a t ∧ |t|<(T:ℤ) := by
  have kpi : 7≤(K:ℤ) := by exact_mod_cast kp
  rcases classify kp width sn unit with ⟨a,t,row,small⟩ | ⟨a,t,row,small⟩ | ⟨e,h,eq,en,hu,short⟩
  · refine ⟨a,t,row,?_⟩
    have := mul_le_mul_of_nonneg_left (show 8≤(K:ℤ)+1 by omega) (abs_nonneg t)
    have tp : 0<(T:ℤ) := by exact_mod_cast (show 0<T by omega)
    linarith
  · exact ⟨a,t,row,by have := abs_nonneg t; omega⟩
  · obtain ⟨A,lo,_,⟨⟨a,t,row,hit⟩,_⟩⟩ := structured kpi en short hu
    exact ⟨a,t,eq ▸ row,by rw [hit]; have := mul_pos (abs_pos.mpr en) (show 0<A by omega); omega⟩

/-- Product-defined square class, independent of the exclusion modulo seven. -/
def Representative (N T : ℕ) (e : ℤ) : Prop :=
  ∃ j : ℕ, j.Coprime T ∧ (T:ℤ) ∣ (j:ℤ)^2-N*e

/-- A normalized public slope with a unit lane giving its square class. -/
structure Lane (N T s : ℕ) : Prop where
  bounded : s<7*T
  unit : s.Coprime (7*T)
  root : ∃ j : ℕ, j.Coprime (7*T) ∧ (7*(T:ℤ))∣(j:ℤ)^2-N*s

theorem representative_of_lane {N T s : ℕ} (lane : Lane N T s) {e h : ℤ}
    (eq : (s:ℤ)=e+T*h) : Representative N T e := by
  obtain ⟨j,ju,z,hz⟩ := lane.root
  refine ⟨j,ju.of_dvd_right (dvd_mul_left ..),7*z+N*h,?_⟩
  linear_combination hz + (N:ℤ)*eq

private theorem residue_eq {m : ℕ} [NeZero m] (z : ℤ) :
    (m:ℤ)∣((z:ZMod m).val:ℤ)-z := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  simp

/-- CRT and the three nonzero squares modulo seven give a lane with the
prescribed representative and a nonzero exceptional component. -/
theorem realize {N T : ℕ} (tp : 0<T) (ct : Nat.Coprime 7 T)
    (nu : N.Coprime (7*T)) {e : ℤ} (rep : Representative N T e) :
    ∃ (s : ℕ) (h : ℤ), Lane N T s ∧ (s:ℤ)=e+T*h ∧ ¬7∣h := by
  let m := 7*T
  haveI : NeZero m := ⟨Nat.mul_ne_zero (by decide) tp.ne'⟩
  let C := (((N:ℤ)*e:ℤ):ZMod m).val
  have delta : (m:ℤ)∣(C:ℤ)-N*e := residue_eq _
  have divisor : (T:ℤ)∣(m:ℤ) := by dsimp [m]; exact_mod_cast dvd_mul_left T 7
  obtain ⟨j₀,unit,root⟩ := rep
  have base : j₀^2 ≡ C [MOD T] := by
    apply Int.natCast_modEq_iff.mp
    apply Int.modEq_iff_dvd.mpr
    push_cast
    convert dvd_sub (divisor.trans delta) root using 1; ring
  obtain ⟨j,_,ju,square,apart⟩ := SmallCosetSlopeWitness.lift_seven tp ct unit base
  let z : (ZMod m)ˣ := ZMod.unitOfCoprime j ju ^2 / ZMod.unitOfCoprime N nu
  let s := (z:ZMod m).val
  have row : (m:ℤ) ∣ (j:ℤ)^2-N*s := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    push_cast
    change (j:ZMod m)^2 - N*((z:ZMod m).val:ZMod m)=0
    rw [ZMod.natCast_zmod_val]
    have eq := congrArg (fun u : (ZMod m)ˣ => (u:ZMod m))
      (show ZMod.unitOfCoprime N nu*z = ZMod.unitOfCoprime j ju^2 by simp [z,div_eq_mul_inv,mul_left_comm,mul_comm])
    apply sub_eq_zero.mpr
    simpa [ZMod.coe_unitOfCoprime] using eq.symm
  have sq : (T:ℤ)∣(C:ℤ)-(j:ℤ)^2 := by
    have d := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr square)
    simpa using d
  have cnu : IsCoprime (T:ℤ) (N:ℤ) := (nu.of_dvd_right (dvd_mul_left ..)).symm.isCoprime
  have relation : (T:ℤ)∣(N:ℤ)*((s:ℤ)-e) := by
    convert dvd_sub (dvd_sub (divisor.trans delta) sq) (divisor.trans row) using 1; ring
  obtain ⟨h,hh⟩ := cnu.dvd_of_dvd_mul_left relation
  refine ⟨s,h,⟨ZMod.val_lt _,ZMod.val_coe_unit_coprime z,j,ju,by simpa [m] using row⟩,by omega,?_⟩
  rintro ⟨w,hw⟩
  apply apart
  apply Int.natCast_modEq_iff.mp
  apply Int.modEq_iff_dvd.mpr
  push_cast
  obtain ⟨i,hi⟩ := delta
  obtain ⟨k,hk⟩ := row
  refine ⟨(T:ℤ)*(i-k-(N:ℤ)*w),?_⟩
  dsimp [m] at hi hk
  push_cast at hi hk
  linear_combination hi-hk-(N:ℤ)*hh-(N:ℤ)*T*hw

/-- `E` is the minimum signed magnitude in the product's square class. -/
def LeastRep (N T : ℕ) (E : ℤ) : Prop :=
  (∃ e : ℤ, Representative N T e ∧ |e|=E) ∧ ∀ e : ℤ, Representative N T e → E≤|e|

private theorem competitor {T K : ℕ} {s : ℕ} {E : ℤ} (kp : 14≤K)
    (tiny : 2*E*K<(T:ℤ)) (ep : 0<E) (alt : Alternatives T K s) :
    (∃ a t, Usable T K s a t ∧ |t|<T-E*K) ∨
    ∃ (e h A : ℤ), (s:ℤ)=e+T*h ∧ e≠0 ∧ ¬7∣h ∧ |e| * K<T ∧
      (K:ℤ)-6≤A ∧ A≤K ∧ Minimum T K s (T-|e| * A) := by
  have ki : 14≤(K:ℤ) := by exact_mod_cast kp
  rcases alt with ⟨a,t,row,small⟩ | ⟨a,t,row,small⟩ | ⟨e,h,eq,en,hu,short⟩
  · have m := mul_le_mul_of_nonneg_left (show 15≤(K:ℤ)+1 by omega) (abs_nonneg t)
    have tp := mul_pos ep (show 0<(K:ℤ) by omega)
    exact Or.inl ⟨a,t,row,by linarith⟩
  · exact Or.inl ⟨a,t,row,by linarith⟩
  · obtain ⟨A,lo,hi,cert⟩ := structured (by omega) en short hu
    exact Or.inr ⟨e,h,A,eq,en,hu,short,lo,hi,eq ▸ cert⟩

/-- Some lane forces error at least T−EK. Every lane has a usable error no
larger than T−E(K−6). The least representative may have either sign. -/
theorem worst_bounds {N T K : ℕ} {E : ℤ} (kp : 14≤K) (width : K<7*T)
    (ct : Nat.Coprime 7 T) (nu : N.Coprime (7*T)) (ep : 0<E)
    (tiny : 2*E*K<(T:ℤ)) (least : LeastRep N T E) :
    (∃ s : ℕ, Lane N T s ∧ ∀ a t : ℤ, Usable T K s a t → T-E*K≤|t|) ∧
    ∀ s : ℕ, Lane N T s → ∃ a t : ℤ, Usable T K s a t ∧ |t|≤T-E*(K-6) := by
  have ki : 14≤(K:ℤ) := by exact_mod_cast kp
  have ek := mul_pos ep (show 0<(K:ℤ) by omega)
  constructor
  · obtain ⟨e,r,he⟩ := least.1
    obtain ⟨s,h,lane,eq,hu⟩ := realize (by omega) ct nu r
    obtain ⟨A,_,hi,_,all⟩ := structured (by omega : 7≤(K:ℤ)) (abs_pos.mp (he ▸ ep))
      (show |e| * K<T by rw [he]; linarith) hu
    refine ⟨s,lane,?_⟩
    intro a t ok
    have low := all a t (eq ▸ ok)
    rw [he] at low
    have := mul_le_mul_of_nonneg_left hi ep.le
    linarith
  · intro s lane
    have unit : IsCoprime (7*(T:ℤ)) (s:ℤ) := by exact_mod_cast lane.unit.symm.isCoprime
    rcases competitor kp tiny ep (classify (by omega) width lane.bounded.le unit) with
      ⟨a,t,row,small⟩ | ⟨e,h,A,eq,_,_,_,lo,_,⟨⟨a,t,row,err⟩,_⟩⟩
    · exact ⟨a,t,row,by nlinarith⟩
    · have mag := least.2 e (representative_of_lane lane eq)
      have product := mul_le_mul mag lo (show 0≤(K:ℤ)-6 by omega) (abs_nonneg e)
      exact ⟨a,t,row,by linarith⟩

/-- Any lane competitive with the guaranteed lower bound must come from a
shortest signed representative. Thus only those signs and the three square
residues modulo seven need to be tested for the exact maximum. -/
theorem only_shortest {N T K s : ℕ} {E : ℤ} (kp : 14≤K) (width : K<7*T)
    (ep : 0<E) (tiny : 2*E*K<(T:ℤ)) (lead : 6*E<(K:ℤ)-6)
    (least : LeastRep N T E) (lane : Lane N T s)
    (strong : ∀ a t : ℤ, Usable T K s a t → T-E*K≤|t|) :
    ∃ e h A : ℤ, Representative N T e ∧ |e|=E ∧ (s:ℤ)=e+T*h ∧
      ¬7∣h ∧ (K:ℤ)-6≤A ∧ A≤K ∧ Minimum T K s (T-E*A) := by
  have unit : IsCoprime (7*(T:ℤ)) (s:ℤ) := by exact_mod_cast lane.unit.symm.isCoprime
  rcases competitor kp tiny ep (classify (by omega) width lane.bounded.le unit) with
    ⟨a,t,row,small⟩ | ⟨e,h,A,eq,_,hu,_,lo,hi,cert⟩
  · exact (not_lt_of_ge (strong a t row) small).elim
  · have rep := representative_of_lane lane eq
    have mag := least.2 e rep
    obtain ⟨a,t,row,err⟩ := cert.1
    have low := strong a t row
    have same : |e|=E := by
      by_contra neq
      have more := mul_le_mul (show E+1≤|e| by omega) lo (show 0≤(K:ℤ)-6 by omega) (abs_nonneg e)
      nlinarith only [low,err,more,lead]
    exact ⟨e,h,A,rep,same,eq,hu,lo,hi,by simpa only [same] using cert⟩

def SquareAtSeven (N s : ℕ) : Prop :=
  (N*s)%7=1 ∨ (N*s)%7=2 ∨ (N*s)%7=4

/-- After a square class is known modulo T only three possible product
residues matter modulo seven. No list of slopes modulo 7T is needed. -/
theorem lane_iff {N T s : ℕ} {e h : ℤ} (ct : Nat.Coprime 7 T) (bound : s<7*T)
    (eq : (s:ℤ)=e+T*h) : Lane N T s ↔ Representative N T e ∧ SquareAtSeven N s := by
  constructor
  · intro l
    refine ⟨representative_of_lane l eq,?_⟩
    obtain ⟨j,ju,row⟩ := l.root
    have mod : j^2 ≡ N*s [MOD 7] := by
      apply Int.natCast_modEq_iff.mp
      apply Int.modEq_iff_dvd.mpr
      push_cast
      convert dvd_neg.mpr ((dvd_mul_right (7:ℤ) (T:ℤ)).trans row) using 1; ring
    let i : Fin 7 := ⟨j%7,Nat.mod_lt _ (by decide)⟩
    have same : i.val ≡ j [MOD 7] := Nat.mod_modEq j 7
    have ip : i.val.Coprime 7 := same.gcd_eq.trans (ju.of_dvd_right (dvd_mul_right ..))
    have finite : ∀ A : Fin 7, A.val.Coprime 7 →
        A.val^2%7=1 ∨ A.val^2%7=2 ∨ A.val^2%7=4 := by decide
    unfold SquareAtSeven
    rw [← show i.val^2%7=(N*s)%7 from (same.pow 2).trans mod]
    exact finite i ip
  · rintro ⟨⟨j₀,unit,root⟩,seven⟩
    obtain ⟨k,ku,kr⟩ : ∃ k : ℕ, k.Coprime 7 ∧ k^2 ≡ N*s [MOD 7] := by
      rcases seven with one|two|four
      · exact ⟨1,by decide,one.symm⟩
      · exact ⟨3,by decide,two.symm⟩
      · exact ⟨2,by decide,four.symm⟩
    have orig : j₀^2 ≡ N*s [MOD T] := by
      apply Int.natCast_modEq_iff.mp
      apply Int.modEq_iff_dvd.mpr
      push_cast
      obtain ⟨z,hz⟩ := root
      exact ⟨N*h-z,by linear_combination (N:ℤ)*eq-hz⟩
    let j := Nat.chineseRemainder ct k j₀
    have ju : j.val.Coprime (7*T) := Nat.coprime_mul_iff_right.mpr
      ⟨j.prop.1.gcd_eq.trans ku,j.prop.2.gcd_eq.trans unit⟩
    have combined := (Nat.modEq_and_modEq_iff_modEq_mul ct).mp
      ⟨(j.prop.1.pow 2).trans kr,(j.prop.2.pow 2).trans orig⟩
    have both : (N*s).Coprime (7*T) := combined.gcd_eq.symm.trans (ju.pow_left 2)
    refine ⟨bound,(Nat.coprime_mul_iff_left.mp both).2,j.val,ju,?_⟩
    have hz := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr combined)
    push_cast at hz
    convert dvd_neg.mpr hz using 1; ring

/-- A threshold above the guaranteed lower bound covers *all* product lanes
if and only if it covers the shortest representatives and their nonzero local
components. For each sign of E only the three square residues need be tried. -/
theorem test_shortest_only {N T K : ℕ} {E W : ℤ} (kp : 14≤K) (width : K<7*T)
    (ct : Nat.Coprime 7 T) (ep : 0<E) (tiny : 2*E*K<(T:ℤ)) (lead : 6*E<(K:ℤ)-6)
    (least : LeastRep N T E) (floor : T-E*K≤W) :
    (∀ s : ℕ, Lane N T s → ∃ a t : ℤ, Usable T K s a t ∧ |t|≤W) ↔
    ∀ (e h : ℤ) (s : ℕ), Representative N T e → |e|=E → s<7*T →
      (s:ℤ)=e+T*h → ¬7∣h → SquareAtSeven N s →
      ∃ a t : ℤ, Usable T K s a t ∧ |t|≤W := by
  constructor
  · intro all e h s rep _ bounded eq _ seven
    exact all s ((lane_iff ct bounded eq).mpr ⟨rep,seven⟩)
  · intro candidates s lane
    by_contra fail
    have strong a t (row : Usable T K s a t) : T-E*K≤|t| := by
      by_contra! less
      exact fail ⟨a,t,row,less.le.trans floor⟩
    obtain ⟨e,h,A,rep,mag,eq,hu,_,_,_⟩ := only_shortest kp width ep tiny lead least lane strong
    exact fail (candidates e h s rep mag lane.bounded eq hu ((lane_iff ct lane.bounded eq).mp lane).2)

end PrimeFactors.ShortSieveWorstError
