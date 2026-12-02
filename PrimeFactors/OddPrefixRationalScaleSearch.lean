import PrimeFactors.OddPrefixRationalGap
import PrimeFactors.SharedRootSigns
import PrimeFactors.UpperConvergentAgreement
import PrimeFactors.ReciprocalFloorMoments

/-! # Finding sufficient rational scales from the four candidate endings -/

namespace PrimeFactors.OddPrefixRationalScaleSearch

open Finset OddPrefixRationalWrap OddPrefixFirstWrap OddPrefixShiftKernel
open UpperConvergentDeficit (Row indexed)
open ReciprocalFloorMoments (euclidLevels)

private theorem canonical_when_small {s d : ℕ} [Fact d.Prime] (sp : 0<s)
    {x : U d} {f : Fraction} (info : Fits s x f) (small : 2*s*f.num<d) :
    canonical s x=f := by
  obtain ⟨k,sk⟩:=info.divides
  have vp:=info.positive
  have kp : 0<k := Nat.pos_of_ne_zero (fun z=>sp.ne' (by simp [sk,z]))
  have ks : k≤s := by rw [sk]; exact Nat.le_mul_of_pos_left k vp
  let m:=k*f.num
  have short : 2*m<d := by
    have le:=Nat.mul_le_mul_right f.num (Nat.mul_le_mul_left 2 ks)
    dsimp [m]; nlinarith only [le,small]
  obtain ⟨y,repr,sign⟩:=info.lift
  have eq : (s:ZMod d)*y.val=(m:ZMod d) := by
    dsimp [m]; rw [sk,Nat.cast_mul,Nat.cast_mul,←repr]; ring
  have val : (m:ZMod d).val=m := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have fold : folded s x=m := by
    rcases sign with rfl|rfl
    · change min ((s:ZMod d)*x.val).val _=m; rw [eq,val,min_eq_left (by omega)]
    · change min ((s:ZMod d)*(-y.val)).val (d-((s:ZMod d)*(-y.val)).val)=m
      rw [mul_neg,eq]
      by_cases z : m=0
      · simp [z]
      · have nz : (m:ZMod d)≠0 := by intro h; rw [h,ZMod.val_zero] at val; omega
        haveI : NeZero (m:ZMod d):=⟨nz⟩
        rw [ZMod.val_neg_of_ne_zero _,val,min_eq_right (by omega)]; omega
  have gcd : m.gcd s=k := by
    change (k*f.num).gcd s=k
    rw [sk,Nat.mul_comm f.den k,Nat.gcd_mul_left,info.reduced.gcd_eq_one,Nat.mul_one]
  change reduce s (folded s x)=f
  rw [fold]
  unfold reduce; rw [gcd,sk,Nat.mul_div_cancel _ kp]
  dsimp [m]; rw [Nat.mul_div_cancel_left _ kp]

private theorem convergent {d s : ℕ} [prime : Fact d.Prime] {x : U d} {f : Fraction}
    (info : Fits s x f) (short : 2*f.den*f.num<d) :
    ∃ i : ℕ, (((x.val.val:ℝ)/d).convergent i).den=f.den := by
  let X:=x.val.val
  obtain ⟨y,repr,sgn⟩:=info.lift
  have signed : ∃ b : ℤ, |b|=(f.num:ℤ) ∧ IsCoprime b (f.den:ℤ) ∧
      (b:ZMod d)=(f.den:ZMod d)*x.val := by
    rcases sgn with rfl|rfl
    · exact ⟨f.num,abs_of_nonneg (by positivity),info.reduced.isCoprime,by simpa using repr.symm⟩
    · exact ⟨-(f.num:ℤ),by simp,info.reduced.isCoprime.neg_left,by simp [repr]⟩
  obtain ⟨b,absb,cop,mod⟩:=signed
  obtain ⟨w,eq⟩:=(ZMod.intCast_eq_intCast_iff_dvd_sub b ((f.den:ℤ)*X) d).mp (by
    simp only [Int.cast_mul,Int.cast_natCast,X,ZMod.natCast_zmod_val]; exact mod)
  have wv : IsCoprime w (f.den:ℤ) := by
    obtain ⟨i,j,bez⟩:=cop
    refine ⟨-i*d,i*X+j,?_⟩
    linear_combination i*eq+bez
  have wvc : w.natAbs.Coprime f.den := by
    simpa only [Int.gcd,Int.natAbs_natCast] using Int.isCoprime_iff_gcd_eq_one.mp wv
  let u : ℚ := ⟨w,f.den,info.positive.ne',wvc⟩
  obtain ⟨i,e⟩:=SharedRootSigns.short_fraction_convergent (N:=d) (r:=X) (u:=u) (b:=b) prime.out.pos
    (by change (f.den:ℤ)*X-w*d=b; linarith only [eq,mul_comm (d:ℤ) w])
    (by change 2*(f.den:ℤ)*|b|<d; rw [absb]; exact_mod_cast short)
  exact ⟨i,congrArg Rat.den e.symm⟩

private theorem finite_index (i u v : ℕ) (x y : Row) :
    ∃ j<euclidLevels u v,indexed i u v x y=indexed j u v x y := by
  induction v using Nat.strong_induction_on generalizing i u x y with
  | h v ih =>
    by_cases z : v=0
    · subst v; exact ⟨0,by simp [euclidLevels],by cases i <;> simp [indexed]⟩
    rw [euclidLevels,dif_neg z]
    cases i with
    | zero => exact ⟨0,by omega,rfl⟩
    | succ i =>
      obtain ⟨j,b,same⟩:=ih (u%v) (Nat.mod_lt _ (Nat.pos_of_ne_zero z)) i v y
        (UpperConvergentDeficit.step x y (u/v))
      exact ⟨j+1,by omega,by simpa only [indexed,if_neg z] using same⟩

/-- Uniform number of ordinary convergent indices inspected per known ending. -/
def steps (d : ℕ) := 2*(Nat.log 2 d+1)+2

/-- Integer Euclidean rows are reduced to a rational before reading off the
denominator, including a possible repetition of the final row. -/
def denominator (d x i : ℕ) : ℕ :=
  let z:=indexed i x d ⟨0,1⟩ ⟨1,0⟩
  (mkRat (Int.ofNat z.a) z.b).den

/-- Every reduced denominator in the short rectangle belongs to the explicit
menu at its own ending. Either sign uses the same forward x/d expansion. -/
theorem menu_contains {s d : ℕ} [prime : Fact d.Prime] {x : U d} {f : Fraction}
    (info : Fits s x f) (short : 2*f.den*f.num<d) :
    ∃ i : Fin (steps d), denominator d x.val.val i=f.den := by
  obtain ⟨k,e⟩:=convergent info short
  obtain ⟨i,room,same⟩:=finite_index k x.val.val d ⟨0,1⟩ ⟨1,0⟩
  have bd:=ReciprocalFloorMoments.euclidLevels_bits (Nat.log 2 d+1)
    (Nat.lt_pow_succ_log_self (by decide : 1<2) d) (Nat.mod_lt x.val.val prime.out.pos)
  rw [euclidLevels,dif_neg prime.out.ne_zero] at room
  refine ⟨⟨i,by dsimp [steps]; omega⟩,?_⟩
  have agree:=UpperConvergentDeficit.agreement x.val.val d k prime.out.pos
  dsimp only at agree; rw [same] at agree
  simpa only [denominator,Rat.mkRat_eq_divInt,Rat.divInt_eq_div,Int.cast_natCast] using
    (congrArg Rat.den agree).trans e

/-- The least common multiple of four denominators uses three binary LCMs. -/
def lcmValues (a b c e : ℕ) := a.lcm (b.lcm (c.lcm e))

noncomputable def lcm4 (v : Fin 4 → ℕ) := lcmValues (v 0) (v 1) (v 2) (v 3)

theorem lcm4_eq (v : Fin 4 → ℕ) : lcm4 v=univ.lcm v := by
  rw [show (univ : Finset (Fin 4))={0,1,2,3} by decide]
  simp [lcm4,lcmValues]; rfl

/-- Public scale attached to four choices from the four ending-specific menus. -/
def scaleFour (d a b c e i j k l : ℕ) :=
  lcmValues (denominator d a i) (denominator d b j) (denominator d c k) (denominator d e l)

noncomputable def scaleAt (d : ℕ) (xs : Fin 4 → ℕ) (idx : Fin 4 → Fin (steps d)) : ℕ :=
  lcm4 fun i=>denominator d (xs i) (idx i)

theorem scaleAt_eq (d : ℕ) (xs : Fin 4 → ℕ) (idx : Fin 4 → Fin (steps d)) :
    scaleAt d xs idx=scaleFour d (xs 0) (xs 1) (xs 2) (xs 3) (idx 0) (idx 1) (idx 2) (idx 3) := rfl

/-- The exhaustive four-index menu has a polylogarithmic number of tuples.
Different tuples may specify the same scale. -/
theorem menu_size (d : ℕ) : Fintype.card (Fin 4 → Fin (steps d))=(steps d)^4 := by simp

/-- Any good scale with 2s times every reduced numerator below d has a
divisor in the four-index search. That scale produces exactly the same four
reduced labels, so decreasing the scale improves all upper-bound tests. -/
theorem complete {d s : ℕ} [prime : Fact d.Prime] (sp : 0<s) (cop : s.Coprime d)
    (xs : Fin 4→U d) (small : ∀ i,2*s*(canonical s (xs i)).num<d) :
    ∃ idx : Fin 4→Fin (steps d),
      let newScale:=scaleAt d (fun i=>(xs i).val.val) idx
      0<newScale ∧ newScale∣s ∧ ∀ i,canonical newScale (xs i)=canonical s (xs i) := by
  let f i:=canonical s (xs i)
  have fit (i) : Fits s (xs i) (f i) :=canonical_fits sp cop _
  have bound (i) : 2*(f i).den*(f i).num<d :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_of_dvd sp (fit i).divides))).trans_lt (small i)
  choose idx good using fun i=>menu_contains (fit i) (bound i)
  let t:=univ.lcm fun i=>(f i).den
  have same : scaleAt d (fun i=>(xs i).val.val) idx=t := by simp only [scaleAt,good,lcm4_eq,t]
  have mult (i : Fin 4) : (f i).den∣t := dvd_lcm (mem_univ i)
  have ts : t∣s := lcm_dvd fun i _=>(fit i).divides
  have tp : 0<t := Nat.pos_of_dvd_of_pos ts sp
  have ts' := Nat.le_of_dvd sp ts
  refine ⟨idx,?_⟩
  dsimp only; rw [same]
  refine ⟨tp,ts,fun i=>?_⟩
  apply canonical_when_small tp ⟨(fit i).positive,mult i,(fit i).reduced,(fit i).lift⟩
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 ts')).trans_lt (small i)

/-- A successful scale with an upper-bound condition on the scale can be
replaced by a successful menu entry no larger than the original. Thus the
minimum successful scale, when one exists, is also on the menu. -/
theorem optimize {d s : ℕ} [Fact d.Prime] (sp : 0<s) (cop : s.Coprime d)
    (xs : Fin 4→U d) (small : ∀ i,2*s*(canonical s (xs i)).num<d)
    (check : ℕ → (Fin 4 → Fraction) → Prop)
    (mono : ∀ {t s f},0<t → t≤s → check s f → check t f)
    (pass : check s (fun i=>canonical s (xs i))) :
    ∃ idx : Fin 4→Fin (steps d),
      let t:=scaleAt d (fun i=>(xs i).val.val) idx
      0<t ∧ t≤s ∧ t.Coprime d ∧ (∀ i,2*t*(canonical t (xs i)).num<d) ∧
        check t (fun i=>canonical t (xs i)) := by
  obtain ⟨idx,tp,dv,same⟩:=complete sp cop xs small
  have le:=Nat.le_of_dvd sp dv
  refine ⟨idx,tp,le,cop.coprime_dvd_left dv,?_,?_⟩
  · intro i; rw [same]; exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 le)).trans_lt (small i)
  · simpa only [same] using mono tp le pass

/-- At width 1,000,003 the third Euclidean rows already select scale six.
It gives the same labels as the much larger valid scale 6000. -/
theorem control : Nat.Prime 1000003 ∧ 2*6000*13<1000003 ∧
    2*6000*13*3≤1000003*(13-3) ∧ 500008*666669%1000003=666673*500002%1000003 ∧
    scaleAt 1000003 ![500008,666669,666673,500002] (fun _=>⟨2,by decide⟩)=6 ∧
    (∀s : Fin 2, let k:=if s=0 then 6 else 6000
      reduce k (magnitude 1000003 (k*500008%1000003))=⟨13,2⟩ ∧
      reduce k (magnitude 1000003 (k*666669%1000003))=⟨1,3⟩ ∧
      reduce k (magnitude 1000003 (k*666673%1000003))=⟨13,3⟩ ∧
      reduce k (magnitude 1000003 (k*500002%1000003))=⟨1,2⟩) := by
  refine ⟨by norm_num,by decide,by decide,by decide,by decide +kernel,?_⟩
  intro s; fin_cases s <;> exact ⟨rfl,rfl,rfl,rfl⟩

end PrimeFactors.OddPrefixRationalScaleSearch
