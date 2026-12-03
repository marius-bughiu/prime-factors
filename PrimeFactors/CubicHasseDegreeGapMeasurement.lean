import PrimeFactors.CubicHasseDegreeGapDecoder
import PrimeFactors.CubicHasseGeneralPeak

/-! Any nonzero translated cubic word with degree-three reductions gives
a list of at most three candidate prime factors from its measured order. -/
namespace PrimeFactors.CubicHasseDegreeGapMeasurement

open Function Polynomial CubicHasseCoefficient CubicHasseSeparation CubicHasseGeneralPeak
open CubicHasseDegreeGapDecoder
open scoped Polynomial

private theorem live_degree {p q D : ℕ} [Fact q.Prime] (F : ℤ[X]) (h : ℕ)
    (half : (p-1)/2=h) (observed : (localPoly F q p).degree=(D:WithBot ℕ)) :
    shift (reduction F q) h≠0 ∧ (shift (reduction F q) h).natDegree=D := by
  rw [local_degree,half] at observed
  split_ifs at observed with vanishes
  · simp at observed
  exact ⟨fun z=>by rw [z,degree_zero] at observed;simp at observed,natDegree_eq_of_degree_eq_some observed⟩

private theorem from_local {p q D : ℕ} [Fact q.Prime] (po : Odd p) (qo : Odd q)
    (diff : p≠q) (band : p<2*q) (F : ℤ[X]) (deg : (reduction F q).natDegree=3)
    (observed : (localPoly F q p).degree=(D:WithBot ℕ)) : p∈candidates (p*q) D := by
  obtain ⟨h,hh⟩:=po
  have half : (p-1)/2=h:=by omega
  obtain ⟨live,order⟩:=live_degree F h half observed
  rw [←order]
  exact recover hh qo diff band deg live

/-- Only the integer polynomial, its product and the observed finite order
enter the three candidate expressions. A tie between local orders is allowed. -/
theorem recover_factor {p q D : ℕ} [Fact p.Prime] [Fact q.Prime] (po : Odd p) (qo : Odd q)
    (diff : p≠q) (pq : p<2*q) (qp : q<2*p) (F : ℤ[X]) (deg : F.natDegree≤3)
    (dp : (reduction F p).natDegree=3) (dq : (reduction F q).natDegree=3)
    (s : ℤ) (meas : measured F (p*q) s=(D:WithBot ℕ)) :
    p∈candidates (p*q) D ∨ q∈candidates (p*q) D := by
  rw [exact_peak po qo diff pq qp F deg] at meas
  rcases le_total (localPoly F p q).degree (localPoly F q p).degree with left|right
  · rw [max_eq_right left] at meas
    exact Or.inl (from_local po qo diff pq F dq meas)
  · rw [max_eq_left right] at meas
    exact Or.inr (by simpa only [Nat.mul_comm q p] using from_local qo po diff.symm qp F dp meas)

private theorem tie_gap {p q h k D : ℕ} (po : p=2*h+1) (qo : q=2*k+1)
    (lt : p<q) (band : q<2*p) (left : D≤min k (2*p-q))
    (near : min k (2*p-q)≤D+1) (right : D≤min h (q-p))
    (terminal : min h (q-p)=h → D=h) : 2*q+1=3*p ∨ 2*q=3*p+1 := by
  by_cases full : h≤q-p
  · have eq := terminal (min_eq_left full)
    have bound := left.trans (min_le_right ..)
    omega
  · have bound := right.trans (min_le_right ..)
    have far : h+1≤min k (2*p-q) := le_min (by omega) (by omega)
    omega

private theorem weighted_square {p q : ℕ} (gap : 2*q+1=3*p ∨ 2*q=3*p+1) :
    24*(p*q)+1=(3*p+2*q)^2 := by
  rcases gap with eq|eq <;> nlinarith only [congrArg (·^2) eq,congrArg (p*·) eq,congrArg (q*·) eq,eq]

/-- If the two nonzero words have the same order, the weighted prime
gap has absolute value one. The product then passes a single square test. -/
theorem equal_degree_square {p q D : ℕ} [Fact p.Prime] [Fact q.Prime]
    (po : Odd p) (qo : Odd q) (order : p<q) (band : q<2*p)
    (F : ℤ[X]) (dp : (reduction F p).natDegree=3) (dq : (reduction F q).natDegree=3)
    (left : (localPoly F p q).degree=(D:WithBot ℕ)) (right : (localPoly F q p).degree=(D:WithBot ℕ)) :
    (2*q+1=3*p ∨ 2*q=3*p+1) ∧ 24*(p*q)+1=(3*p+2*q)^2 := by
  obtain ⟨h,hp⟩:=po
  obtain ⟨k,hq⟩:=qo
  obtain ⟨lp,ld⟩:=live_degree F k (by omega) left
  obtain ⟨rp,rd⟩:=live_degree F h (by omega) right
  have limitsP:=CubicHasseDegreeGap.degree dp (by omega : k<p) lp
  have limitsQ:=CubicHasseDegreeGap.degree dq (by omega : h<q) rp
  dsimp only at limitsP limitsQ
  rw [ld] at limitsP
  rw [rd] at limitsQ
  unfold CubicHasseDegreeGap.cap at limitsP limitsQ
  rw [Nat.mod_eq_of_lt (by omega : 2*h<q)] at limitsQ
  rw [Nat.mod_eq_sub_mod (by omega : p≤2*k),Nat.mod_eq_of_lt (by omega)] at limitsP
  rw [show p-1-(2*k-p)=2*p-q by omega] at limitsP
  rw [show q-1-2*h=q-p by omega] at limitsQ
  have gap := tie_gap hp hq order band limitsP.1 limitsP.2.1 limitsQ.1 limitsQ.2.2
  exact ⟨gap,weighted_square gap⟩

/-- At the measured nonzero peak the top difference itself reveals
a factor, except on products already caught by the weighted square. -/
theorem top_gcd_or_square {p q D : ℕ} [Fact p.Prime] [Fact q.Prime] (po : Odd p) (qo : Odd q)
    (order : p<q) (band : q<2*p) (F : ℤ[X]) (deg : F.natDegree≤3)
    (dp : (reduction F p).natDegree=3) (dq : (reduction F q).natDegree=3)
    (s : ℤ) (meas : measured F (p*q) s=(D:WithBot ℕ)) :
    let G:=(p*q).gcd ((fwdDiff (1:ℤ))^[D] (reading F (p*q)) s).natAbs
    G=p ∨ G=q ∨ 24*(p*q)+1=(3*p+2*q)^2 := by
  have qp : p<2*q := by omega
  have top:=terminal_gcd po qo order.ne qp band F deg s meas.le
  rw [exact_peak po qo order.ne qp band F deg] at meas
  let L:=(localPoly F p q).degree
  let R:=(localPoly F q p).degree
  change max L R=(D:WithBot ℕ) at meas
  rcases lt_trichotomy L R with lt|eq|gt
  · rw [max_eq_right lt.le] at meas
    rw [if_pos (lt.trans_eq meas),if_neg (not_lt.mpr meas.ge),mul_one] at top
    exact Or.inl top
  · rw [eq,max_self] at meas
    exact Or.inr (Or.inr (equal_degree_square po qo order band F dp dq (eq.trans meas) meas).2)
  · rw [max_eq_left gt.le] at meas
    rw [if_neg (not_lt.mpr meas.ge),if_pos (gt.trans_eq meas),one_mul] at top
    exact Or.inr (Or.inl top)

end PrimeFactors.CubicHasseDegreeGapMeasurement
