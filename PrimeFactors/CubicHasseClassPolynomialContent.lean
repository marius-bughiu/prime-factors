import PrimeFactors.CubicHasseClassPolynomial

/-! The translated measurement on an arbitrary monogenic order, with
optional powering in the order to remove repeated-root obstructions. -/
noncomputable section
namespace PrimeFactors.CubicHasseClassPolynomialContent

open Polynomial Finset CubicHasseClassPolynomial CubicHasseCoefficient
open scoped Polynomial Classical
open private product_half from PrimeFactors.TranslatedHasse
open private combine from PrimeFactors.CubicHasseContent

variable {H : ℤ[X]} (monic : H.Monic) (F : (AdjoinRoot H)[X])

/-- The arithmetic power is taken in the order, before its coordinates
are extracted. Power one gives the unmodified measurement. -/
noncomputable def window (power N : ℕ) (start : ℤ) (last : ℕ) :=
  N.gcd ((range (last+1)).gcd fun i=>coordinateGcd monic
    ((value F ((N-1)/2) ((start+(i:ℤ)):AdjoinRoot H))^power))

abbrev Geometric (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

def Smooth (p : ℕ) [Fact p.Prime] := ∀(u:Geometric p)(hu:IsJ H u),
  let G:=F.map (atRoot u hu)
  G.natDegree=3 ∧ G.Separable

def LocalCM (D : ℤ) (p : ℕ) [Fact p.Prime] := ∀(u:Geometric p)(hu:IsJ H u),
  let G:=F.map (atRoot u hu)
  ((G^((p-1)/2)).coeff (p-1)=0 ↔ jacobiSym D p = -1)

/-- The only difference between the two measurement conventions is whether
the reduction must be geometrically reduced. -/
def AllowedPower (e p : ℕ) [Fact p.Prime] :=
  e=H.natDegree ∨ (e=1 ∧ (H.map (Int.castRingHom (Geometric p))).Separable)

private theorem local_window {p q h k e : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p=2*h+1)
    (hq : q=2*k+1) (diff:p≠q) (band:q<2*p) (pos:0<H.natDegree) (rule:AllowedPower (H:=H) e p)
    (D : ℤ) (smooth:Smooth F p) (law:LocalCM F D p) (start : ℤ) {last : ℕ}
    (long:CubicHasseContent.cutoff (p*q)≤last) :
    p∣window monic F e (p*q) start last ↔ jacobiSym D p = -1 := by
  let K:=Geometric p
  have roots : ∃u:K,IsJ H u := by
    let P:=H.map (Int.castRingHom K)
    have hdeg:P.natDegree=H.natDegree:=monic.natDegree_map _
    obtain ⟨u,hu⟩:=IsAlgClosed.exists_root P (by
      intro eq;have:=natDegree_eq_zero_iff_degree_le_zero.mpr eq.le;omega)
    exact ⟨u,by simpa only [IsJ,←eval_map] using hu⟩
  have observations (x:AdjoinRoot H) :
      p∣coordinateGcd monic (x^e) ↔ ∀(u:K)(hu:IsJ H u),atRoot u hu x=0 := by
    rcases rule with rfl|⟨rfl,sep⟩
    · exact coordinate_test monic pos x
    · simpa only [pow_one] using raw_coordinate_test monic pos sep x
  have atSite (u:K)(hu:IsJ H u) :
      (∀i≤last,atRoot u hu (value F ((p*q-1)/2) ((start+(i:ℤ)):AdjoinRoot H))=0) ↔
      jacobiSym D p = -1 := by
    obtain ⟨deg,sep⟩:=smooth u hu
    simp only [map_value,map_intCast,map_natCast,map_add,Int.cast_add,Int.cast_natCast,product_half hp hq]
    rw [CubicHasseQuadraticCMField.local_window hp hq diff band deg sep start long]
    simpa only [show p-1=2*h by omega,show 2*h/2=h by omega] using law u hu
  rw [window,Nat.dvd_gcd_iff,and_iff_right (dvd_mul_right p q),Finset.dvd_gcd_iff]
  simp only [mem_range,Nat.lt_succ_iff,observations]
  constructor
  · intro all
    obtain ⟨u,hu⟩:=roots
    exact (atSite u hu).1 (fun i hi=>all i hi u hu)
  · intro hit i hi u hu
    exact (atSite u hu).2 hit i hi

/-- Applicable to all positive class numbers. The exponent d option has
no assumption on the separability of the reduced class polynomial. -/
theorem spectrum {p q e : ℕ} [Fact p.Prime] [Fact q.Prime] (po:Odd p) (qo:Odd q)
    (ne:p≠q) (pq:p<2*q) (qp:q<2*p) (pos:0<H.natDegree) (rp:AllowedPower (H:=H) e p)
    (rq:AllowedPower (H:=H) e q) (D : ℤ) (sp:Smooth F p) (sq:Smooth F q)
    (lp:LocalCM F D p) (lq:LocalCM F D q) (s:ℤ) {last : ℕ}
    (long:CubicHasseContent.cutoff (p*q)≤last) :
    window monic F e (p*q) s last =
      (if jacobiSym D p = -1 then p else 1)*(if jacobiSym D q = -1 then q else 1) := by
  obtain ⟨h,hp⟩:=po
  obtain ⟨k,hq⟩:=qo
  apply combine ne (Nat.gcd_dvd_left ..)
  · exact local_window monic F hp hq ne qp pos rp D sp lp s long
  · simpa only [Nat.mul_comm q p] using
      local_window monic F hq hp ne.symm pq pos rq D sq lq s (last:=last)
        (by simpa only [Nat.mul_comm q p] using long)

/-- The publicly selected sign for the corrected measurement. -/
theorem proper {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (po:Odd p) (qo:Odd q)
    (ne:p≠q) (pq:p<2*q) (qp:q<2*p) (pos:0<H.natDegree) (D : ℤ)
    (sp:Smooth F p) (sq:Smooth F q) (lp:LocalCM F D p) (lq:LocalCM F D q)
    (up:D.gcd p=1) (uq:D.gcd q=1) (s:ℤ) {last : ℕ}
    (long:CubicHasseContent.cutoff (p*q)≤last) :
    (window monic F H.natDegree (p*q) s last=p ∨ window monic F H.natDegree (p*q) s last=q) ↔
      jacobiSym D (p*q)= -1 := by
  rw [spectrum monic F po qo ne pq qp pos (Or.inl rfl) (Or.inl rfl) D sp sq lp lq s long,
    jacobiSym.mul_right]
  have pp:=(Fact.out : p.Prime).one_lt
  have qq:=(Fact.out : q.Prime).one_lt
  have left : p*q≠p := by exact ne_of_gt (by nlinarith)
  have right : p*q≠q := by exact ne_of_gt (by nlinarith)
  rcases jacobiSym.eq_one_or_neg_one up with a|a <;>
    rcases jacobiSym.eq_one_or_neg_one uq with b|b <;> simp_all
  omega

end PrimeFactors.CubicHasseClassPolynomialContent
