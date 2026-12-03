import PrimeFactors.CubicHasseSeparation
import PrimeFactors.CubicHasseTranslationObstruction
import PrimeFactors.CubicHasseFrobenius
import Mathlib.RingTheory.Polynomial.Content

/-! The part of the translated cubic's coefficient content supported on
a balanced squarefree product, and its recovery from consecutive values. -/
noncomputable section
namespace PrimeFactors.CubicHasseContent

open Polynomial Finset CubicHasseCoefficient CubicHasseSeparation
open scoped Polynomial Classical
open private local_read from PrimeFactors.CubicHasseSeparation
open private power_degree from PrimeFactors.CubicHasseCoefficient
open private product_half from PrimeFactors.TranslatedHasse

/-- Last translation offset needed, computed from the product alone. -/
def cutoff (N : ℕ) := ((48*N+1).sqrt-5)/12

/-- The factor contributed by the prime's own central coefficient. -/
def localPart (F : ℤ[X]) (p : ℕ) :=
  if ((reduction F p)^((p-1)/2)).coeff (p-1)=0 then p else 1

/-- One more value than the last offset. The initial N bounds the gcd. -/
def window (F : ℤ[X]) (N : ℕ) (start : ℤ) (last : ℕ) :=
  N.gcd ((range (last+1)).gcd fun j => (reading F N (start+j)).natAbs)

/-- The same N-supported gcd formed from the coefficients of the complete
integer translation polynomial. -/
def coefficientContent (F : ℤ[X]) (N : ℕ) :=
  N.gcd (shift F ((N-1)/2)).content.natAbs

/-- The reduction retains cubic degree and has three separate geometric roots. -/
def SmoothAt (F : ℤ[X]) (p : ℕ) :=
  (reduction F p).natDegree=3 ∧ (reduction F p).Separable

private lemma boundary {N d p q : ℕ} (size : N=p*q)
    (x : 3*d+1≤2*p) (y : 2*d+1≤q) : d≤cutoff N := by
  have product := Nat.mul_le_mul x y
  have square : (12*d+5)^2 ≤ 48*N+1 := by rw [size]; nlinarith
  have root := Nat.le_sqrt'.mpr square
  unfold cutoff
  omega

/-- The slightly sharper cutoff never exceeds the square root of N/3. -/
theorem cutoff_le (N : ℕ) : cutoff N≤(N/3).sqrt := by
  let j := cutoff N
  by_cases zero : j=0
  · change j ≤ _
    rw [zero];exact Nat.zero_le _
  have bound : 12*j+5≤(48*N+1).sqrt := by dsimp [j,cutoff] at zero ⊢; omega
  have sq := Nat.le_sqrt'.mp bound
  apply Nat.le_sqrt'.mpr
  apply (Nat.le_div_iff_mul_le (by decide : 0<3)).mpr
  change j^2*3≤N
  nlinarith

/-- The degree cap holds independently at each characteristic. -/
theorem cross_degree {p q k : ℕ} [Fact p.Prime] (hq : q=2*k+1)
    (diff : p≠q) (band : q<2*p) {G : (ZMod p)[X]} (deg : G.natDegree≤3) :
    (shift G k).natDegree≤cutoff (p*q) ∧ (shift G k).natDegree<p := by
  let d := (shift G k).natDegree
  have basic : d≤k := degree deg k
  have y : 2*d+1≤q := by omega
  have x : 3*d+1≤2*p := by
    rcases lt_or_gt_of_ne diff with lt|gt
    · have power:=power_degree deg k
      have c:=HasseShiftDegree.degree_from_carry (G^k) (2*k) (by omega)
      have cap := (le_min_iff.mp c).2
      rw [Nat.mod_eq_sub_mod (by omega : p≤2*k),Nat.mod_eq_of_lt (by omega)] at cap
      change d≤p-1-(2*k-p) at cap
      have pos:=(Fact.out : p.Prime).pos
      omega
    · omega
  exact ⟨boundary rfl x y,by omega⟩

private lemma value_dvd {p : ℕ} (x : ℤ) : p∣x.natAbs ↔ (x:ZMod p)=0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,←Int.natAbs_dvd_natAbs];simp

private lemma interpolates {p : ℕ} [Fact p.Prime] (G : (ZMod p)[X]) (s : ℤ)
    (short : G.natDegree<p) (all : ∀j≤G.natDegree,G.eval ((s:ZMod p)+(j:ℕ))=0) :
    G=0 := by
  let f (i : Fin (G.natDegree+1)) := (s:ZMod p)+(i.val:ZMod p)
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero G (f:=f)
  · intro i j eq
    apply Fin.ext
    apply CharP.natCast_injOn_Iio (ZMod p) p (show i.val<p by omega) (show j.val<p by omega)
    exact add_left_cancel eq
  · intro i;exact all i.val (by omega)
  · simp

private lemma window_local {p q h k : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p=2*h+1) (hq : q=2*k+1) (diff : p≠q) (band : q<2*p)
    {F : ℤ[X]} (deg : F.natDegree≤3) (sm : SmoothAt F p) (s : ℤ)
    {last : ℕ} (long : cutoff (p*q)≤last) :
    p∣window F (p*q) s last ↔ ((reduction F p)^h).coeff (2*h)=0 := by
  let G:=shift (reduction F p) k
  have bounds:=cross_degree hq diff band sm.1.le
  have nz : G≠0 := CubicHasseTranslationObstruction.partner_shift hq (Ne.symm diff) band sm.1 sm.2
  rw [window,Nat.dvd_gcd_iff,and_iff_right (dvd_mul_right p q),Finset.dvd_gcd_iff]
  constructor
  · intro all
    by_contra own
    apply nz
    apply interpolates G s bounds.2
    intro j bj
    have len : G.natDegree≤last := bounds.1.trans long
    have e:=(value_dvd _).mp (all j (mem_range.mpr (by omega)))
    rw [local_read hp hq deg,Int.cast_add,Int.cast_natCast] at e
    exact (mul_eq_zero.mp e).resolve_left own
  · intro own j _
    apply (value_dvd _).mpr
    rw [local_read hp hq deg,own,zero_mul]

private lemma divides_content {p : ℕ} (P : ℤ[X]) :
    p∣P.content.natAbs ↔ P.map (Int.castRingHom (ZMod p))=0 := by
  rw [←Int.natCast_dvd_natCast,Int.natCast_natAbs,dvd_abs,dvd_content_iff_C_dvd,C_dvd_iff_dvd_coeff]
  constructor
  · intro all
    ext j
    rw [coeff_map,coeff_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (all j)
  · intro eq j
    have e:=congrArg (fun Q : (ZMod p)[X] => Q.coeff j) eq
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simpa only [coeff_map,coeff_zero] using e)

private lemma coefficients_local {p q h k : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p=2*h+1) (hq : q=2*k+1) (diff : p≠q) (band : q<2*p)
    {F : ℤ[X]} (sm : SmoothAt F p) :
    p∣coefficientContent F (p*q) ↔ ((reduction F p)^h).coeff (2*h)=0 := by
  have nz:=CubicHasseTranslationObstruction.partner_shift hq (Ne.symm diff) band sm.1 sm.2
  rw [coefficientContent,Nat.dvd_gcd_iff,and_iff_right (dvd_mul_right p q),
    divides_content,CubicHasseFrobenius.map_shift,product_half hp hq]
  change shift (reduction F p) (h+p*k)=0 ↔ _
  rw [CubicHasseFrobenius.polynomial_product hp sm.1.le,mul_eq_zero,
    or_iff_left (pow_ne_zero _ nz),C_eq_zero]

private lemma combine {p q d : ℕ} [Fact p.Prime] [Fact q.Prime] (diff : p≠q)
    (divides : d∣p*q) {P Q : Prop} [Decidable P] [Decidable Q] (atP : p∣d ↔ P) (atQ : q∣d ↔ Q) :
    d=(if P then p else 1)*(if Q then q else 1) := by
  have one {l : ℕ} (prime : l.Prime) {A : Prop} [Decidable A] (test : l∣d ↔ A) :
      d.gcd l=if A then l else 1 := by
    by_cases hit : A
    · rw [if_pos hit,Nat.gcd_eq_right (test.mpr hit)]
    · rw [if_neg hit,Nat.gcd_comm]
      exact prime.coprime_iff_not_dvd.mpr (fun z=>hit (test.mp z))
  rw [←one Fact.out atP,←one Fact.out atQ]
  exact ((Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime
    ((Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr diff)).mpr divides).symm

/-- For any window at least as long as the public cutoff, the result also
equals the bounded polynomial content. Both are exactly the product of the
primes at which the own local coefficient vanishes. -/
theorem spectrum {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (oddp : Odd p) (oddq : Odd q)
    (diff : p≠q) (pq : p<2*q) (qp : q<2*p) {F : ℤ[X]} (deg : F.natDegree≤3)
    (sp : SmoothAt F p) (sq : SmoothAt F q) (s : ℤ) {last : ℕ} (long : cutoff (p*q)≤last) :
    window F (p*q) s last=localPart F p*localPart F q ∧
    coefficientContent F (p*q)=localPart F p*localPart F q := by
  obtain ⟨h,hp⟩:=oddp
  obtain ⟨k,hq⟩:=oddq
  have lp : p-1=2*h := by omega
  have lq : q-1=2*k := by omega
  simp only [localPart,lp,lq,show 2*h/2=h by omega,show 2*k/2=k by omega]
  constructor
  · apply combine diff (Nat.gcd_dvd_left ..)
    · exact window_local hp hq diff qp deg sp s long
    · simpa only [Nat.mul_comm q p] using
        window_local hq hp (Ne.symm diff) pq deg sq s (last:=last) (by simpa only [Nat.mul_comm q p] using long)
  · apply combine diff (Nat.gcd_dvd_left ..)
    · exact coefficients_local hp hq diff qp sp
    · simpa only [Nat.mul_comm q p] using coefficients_local hq hp (Ne.symm diff) pq sq

/-- The same result is the gcd over all integer translations, formulated
by its universal divisibility property so no infinite list is needed. -/
theorem divides_all {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (oddp : Odd p) (oddq : Odd q)
    (diff : p≠q) (pq : p<2*q) (qp : q<2*p) {F : ℤ[X]} (deg : F.natDegree≤3)
    (sp : SmoothAt F p) (sq : SmoothAt F q) (z : ℕ) :
    z∣coefficientContent F (p*q) ↔ z∣p*q ∧ ∀c : ℤ,z∣(reading F (p*q) c).natAbs := by
  let J := cutoff (p*q)
  have eq (s : ℤ) : window F (p*q) s J=coefficientContent F (p*q) := by
    have result:=spectrum oddp oddq diff pq qp deg sp sq s (last:=J) le_rfl
    exact result.1.trans result.2.symm
  constructor
  · intro dv
    refine ⟨dv.trans (Nat.gcd_dvd_left ..),fun c=>?_⟩
    have all : z∣window F (p*q) c J := (eq c) ▸ dv
    rw [window,Nat.dvd_gcd_iff,Finset.dvd_gcd_iff] at all
    simpa using all.2 0 (mem_range.mpr (Nat.zero_lt_succ J))
  · rintro ⟨zn,all⟩
    rw [←eq 0,window,Nat.dvd_gcd_iff,Finset.dvd_gcd_iff]
    exact ⟨zn,fun i _=>all _⟩

end PrimeFactors.CubicHasseContent
