import PrimeFactors.CubicBaseAgreement
import PrimeFactors.MaskedPrimeErrorSlope
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.NormNum.LegendreSymbol

/-! # Cubic orientations at two primes with one fixed character modulus

We count complete residue classes at the padded modulus times a fixed
auxiliary prime. Counts give equal mass to classes, independent of how
many small primes represent any particular class. -/
namespace PrimeFactors.CubicBaseClassPopulation

open Finset CubicBaseAgreement
open scoped Classical
open private PrimeFactors.MaskedPrimeErrorSlope.symbol_pow from PrimeFactors.MaskedPrimeErrorSlope
open private PrimeFactors.CubicBaseAgreement.agrees_mod from PrimeFactors.CubicBaseAgreement

variable {p q d : ℕ} [Fact d.Prime]

noncomputable def negatives (d : ℕ) [Fact d.Prime] : Finset (ZMod d) :=
  univ.filter fun z => quadraticChar (ZMod d) z = -1

theorem negatives_card (odd : d≠2) : (negatives d).card = (d-1)/2 := by
  let χ := quadraticChar (ZMod d)
  have term (x : ZMod d) : 2*(if χ x = -1 then (1:ℤ) else 0) =
      1-(if x=0 then 1 else 0)-χ x := by
    by_cases zero : x=0
    · subst x; simp [χ]
    · rcases quadraticChar_dichotomy zero with h|h <;> change χ x = _ at h <;> simp [h,zero]
  have total := sum_congr (show (univ : Finset (ZMod d))=univ from rfl) (fun x _ => term x)
  rw [←mul_sum,sum_boole,sum_sub_distrib,sum_sub_distrib,
    quadraticChar_sum_zero (by rwa [ZMod.ringChar_zmod_n] : ringChar (ZMod d)≠2)] at total
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,ZMod.card,sum_ite_eq',mem_univ,if_true,
    sub_zero] at total
  change (univ.filter (fun x => χ x = -1)).card=_
  omega

private theorem root_iff (l : ℕ) [Fact l.Prime] (r : ℤ) : RootAt l r ↔ (r : ZMod l)^2+r+1=0 := by
  unfold RootAt
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_add,Int.cast_pow,Int.cast_one]

private theorem orientations {l : ℕ} [Fact l.Prime] (unramified : l≠3) {r : ℤ}
    (root : RootAt l r) :
    (r : ZMod l) ≠ (r : ZMod l)^2 ∧
    ∀ x : ZMod l, x^2+x+1=0 ↔ x=(r:ZMod l) ∨ x=(r:ZMod l)^2 := by
  let u : ZMod l := r
  have hu : u^2+u+1=0 := (root_iff l r).mp root
  have e : u+u^2= -1 := by linear_combination hu
  have cube : u^3=1 := by linear_combination (u-1)*hu
  have ne : u≠u^2 := by
    intro same
    have split : u*(u-1)=0 := by linear_combination -same
    rcases mul_eq_zero.mp split with z|o
    · simp [z] at hu
    · rw [sub_eq_zero.mp o] at hu
      have three : (3:ZMod l)=0 := by linear_combination hu
      exact unramified ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp
        ((ZMod.natCast_zmod_eq_zero_iff_dvd 3 l).mp three))
  refine ⟨ne,fun x => ?_⟩
  have fac : (x-u)*(x-u^2)=x^2+x+1 := by linear_combination cube-x*e
  rw [←fac,mul_eq_zero,sub_eq_zero,sub_eq_zero]

private theorem local_exists (l : ℕ) [Fact l.Prime] (one : l%3=1) :
    ∃ z : ZMod l, z^2+z+1=0 := by
  have div : 3 ∣ Fintype.card (ZMod l)ˣ := by
    rw [(Nat.prime_iff_card_units _).mp Fact.out,Nat.dvd_iff_mod_eq_zero]
    omega
  have count := IsCyclic.card_orderOf_eq_totient (α:=(ZMod l)ˣ) div
  obtain ⟨u,mem⟩ := Finset.card_pos.mp (count ▸ (by decide : 0<Nat.totient 3))
  have order := (mem_filter.mp mem).2
  have cube : (u:ZMod l)^3=1 := by
    have e : u^3=1 := order ▸ pow_orderOf_eq_one u
    exact congrArg Units.val e
  have nontrivial : (u:ZMod l)≠1 := by
    intro eq
    have unit : u=1 := Units.ext eq
    rw [unit,orderOf_one] at order
    contradiction
  have product : ((u:ZMod l)-1)*((u:ZMod l)^2+u+1)=0 := by linear_combination cube
  exact ⟨u,(mul_eq_zero.mp product).resolve_left (sub_ne_zero.mpr nontrivial)⟩

/-- A common integer reference exists whenever the two distinct prime
fields each contain elements of order three. -/
theorem reference_exists [Fact p.Prime] [Fact q.Prime] (pq : p.Coprime q)
    (oneP : p%3=1) (oneQ : q%3=1) : ∃ r : ℤ, RootAt p r ∧ RootAt q r := by
  obtain ⟨a,ha⟩ := local_exists p oneP
  obtain ⟨b,hb⟩ := local_exists q oneQ
  let e := ZMod.chineseRemainder pq
  let z := e.symm (a,b)
  have eq : (((z.val:ℤ):ZMod p),((z.val:ℤ):ZMod q))=(a,b) := by
    change (↑(z.val:ℤ) : ZMod p × ZMod q)=(a,b)
    rw [←map_intCast e,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact e.apply_symm_apply _
  refine ⟨z.val,(root_iff _ _).mpr ?_,(root_iff _ _).mpr ?_⟩
  · rwa [(Prod.mk.inj eq).1]
  · rwa [(Prod.mk.inj eq).2]

/-- The order of the four CRT coordinates is padding, first prime,
second prime and auxiliary prime. -/
private noncomputable def crt (pq : p.Coprime q) (pad : Nat.Coprime 18480 (p*q))
    (aux : (18480*(p*q)).Coprime d) : ZMod (18480*(p*q)*d) ≃+*
    (ZMod 18480 × (ZMod p × ZMod q)) × ZMod d :=
  (ZMod.chineseRemainder aux).trans (((ZMod.chineseRemainder pad).trans
    ((RingEquiv.refl _).prodCongr (ZMod.chineseRemainder pq))).prodCongr (RingEquiv.refl _))

variable (pq : p.Coprime q) (pad : Nat.Coprime 18480 (p*q)) (aux : (18480*(p*q)).Coprime d)

/-- All full residue classes with a selected pair of local orientations,
padding residue one, and auxiliary character minus one. -/
noncomputable def classes (S : Finset (ZMod p × ZMod q)) : Finset (ZMod (18480*(p*q)*d)) :=
  ((({1} : Finset (ZMod 18480)) ×ˢ S) ×ˢ negatives d).map
    (crt pq pad aux).symm.toEquiv.toEmbedding

theorem classes_card (odd : d≠2) (S : Finset (ZMod p × ZMod q)) :
    (classes pq pad aux S).card=S.card*((d-1)/2) := by
  simp only [classes,card_map,card_product,card_singleton,one_mul,negatives_card odd]

theorem mem_classes (S : Finset (ZMod p × ZMod q)) (s : ℤ) :
    (s : ZMod (18480*(p*q)*d))∈classes pq pad aux S ↔
    (s : ZMod 18480)=1 ∧ ((s : ZMod p),(s : ZMod q))∈S ∧ legendreSym d s= -1 := by
  unfold classes
  rw [mem_map_equiv]
  change crt pq pad aux (s : ZMod _) ∈ _ ↔ _
  rw [map_intCast]
  simp only [mem_product,mem_singleton,negatives,mem_filter,mem_univ,true_and]
  tauto

noncomputable def allOrientations (p q : ℕ) (r : ℤ) : Finset (ZMod p × ZMod q) :=
  ({(r:ZMod p),(r:ZMod p)^2} : Finset _) ×ˢ ({(r:ZMod q),(r:ZMod q)^2} : Finset _)

noncomputable def mixedOrientations (p q : ℕ) (r : ℤ) : Finset (ZMod p × ZMod q) :=
  {((r:ZMod p),(r:ZMod q)^2),((r:ZMod p)^2,(r:ZMod q))}

noncomputable def otherOrientations (p q : ℕ) (r : ℤ) :=
  (allOrientations p q r).erase ((r:ZMod p),(r:ZMod q))

/-- Unrestricted units at both product primes, retaining the same padding
and negative-symbol conditions used in the numerator. -/
noncomputable def unitPairs (p q : ℕ) [NeZero p] [NeZero q] : Finset (ZMod p × ZMod q) :=
  (univ.erase 0) ×ˢ (univ.erase 0)

theorem unit_classes_card [NeZero p] [NeZero q] (odd : d≠2) :
    (classes pq pad aux (unitPairs p q)).card=((p-1)*(q-1))*((d-1)/2) := by
  simp only [classes_card pq pad aux odd,unitPairs,card_product,card_erase_of_mem (mem_univ _),
    card_univ,ZMod.card]

section Reference
variable [Fact p.Prime] [Fact q.Prime]
variable (p3 : p≠3) (q3 : q≠3) {r : ℤ} (rp : RootAt p r) (rq : RootAt q r)
include p3 q3 rp rq

/-- The all-orientations table exhausts the two local cubic root conditions. -/
theorem all_iff (s : ℤ) : ((s:ZMod p),(s:ZMod q))∈allOrientations p q r ↔
    RootAt p s ∧ RootAt q s := by
  simp only [allOrientations,mem_product,mem_insert,mem_singleton,root_iff,
    (orientations p3 rp).2,(orientations q3 rq).2]

/-- Among eligible pairs, membership in either off-diagonal orientation
is exactly the public gcd of the integer difference giving a proper factor. -/
theorem mixed_iff (ne : p≠q) (s : ℤ) (sp : RootAt p s) (sq : RootAt q s) :
    ((s:ZMod p),(s:ZMod q))∈mixedOrientations p q r ↔
    1<(readouts (p*q) r s).1 ∧ (readouts (p*q) r s).1<p*q := by
  rw [separates_iff Fact.out Fact.out ne p3 q3 rp rq sp sq,
    PrimeFactors.CubicBaseAgreement.agrees_mod,PrimeFactors.CubicBaseAgreement.agrees_mod]
  obtain ⟨np,optsP⟩ := orientations p3 rp
  obtain ⟨nq,optsQ⟩ := orientations q3 rq
  have lp := (optsP _).mp ((root_iff _ _).mp sp)
  have lq := (optsQ _).mp ((root_iff _ _).mp sq)
  simp only [mixedOrientations,mem_insert,mem_singleton,Prod.mk.injEq]
  rcases lp with hp|hp <;> rcases lq with hq|hq <;> simp [hp,hq,np,nq,np.symm,nq.symm]

/-- A different orientation excludes all lifts having the reference's
residue modulo pq, while retaining every choice of nonsquare modulo d. -/
theorem other_iff (s : ℤ) : ((s:ZMod p),(s:ZMod q))∈otherOrientations p q r ↔
    RootAt p s ∧ RootAt q s ∧ ¬((s:ZMod p)=(r:ZMod p) ∧ (s:ZMod q)=(r:ZMod q)) := by
  rw [otherOrientations,mem_erase,all_iff p3 q3 rp rq,ne_eq,Prod.mk.injEq]
  tauto

/-- Four equally frequent orientations give two separating choices.
Three orientations remain after excluding the reference orientation. -/
theorem population (odd : d≠2) :
    (classes pq pad aux (allOrientations p q r)).card=4*((d-1)/2) ∧
    (classes pq pad aux (mixedOrientations p q r)).card=2*((d-1)/2) ∧
    (classes pq pad aux (otherOrientations p q r)).card=3*((d-1)/2) := by
  have np := (orientations p3 rp).1
  have nq := (orientations q3 rq).1
  have all : (allOrientations p q r).card=4 := by
    simp only [allOrientations,card_product,card_pair np,card_pair nq]
  have cross : ((r:ZMod p),(r:ZMod q)^2)≠((r:ZMod p)^2,(r:ZMod q)) := fun e => np (congrArg Prod.fst e)
  have self : ((r:ZMod p),(r:ZMod q))∈allOrientations p q r := by simp [allOrientations]
  simp only [classes_card pq pad aux odd,otherOrientations,card_erase_of_mem self,
    all,mixedOrientations,card_pair cross]
  decide

/-- In a uniform draw from the padding-one, sign-negative unit classes,
the class fraction for two primitive cubic roots is 4/φ(pq). With a
fixed reference root the fraction giving a proper gcd is 2/φ(pq). -/
theorem acquisition (odd : d≠2) :
    ((p-1)*(q-1))*(classes pq pad aux (allOrientations p q r)).card =
      4*(classes pq pad aux (unitPairs p q)).card ∧
    ((p-1)*(q-1))*(classes pq pad aux (mixedOrientations p q r)).card =
      2*(classes pq pad aux (unitPairs p q)).card := by
  obtain ⟨all,mixed,_⟩ := population pq pad aux p3 q3 rp rq odd
  rw [all,mixed,unit_classes_card pq pad aux odd]
  constructor <;> ring

set_option exponentiation.threshold 8192 in
/-- The two costs at the lower endpoint of the 1024-bit prime interval. -/
theorem full_width (odd : d≠2) (pl : 2^1023≤p) (ql : 2^1023≤q) :
    2^2044*(classes pq pad aux (allOrientations p q r)).card <
      (classes pq pad aux (unitPairs p q)).card ∧
    2^2045*(classes pq pad aux (mixedOrientations p q r)).card <
      (classes pq pad aux (unitPairs p q)).card := by
  obtain ⟨all,mixed,_⟩ := population pq pad aux p3 q3 rp rq odd
  rw [all,mixed,unit_classes_card pq pad aux odd,←Nat.mul_assoc,←Nat.mul_assoc]
  have height : ¬(2^1023).Prime := Nat.Prime.not_prime_pow (by decide)
  have pNe : p≠2^1023 := fun e => height (e ▸ (Fact.out : p.Prime))
  have qNe : q≠2^1023 := fun e => height (e ▸ (Fact.out : q.Prime))
  have a : 2^1023≤p-1 := by omega
  have b : 2^1023≤q-1 := by omega
  have ne := (Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mp pq
  have den : (2^1023)*(2^1023)<(p-1)*(q-1) := by
    rcases lt_or_ge (2^1023) (p-1) with strict|flat
    · exact Nat.mul_lt_mul_of_lt_of_le strict b ((Nat.two_pow_pos _).trans_le b)
    · exact Nat.mul_lt_mul_of_le_of_lt a (by omega) ((Nat.two_pow_pos _).trans_le a)
  have dp := (Fact.out : d.Prime).two_le
  have scaled := Nat.mul_lt_mul_of_pos_right den (by omega : 0<(d-1)/2)
  constructor <;> exact scaled

/-- Dirichlet supplies a prime in every counted orientation class above any
threshold. No finite endpoint, density estimate, or equidistribution rate enters. -/
theorem primes_in_each {x : ZMod (18480*(p*q)*d)}
    (mem : x∈classes pq pad aux (allOrientations p q r)) (L : ℕ) :
    ∃ s > L, s.Prime ∧ (s:ZMod (18480*(p*q)*d))=x := by
  have atX : ((x.val : ℤ) : ZMod (18480*(p*q)*d))=x := by simp
  obtain ⟨padding,localPair,sym⟩ := (mem_classes pq pad aux _ x.val).mp (atX ▸ mem)
  obtain ⟨left,right⟩ := (all_iff p3 q3 rp rq x.val).mp localPair
  have unitAt (l : ℕ) [Fact l.Prime] (h : RootAt l (x.val:ℤ)) : IsUnit ((x.val : ℤ) : ZMod l) := by
    apply isUnit_iff_ne_zero.mpr
    intro zero
    have eq := (root_iff l _).mp h
    rw [zero] at eq
    norm_num at eq
  have negUnit : IsUnit ((x.val : ℤ) : ZMod d) := by
    apply isUnit_iff_ne_zero.mpr
    intro zero
    unfold legendreSym at sym
    rw [zero,quadraticChar_zero] at sym
    contradiction
  have padUnit : IsUnit ((x.val : ℤ) : ZMod 18480) := by rw [padding]; exact isUnit_one
  have unit : IsUnit x := by
    rw [←atX,←isUnit_map_iff (crt pq pad aux),map_intCast]
    exact Prod.isUnit_iff.mpr ⟨Prod.isUnit_iff.mpr ⟨padUnit,
      Prod.isUnit_iff.mpr ⟨unitAt p left,unitAt q right⟩⟩,negUnit⟩
  exact Nat.forall_exists_prime_gt_and_eq_mod unit L

end Reference

include pq pad in
/-- Prime representatives contribute at the cubic power in the padded
class-one sum as soon as the reciprocal cutoff lies strictly beyond it. -/
theorem supported_cube [Fact p.Prime] [Fact q.Prime] {s T : ℕ} (sp : s.Prime)
    (beyond : s^3<T) (padding : (s:ZMod 18480)=1) (atP : RootAt p s)
    (atQ : RootAt q s) (negative : legendreSym d s= -1) :
    s^3 ≡ 1 [MOD 18480*(p*q)] ∧ MaskedPrimeErrorSlope.term d T (s^3)≠0 := by
  have cube (l : ℕ) [Fact l.Prime] (root : RootAt l s) : (s:ZMod l)^3=1 := by
    have eq := (root_iff l s).mp root
    simp only [Int.cast_natCast] at eq
    linear_combination ((s:ZMod l)-1)*eq
  constructor
  · let e := (ZMod.chineseRemainder pad).trans ((RingEquiv.refl _).prodCongr (ZMod.chineseRemainder pq))
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    apply e.injective
    rw [Nat.cast_pow,Nat.cast_one,map_pow,map_one,map_natCast]
    exact Prod.ext (by change (s:ZMod 18480)^3=1; simp [padding]) (Prod.ext (cube p atP) (cube q atQ))
  · unfold MaskedPrimeErrorSlope.term
    rw [PrimeFactors.MaskedPrimeErrorSlope.symbol_pow,negative,
      ArithmeticFunction.vonMangoldt_apply_pow (by decide : 3≠0),ArithmeticFunction.vonMangoldt_apply_prime sp]
    apply mul_ne_zero (mul_ne_zero (Real.log_pos (by exact_mod_cast sp.one_lt)).ne' (by norm_num))
    apply sub_ne_zero.mpr
    exact (one_div_lt_one_div_of_lt (by exact_mod_cast (pow_pos sp.pos 3)) (by exact_mod_cast beyond)).ne'

/-- Four actual prime representatives, all for the same padded auxiliary.
The reference is the third prime on this list. -/
theorem control : ∃ hd : Fact (Nat.Prime 729913799),
    729913799 % (18480*2257) = (18480*2257)/2-1 ∧
    ∀ z∈([(57583681,61),(104763121,1),(164675281,2257),(545529601,37)] : List (ℕ×ℕ)),
      z.1.Prime ∧ z.1%18480=1 ∧ RootAt 2257 z.1 ∧ @legendreSym 729913799 hd z.1= -1 ∧
      (readouts 2257 164675281 z.1).1=z.2 := by
  letI : Fact (Nat.Prime 729913799) := ⟨by norm_num1⟩
  refine ⟨inferInstance,by decide +kernel,?_⟩
  intro z mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl <;>
    refine ⟨by norm_num1,by decide +kernel,by decide +kernel,?_,by decide +kernel⟩ <;>
    norm_num

end PrimeFactors.CubicBaseClassPopulation
