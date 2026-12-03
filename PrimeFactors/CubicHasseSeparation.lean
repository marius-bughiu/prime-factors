import PrimeFactors.CubicHasseCoefficient

/-! Cost-independent separation criterion for one translated central
coefficient, conditional on one vanishing local Hasse invariant. -/
noncomputable section
namespace PrimeFactors.CubicHasseSeparation

open Finset Polynomial CubicHasseCoefficient
open scoped Polynomial Classical
open private product_half from PrimeFactors.TranslatedHasse
open private power_degree from PrimeFactors.CubicHasseCoefficient

abbrev reduction (F : ℤ[X]) (p : ℕ) := F.map (Int.castRingHom (ZMod p))

private theorem local_read {p q h k : ℕ} [Fact p.Prime] (hp : p=2*h+1) (hq : q=2*k+1)
    {F : ℤ[X]} (deg : F.natDegree≤3) (c : ℤ) :
    (reading F (p*q) c:ZMod p)=((reduction F p)^h).coeff (2*h)*(shift (reduction F p) k).eval (c:ZMod p) := by
  change (Int.castRingHom (ZMod p)) (value F _ c)=_
  rw [map_value,product_half hp hq,local_product hp (natDegree_map_le.trans deg),shift_eval]
  rfl

theorem readout {p q h k : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p=2*h+1) (hq : q=2*k+1)
    (ne : p≠q) {F : ℤ[X]} (deg : F.natDegree≤3)
    (inert : ((reduction F p)^h).coeff (2*h)=0) (ordinary : ((reduction F q)^k).coeff (2*k)≠0)
    (c : ℤ) : (p*q).gcd (reading F (p*q) c).natAbs=p ↔ (shift (reduction F q) h).eval (c:ZMod q)≠0 := by
  let z:=reading F (p*q) c
  have P : (z:ZMod p)=0:=by change (reading F (p*q) c:ZMod p)=0;rw [local_read hp hq deg,inert,zero_mul]
  have Q : (z:ZMod q)=0 ↔ (shift (reduction F q) h).eval (c:ZMod q)=0 := by
    change (reading F (p*q) c:ZMod q)=0 ↔ _
    rw [Nat.mul_comm p q,local_read hq hp deg,mul_eq_zero,or_iff_right ordinary]
  have div (l : ℕ) : (z:ZMod l)=0 ↔ l∣z.natAbs := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,←Int.natAbs_dvd_natAbs];simp
  have pz:=(div p).mp P
  change (p*q).gcd z.natAbs=p ↔ _
  refine Iff.trans ?_ (not_congr Q)
  rw [div q]
  constructor
  · intro eq qz
    have d : q∣p:=eq ▸ Nat.dvd_gcd (dvd_mul_left ..) qz
    exact ne ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp d).symm
  · intro qz;rw [Nat.mul_comm p q]
    exact Nat.gcd_mul_of_coprime_of_dvd ((Fact.out : q.Prime).coprime_iff_not_dvd.mpr qz) pz

def hits (n p : ℕ) [NeZero n] (F : ℤ[X]) := univ.filter fun c : ZMod n=>
  n.gcd (reading F n c.val).natAbs=p

private theorem residue_count {p q : ℕ} [NeZero p] [NeZero q] (co : p.Coprime q)
    (S : Finset (ZMod q)) :
    (univ.filter fun c : ZMod (p*q)=>(c.val:ZMod q)∈S).card=p*S.card := by
  let e:=ZMod.chineseRemainder co
  let T:=univ.filter fun c : ZMod (p*q)=>(c.val:ZMod q)∈S
  have eq : T.map e.toEquiv.toEmbedding=univ×ˢS:=by
    ext z;obtain ⟨c,rfl⟩:=e.surjective z
    have v:=congrArg e (ZMod.natCast_zmod_val c);rw [map_natCast] at v
    rw [mem_map_equiv,show e.toEquiv.symm (e c)=c from e.symm_apply_apply c,mem_product]
    simpa only [T,mem_filter,mem_univ,true_and] using (show (c.val:ZMod q)∈S ↔ (e c).2∈S by rw [←v];rfl)
  have size:=congrArg card eq
  simpa only [card_map,card_product,card_univ,ZMod.card,T] using size

/-- Uniform shifts modulo the whole product. Only the degree of the cross
polynomial enters, and every good residue has exactly p possible lifts. -/
theorem counts {p q h k : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p=2*h+1) (hq : q=2*k+1)
    (ne : p≠q) {F : ℤ[X]} (deg : F.natDegree≤3)
    (inert : ((reduction F p)^h).coeff (2*h)=0) (ordinary : ((reduction F q)^k).coeff (2*k)≠0)
    (cross : shift (reduction F q) h≠0) (band : p<2*q) :
    p*q≤3*(hits (p*q) p F).card ∧ (p<q → 2*(p*q)≤3*(hits (p*q) p F).card) := by
  let G:=shift (reduction F q) h
  let S:=univ.filter fun c : ZMod q=>G.eval c≠0
  have co:=(Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr ne
  have eq : hits (p*q) p F=univ.filter fun c : ZMod (p*q)=>(c.val:ZMod q)∈S := by
    ext c
    simp only [hits,S,mem_filter,mem_univ,true_and,readout hp hq ne deg inert ordinary,Int.cast_natCast,G]
  have cap : (univ.filter fun c : ZMod q=>G.eval c=0).card≤G.natDegree:=by
    apply card_le_degree_of_subset_roots
    intro c hc;exact (mem_roots cross).mpr (mem_filter.mp hc).2
  have total:=filter_card_add_filter_neg_card_eq_card (s:=univ) (fun c : ZMod q=>G.eval c=0)
  rw [card_univ,ZMod.card] at total
  have good : univ.filter (fun c : ZMod q=>¬(fun x : ZMod q=>G.eval x=0) c)=S:=by ext t;simp only [S,mem_filter]
  rw [good] at total
  have count : q≤S.card+G.natDegree:=by omega
  have size:=power_degree (natDegree_map_le.trans deg : (reduction F q).natDegree≤3) h
  have small (lt : p<q) : 2*q≤3*S.card := by
    have b:=HasseShiftDegree.degree_small_partner _ size hp.symm lt
    change 3*G.natDegree≤q at b;omega
  have weak : q≤3*S.card:=by
    rcases lt_or_gt_of_ne ne with l|r
    · have :=small l;omega
    · have b:=HasseShiftDegree.degree_large_partner _ size hp.symm r band
      change 3*G.natDegree≤2*q at b;omega
  rw [eq,residue_count co]
  constructor
  · simpa only [Nat.mul_left_comm p 3] using Nat.mul_le_mul_left p weak
  · intro lt;simpa only [Nat.mul_left_comm p 3,Nat.mul_left_comm p 2] using Nat.mul_le_mul_left p (small lt)

end PrimeFactors.CubicHasseSeparation
