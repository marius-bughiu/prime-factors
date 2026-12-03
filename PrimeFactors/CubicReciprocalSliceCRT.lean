import PrimeFactors.CubicReciprocalSliceCount
import PrimeFactors.CubicDiscriminantGate

/-! CRT gives an exact square count for the diagonal coefficients at the
actual product index. Removing both repeated-root coefficients in each
prime field gives the squarefree count. -/
namespace PrimeFactors.CubicReciprocalSliceCRT

open Finset CubicReciprocalSlice CubicReciprocalSliceCount CubicPartnerReadings
open scoped Classical
open private two_ne from PrimeFactors.CubicReciprocalSlice

noncomputable def sample (reg : Bool) (n j : ℕ) [NeZero n] :=
  (hits n j).filter fun r=>reg=true → IsUnit (r+1) ∧ IsUnit (r-3)

private theorem local_read {p : ℕ} [Fact p.Prime] (q : ℕ) (r : ZMod p) :
    reading r (p*q)=reading r q := by
  let a : ℤ:=r.val
  have h:=(ZMod.intCast_eq_intCast_iff ..).mpr (local_index a a (Fact.out : p.Prime) q 1)
  simp only [Nat.mul_one,integer_reading] at h
  change (Int.castRingHom (ZMod p)) (reading a (p*q))=(Int.castRingHom (ZMod p)) (reading a q) at h
  simpa only [map_reading,a,Int.coe_castRingHom,Int.cast_natCast,ZMod.natCast_zmod_val] using h

/-- The two excluded coefficient values are exactly the repeated-root locus
of the original diagonal cubic over the prime field. -/
theorem squarefree_iff {p : ℕ} [Fact p.Prime] (r : ZMod p) :
    (r,r)∈CubicRegularCoefficientCount.regular p ↔ r+1≠0 ∧ r-3≠0 := by
  rw [CubicDiscriminantGate.regular_iff]
  change CubicDiscriminantGate.disc r r≠0 ↔ _
  rw [show CubicDiscriminantGate.disc r r=(r+1)*(r-3)^3 by unfold CubicDiscriminantGate.disc;ring]
  simp

private theorem crt_at {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (ne : p≠q) (reg : Bool) (j : ℕ) :
    (sample reg (p*q) j).card=(sample reg p j).card*(sample reg q j).card := by
  let e:=ZMod.chineseRemainder ((Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr ne)
  have cond (z : ZMod (p*q)) : z∈sample reg (p*q) j ↔ e z∈sample reg p j ×ˢ sample reg q j := by
    let l:=(RingHom.fst (ZMod p) (ZMod q)).comp e.toRingHom
    let r:=(RingHom.snd (ZMod p) (ZMod q)).comp e.toRingHom
    have left := map_reading l z j
    have right:= map_reading r z j
    change (e (reading z j)).1=reading (e z).1 j at left
    change (e (reading z j)).2=reading (e z).2 j at right
    simp only [sample,hits,mem_filter,mem_product,mem_univ,true_and]
    rw [←e.injective.eq_iff (a:=reading z j),Prod.ext_iff,left,right,
      ←isUnit_map_iff e (a:=z+1),←isUnit_map_iff e (a:=z-3),map_add,map_one,map_sub,map_ofNat,
      Prod.isUnit_iff,Prod.isUnit_iff]
    change (_ ∧ _) ∧ (_ → (_ ∧ _) ∧ (_ ∧ _)) ↔ (_ ∧ (_ → _ ∧ _)) ∧ (_ ∧ (_ → _ ∧ _))
    tauto
  rw [←card_product]
  apply card_bij (fun z _=>e z) (fun z h=>(cond z).mp h) (fun _ _ _ _ eq=>e.injective eq)
  intro x hx;exact ⟨e.symm x,(cond _).mpr (by simpa using hx),e.apply_symm_apply _⟩

private theorem prime_count {p : ℕ} [Fact p.Prime] (po : 2<p) {j : ℕ} (jp : 1<j) (jo : Odd j) (reg : Bool) :
    (sample reg p j).card=if reg then K p j-2 else K p j := by
  cases reg
  · simpa [sample] using local_count po jp jo
  · simpa [sample,regularHits,isUnit_iff_ne_zero] using regular_count po jp

private theorem same_index {p : ℕ} [Fact p.Prime] (reg : Bool) (q : ℕ) :
    sample reg p (p*q)=sample reg p q := by ext r;simp only [sample,hits,mem_filter,local_read]

private theorem at_one {p : ℕ} [Fact p.Prime] (po : 2<p) (reg : Bool) :
    (sample reg p 1).card=if reg then p-2 else p := by
  have full : hits p 1=univ:=by ext r;simp [hits,reading]
  cases reg
  · simp [sample,full]
  · have ne : (-1:ZMod p)≠3:=by
      intro e;apply pow_ne_zero 2 (by exact two_ne po);linear_combination -e
    have eq : sample true p 1=(univ.erase (3:ZMod p)).erase (-1):=by
      ext r;simp only [sample,full,mem_filter,mem_univ,true_and,forall_const,isUnit_iff_ne_zero,
        mem_erase,and_true,sub_ne_zero]
      have h : r+1≠0 ↔ r≠ -1:=by constructor <;> intro a b <;> apply a <;> linear_combination b
      rw [h]
    rw [eq,card_erase_of_mem (mem_erase.mpr ⟨ne,mem_univ _⟩),card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
    change p-1-1=p-2;omega

/-- At index one every permitted diagonal coefficient passes; this is the
denominator for uniform sampling, with or without both unit conditions. -/
theorem denominator {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (ne : p≠q) (po : 2<p) (qo : 2<q) (reg : Bool) :
    (sample reg (p*q) 1).card=(if reg then p-2 else p)*(if reg then q-2 else q) := by
  rw [crt_at ne,at_one po,at_one qo]

/-- All pq diagonal rows, or those squarefree at both primes. -/
theorem count {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (ne : p≠q) (po : 2<p) (qo : 2<q) (reg : Bool) :
    (sample reg (p*q) (p*q)).card=(if reg then K p q-2 else K p q)^2 := by
  have swap : sample reg q (p*q)=sample reg q p:=
    (congrArg (fun j=>sample reg q j) (Nat.mul_comm p q)).trans (same_index reg p)
  rw [crt_at ne,same_index reg q,swap,prime_count po (by omega) ((Fact.out : q.Prime).odd_of_ne_two (by omega)),
    prime_count qo (by omega) ((Fact.out : p.Prime).odd_of_ne_two (by omega)),symmetric q p,pow_two]

end PrimeFactors.CubicReciprocalSliceCRT
