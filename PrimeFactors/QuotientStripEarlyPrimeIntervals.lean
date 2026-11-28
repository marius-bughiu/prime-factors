import PrimeFactors.InteriorBatchPopulation
import PrimeFactors.MixedPrefixSample

/-!
# The short prime intervals used to count the inputs in an initial ratio scan

The analytic premise is InteriorBatchPopulation.Counts, the two explicit
prime-counting inequalities on intervals inside [2^1023,2^1024]. The bounds
here retain the endpoint error when the partner interval has length 2^542.
-/

namespace PrimeFactors.QuotientStripEarlyPrimeIntervals
open Finset InteriorBatchPopulation

set_option exponentiation.threshold 4096
set_option maxRecDepth 4096

noncomputable def anchors := firstPrimes (11*(U/16)) (23*(U/32))
def start (p a b : ℕ) := (p*a+b-1)/b
noncomputable def partners (p a b : ℕ) := firstPrimes (start p a b) (start p a b+2^542)

theorem anchor_mem {p : ℕ} : p∈anchors ↔ p∈Icc (11*(U/16)) (23*(U/32)) ∧ p.Prime := by
  simp only [anchors,firstPrimes,mem_filter]

theorem partner_mem {p q a b : ℕ} : q∈partners p a b ↔
    q∈Icc (start p a b) (start p a b+2^542) ∧ q.Prime := by
  simp only [partners,firstPrimes,mem_filter]

theorem start_bounds {p a b : ℕ} (bp : 0<b) :
    p*a≤start p a b*b ∧ start p a b*b<p*a+b := by
  let x := p*a+b-1
  have split := Nat.mod_add_div x b
  have small := Nat.mod_lt x bp
  have le := Nat.div_mul_le_self x b
  change p*a≤x/b*b ∧ x/b*b<p*a+b
  rw [Nat.mul_comm b (x/b)] at split
  dsimp only [x] at *
  omega

theorem anchor_count (C : Counts) : 2^1009<anchors.card := by
  have h := C.lower (11*(U/16)) (23*(U/32)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [←anchors] at h
  by_contra! small
  exact (by decide +kernel : ¬23*(U/32)-11*(U/16)≤710*(2^1009+57*2^512))
    (h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right small _)))

theorem partner_count (C : Counts) {p a b : ℕ} (hp : p∈anchors) (bp : 0<b)
    (low : 5*b≤4*a) (high : 3*a≤4*b) : 2^532<(partners p a b).card := by
  obtain ⟨pl,pu⟩ := mem_Icc.mp (anchor_mem.mp hp).1
  obtain ⟨bottom,top⟩ := start_bounds (p:=p) (a:=a) bp
  have pa : p≤start p a b :=
    Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left p (by omega : b≤a)).trans bottom) bp
  have upper : (3*start p a b)*b<(4*p+3)*b := by
    nlinarith only [Nat.mul_lt_mul_of_pos_left top (by decide : 0<3),Nat.mul_le_mul_left p high]
  have coeff := Nat.lt_of_mul_lt_mul_right upper
  have room : 4*(23*(U/32))+3+3*2^542≤3*U := by decide +kernel
  have mx : start p a b+2^542≤U := by omega
  have mn : U/2≤start p a b := ((by decide +kernel : U/2≤11*(U/16)).trans pl).trans pa
  have h := C.lower (start p a b) (start p a b+2^542) mn (Nat.le_add_right ..) mx
  rw [Nat.add_sub_cancel_left] at h
  change _≤710*((partners p a b).card+57*2^512) at h
  by_contra! small
  exact (by decide +kernel : ¬(2:ℕ)^542≤710*(2^532+57*2^512))
    (h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right small _)))

attribute [local irreducible] MixedPrefixSample.eligible MixedPrefixSample.primes MixedPrefixSample.ordered

theorem eligible_upper (C : Counts) : MixedPrefixSample.eligible.card≤2^2028 := by
  have h := C.upper (U/2) U (le_refl _) (by decide +kernel) (le_refl _)
  have n : (firstPrimes (U/2) U).card≤2^1014 := by
    by_contra! large
    have too := (Nat.mul_lt_mul_of_pos_left large (by decide : 0<709)).trans_le h
    exact (by decide +kernel : ¬709*2^1014<U-U/2+1+709*(57*2^512)) too
  have sub : MixedPrefixSample.primes⊆firstPrimes (U/2) U := by
    intro p hp
    rw [MixedPrefixSample.primes,mem_filter] at hp
    obtain ⟨w,prime⟩ := hp
    obtain ⟨pl,ph⟩ := mem_Ico.mp w
    apply mem_filter.mpr
    exact ⟨mem_Icc.mpr ⟨(by decide +kernel : U/2=MixedPrefixSample.X) ▸ pl,
      ph.le.trans (by decide +kernel : 2*MixedPrefixSample.X≤U)⟩,prime⟩
  have primeCap := (card_le_card sub).trans n
  have pairs : MixedPrefixSample.eligible⊆MixedPrefixSample.primes ×ˢ MixedPrefixSample.primes := by
    intro t ht
    rw [MixedPrefixSample.eligible,MixedPrefixSample.sample,mem_filter] at ht
    obtain ⟨one,two,_⟩ := MixedPrefixSample.mem_ordered.mp ht.1
    exact mem_product.mpr ⟨one,two⟩
  exact ((card_le_card pairs).trans_eq (card_product ..)).trans
    ((Nat.mul_le_mul primeCap primeCap).trans (by decide +kernel))

end PrimeFactors.QuotientStripEarlyPrimeIntervals
