import PrimeFactors.AdaptiveByteReadings
import PrimeFactors.PrimePowerSumCollisions

/-! # Exact weights of the four adaptive readings at a fixed product suffix

The first residue is uniform among all units modulo the supplied power of two.
Its partner is uniquely determined by the public product in that group. -/

namespace PrimeFactors.AdaptiveByteFrequency

open Finset AdaptiveByteReadings
open NinthPrefixRefinement (raw)
open private PrimeFactors.AdaptiveByteReadings.value_congr PrimeFactors.AdaptiveByteReadings.next_congr from PrimeFactors.AdaptiveByteReadings
open private PrimeFactors.PrimePowerSumCollisions.card_lift from PrimeFactors.PrimePowerSumCollisions

abbrev U (h : ℕ) := (ZMod (2^h))ˣ

/-- Adaptive two-bit transcript on the ordered residues with fixed product. -/
noncomputable def code {h : ℕ} (r a : U h) := transcript a.val.val (a⁻¹*r).val.val

/-- Signed byte of the canonical representatives of these residues. -/
noncomputable def output {h : ℕ} (r a : U h) := TripledDyadicPrefix.oriented (a.val.val+(a⁻¹*r).val.val)

private theorem bounded {h : ℕ} (r a : U h) : code r a<4 := by
  let p:=a.val.val
  let q:=(a⁻¹*r).val.val
  have bit (j : ℕ) : raw 32 p q j<2 := Nat.mod_lt _ (by decide)
  change 2*raw 32 p q 4+raw 32 p q (next (p*q) (raw 32 p q 4))<4
  have h1:=bit 4; have h2:=bit (next (p*q) (raw 32 p q 4)); omega

private noncomputable abbrev project {h : ℕ} (d : 5≤h) := ZMod.unitsMap (pow_dvd_pow 2 d)

private theorem projected {h : ℕ} (d : 5≤h) (a : U h) : (project d a).val.val=a.val.val%32 := by
  change ((a.val.cast : ZMod 32)).val=a.val.val%32
  rw [ZMod.cast_eq_val,ZMod.val_natCast]

private theorem odd {h : ℕ} (d : 5≤h) (a : U h) : Odd a.val.val := by
  have c:=(ZMod.val_coe_unit_coprime a).of_dvd_right (dvd_pow_self 2 (by omega : h≠0))
  exact Nat.coprime_two_right.mp c

private theorem project_code {h : ℕ} (d : 5≤h) (r a : U h) : code r a=code (project d r) (project d a) := by
  let p:=a.val.val
  let q:=(a⁻¹*r).val.val
  have col (j : ℕ) : raw 32 p q j=raw 32 (p%32) (q%32) j :=
    DyadicParityLaneCollapse.reduce_factors (by decide) (by decide) (odd d a) (odd d (a⁻¹*r)) j
  have prod : p*q≡(p%32)*(q%32) [MOD 32] := Nat.mul_mod ..
  dsimp only [code]
  rw [←map_inv,←map_mul,projected,projected]
  change transcript p q=transcript (p%32) (q%32)
  simp only [transcript,col,PrimeFactors.AdaptiveByteReadings.next_congr prod]

-- At modulus 32 there are sixteen odd first-factor residues and four words.
private theorem base : ∀ r : U 5,r.val.val%8=1 → ∀ i : Fin 4,
    (univ.filter (fun a : U 5=>code r a=i.val)).card=4 := by decide +kernel

/-- Each two-bit transcript has the same number of ordered residue pairs at
any fixed finer product, already from modulus 32 onward. -/
theorem transcript_count {h : ℕ} (d : 5≤h) (r : U h) (gate : r.val.val%8=1) (i : Fin 4) :
    (univ.filter (fun a : U h=>code r a=i.val)).card=2^(h-3) := by
  let S:=univ.filter fun a : U 5=>code (project d r) a=i.val
  have eq : univ.filter (fun a : U h=>code r a=i.val)=univ.filter (fun a=>project d a∈S) := by
    ext a; simp only [S,mem_filter,mem_univ,true_and,←project_code]
  have ok : (project d r).val.val%8=1 := by rw [projected,Nat.mod_mod_of_dvd _ (by decide : 8∣32),gate]
  rw [eq,←sum_card_fiberwise_eq_card_filter]
  simp only [project,PrimeFactors.PrimePowerSumCollisions.card_lift (by decide : 0<5) d,sum_const,smul_eq_mul,S,base _ ok]
  rw [show h-3=2+(h-5) by omega,pow_add]; rfl

private theorem same_product {h : ℕ} (r a : U h) : a.val.val*(a⁻¹*r).val.val≡r.val.val [MOD 2^h] := by
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  simp only [Nat.cast_mul,ZMod.natCast_zmod_val,Units.val_mul,Units.val_inv_eq_inv_val]
  rw [←mul_assoc]; simp

/-- The integer decoder also applies to these canonical residues. -/
theorem decode_output {h : ℕ} (depth : 8≤h) (r a : U h) (gate : r.val.val%8=1) :
    output r a=value r.val.val (code r a) := by
  have prod:= (same_product r a).of_dvd (show 256∣2^h from pow_dvd_pow 2 depth)
  exact (decode (Eq.trans (prod.of_dvd (by decide : 8∣256)) gate)).trans
    (PrimeFactors.AdaptiveByteReadings.value_congr prod _)

/-- The exact weight of any signed byte in an arbitrarily long fixed product
suffix. A byte outside the four-element menu has an empty fiber. -/
theorem output_count {h : ℕ} (depth : 8≤h) (r : U h) (gate : r.val.val%8=1) (s : ℕ) :
    (univ.filter (fun a : U h=>output r a=s)).card=if s∈answers r.val.val then 2^(h-3) else 0 := by
  have image_size : ((range 4).image (value r.val.val)).card=(range 4).card := by
    simpa only [card_range] using card_answers gate
  have inj:=card_image_iff.mp image_size
  split_ifs with hs
  · obtain ⟨k,small,rfl⟩:=mem_image.mp hs
    have eq : univ.filter (fun a : U h=>output r a=value r.val.val k)=univ.filter (fun a=>code r a=k) := by
      ext a
      simp only [mem_filter,mem_univ,true_and,decode_output depth r a gate]
      exact ⟨fun v=>inj (mem_range.mpr (bounded r a)) small v,congrArg (value r.val.val)⟩
    rw [eq]; exact transcript_count (by omega) r gate ⟨k,mem_range.mp small⟩
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_not_mem
    intro a ha; apply hs
    rw [←(mem_filter.mp ha).2,decode_output depth r a gate]
    exact mem_image_of_mem _ (mem_range.mpr (bounded r a))

/-- A product-dependent guess chosen before either parity has success at
most one quarter in this uniform ordered-residue population. -/
theorem guess_ceiling {h : ℕ} (depth : 8≤h) (r : U h) (gate : r.val.val%8=1) (guess : U h → ℕ) :
    4*(univ.filter (fun a : U h=>output r a=guess r)).card≤Fintype.card (U h) := by
  rw [output_count depth r gate,ZMod.card_units_eq_totient,Nat.totient_prime_pow Nat.prime_two (by omega)]
  rw [show h-1=2+(h-3) by omega,pow_add]; split <;> simp

/-- The finite sampling rule matters. Among increasing distinct primes below
64, just one pair has public residue one modulo 256. -/
theorem tiny_prime_population :
    (29*53)%256=1 ∧ TripledDyadicPrefix.oriented (29+53)=82 ∧
    ∀ p q : Fin 64,p.val<q.val → p.val.Prime → q.val.Prime → (p.val*q.val)%256=1 → p.val=29 ∧ q.val=53 := by
  decide +kernel

end PrimeFactors.AdaptiveByteFrequency
