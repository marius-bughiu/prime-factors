import PrimeFactors.OneBitBytePrediction
import PrimeFactors.NinthStoppingPrimeFrequency

/-! # Exact signed-byte certification in increasing width-32 numerator order -/

namespace PrimeFactors.IncreasingByteCertification

open Finset AdaptiveByteFrequency AdaptiveByteReadings
open OneBitBytePrediction (prefixBit)
open private PrimeFactors.AdaptiveByteFrequency.project PrimeFactors.AdaptiveByteFrequency.projected
  PrimeFactors.AdaptiveByteFrequency.project_code PrimeFactors.AdaptiveByteFrequency.bounded
  PrimeFactors.AdaptiveByteFrequency.odd from PrimeFactors.AdaptiveByteFrequency
open private PrimeFactors.PrimePowerSumCollisions.card_lift from PrimeFactors.PrimePowerSumCollisions

/-- The first numerator at which every compatible row has the same signed byte.
The public residue and first coordinate are sufficient to look up this
theoretical stopping point for a row of the census. -/
noncomputable def cutoff (n a : ℕ) : ℕ :=
  let t:=min (a%32) (32-a%32)
  if n%32=1 then (if t=7 ∨ t=9 then 2 else 3)
  else if n%32=9 then (if t=5 ∨ t=11 then 2 else if t=1 ∨ t=3 ∨ t=9 then 4 else 3)
  else if n%32=17 then (if t=7 then 1 else if t=9 then 2 else if t=1 ∨ t=15 then 3 else 5)
  else if t=3 ∨ t=5 ∨ t=11 ∨ t=13 then 2 else 3

private abbrev agreement {h : ℕ} (r a b : U h) (k : ℕ) :=
  ∀ i : Fin k, prefixBit r (i.val+1) a=prefixBit r (i.val+1) b

/-- Certification uses the observed bits through k and public product.
Every compatible ordered unit pair must yield the same signed byte. -/
def Certifies {h : ℕ} (r a : U h) (k : ℕ) : Prop :=
  ∀ b : U h, agreement r a b k → output r a=output r b

private theorem restrict {h : ℕ} {r a b : U h} {k l : ℕ} (le : k≤l)
    (same : agreement r a b l) : agreement r a b k :=
  fun i=>same ⟨i.val,i.isLt.trans_le le⟩

private theorem base : ∀ r a : U 5,r.val.val%8=1 →
    let k:=cutoff r.val.val a.val.val
    (∀ b : U 5,agreement r a b k → code r a=code r b) ∧
    ∃ b : U 5,agreement r a b (k-1) ∧ code r a≠code r b := by decide +kernel

private theorem bit_project {h : ℕ} (d : 5≤h) (r a : U h) (j : ℕ) :
    prefixBit r j a=prefixBit (PrimeFactors.AdaptiveByteFrequency.project d r) j
      (PrimeFactors.AdaptiveByteFrequency.project d a) := by
  have term:=DyadicParityLaneCollapse.reduce_factors (by decide : 0<32) (by decide)
    (PrimeFactors.AdaptiveByteFrequency.odd d a) (PrimeFactors.AdaptiveByteFrequency.odd d (a⁻¹*r)) j
  unfold prefixBit
  rw [←map_inv,←map_mul,PrimeFactors.AdaptiveByteFrequency.projected,PrimeFactors.AdaptiveByteFrequency.projected]
  exact congrArg (fun u:ℕ=>decide (u=1)) term

private theorem code_eq {h : ℕ} (depth : 8≤h) (r a b : U h) (gate : r.val.val%8=1) :
    output r a=output r b ↔ code r a=code r b := by
  rw [decode_output depth r a gate,decode_output depth r b gate]
  have hi : Set.InjOn (value r.val.val) (range 4) :=
    card_image_iff.mp ((card_answers gate).trans (card_range 4).symm)
  exact ⟨hi (mem_range.mpr (PrimeFactors.AdaptiveByteFrequency.bounded r a))
    (mem_range.mpr (PrimeFactors.AdaptiveByteFrequency.bounded r b)),congrArg _⟩

/-- The criterion is necessary as well as sufficient. It holds conditionally on
every eligible fixed product residue modulo 2^h, for any h at least eight. -/
theorem certifies_iff {h : ℕ} (d : 8≤h) (r a : U h) (gate : r.val.val%8=1) (k : ℕ) :
    Certifies r a k ↔ cutoff r.val.val a.val.val ≤ k := by
  classical
  have h5 : 5≤h := by omega
  let f:=PrimeFactors.AdaptiveByteFrequency.project h5
  have low : (f r).val.val%8=1 := by
    rw [PrimeFactors.AdaptiveByteFrequency.projected,Nat.mod_mod_of_dvd _ (by decide : 8∣32),gate]
  have cut : cutoff (f r).val.val (f a).val.val=cutoff r.val.val a.val.val := by
    simp only [f,cutoff,PrimeFactors.AdaptiveByteFrequency.projected,Nat.mod_mod]
  have facts:=base (f r) (f a) low
  dsimp only at facts
  rw [cut] at facts
  have agrees (b : U h) (j : ℕ) : agreement r a b j ↔ agreement (f r) (f a) (f b) j := by
    unfold agreement
    simp only [f,bit_project h5]
  have codes (b : U h) : code r a=code r b ↔ code (f r) (f a)=code (f r) (f b) := by
    rw [PrimeFactors.AdaptiveByteFrequency.project_code h5 r a,
      PrimeFactors.AdaptiveByteFrequency.project_code h5 r b]
  constructor
  · intro ready
    by_cases solved : cutoff r.val.val a.val.val ≤ k
    · exact solved
    exfalso
    obtain ⟨c,same,diff⟩:=facts.2
    obtain ⟨b,hb⟩:=ZMod.unitsMap_surjective (pow_dvd_pow 2 h5) c
    change f b=c at hb
    subst c
    have observed:=(agrees b k).mpr (restrict (by omega) same)
    exact diff ((codes b).mp ((code_eq d r a b gate).mp (ready b observed)))
  · intro after b same
    exact (code_eq d r a b gate).mpr ((codes b).mpr (facts.1 (f b) (restrict after ((agrees b k).mp same))))

/-- Exact first-certification counts within each of the four product classes
modulo 32. The coordinate indexing runs through the sixteen odd residues. -/
noncomputable def count (n k : ℕ) := ((range 16).filter (fun i=>cutoff n (2*i+1)=k)).card

theorem histogram : ∀ i : Fin 4,
    (List.range 5).map (fun j=>count (8*i.val+1) (j+1)) =
      (![([0,4,12,0,0] : List ℕ),[0,4,6,6,0],[2,2,4,0,8],[0,8,8,0,0]] : Fin 4 → List ℕ) i := by
  decide +kernel

/-- Pooled over the four equally weighted eligible product classes, the mean
last numerator is three and exactly eight of the 64 rows reach position five. -/
theorem pooled :
    let stops:=(List.range 4).flatMap fun i=>(List.range 16).map (fun a=>cutoff (8*i+1) (2*a+1))
    stops.length=64 ∧ stops.sum=3*stops.length ∧
      (List.range 6).map (fun k=>(stops.filter (fun t=>decide (k<t))).length)=[64,62,44,14,8,0] := by
  decide +kernel

/-- Each row at modulus 32 has exactly 2^(h−5) lifts at fixed product. -/
theorem multiplicity {h : ℕ} (d : 5≤h) (r : U h) (gate : r.val.val%8=1) (k : Fin 6) :
    (univ.filter (fun a : U h => cutoff r.val.val a.val.val=k.val)).card =
      count r.val.val k.val * 2^(h-5) := by
  let f:=PrimeFactors.AdaptiveByteFrequency.project d
  let S:=univ.filter (fun a : U 5=>cutoff (f r).val.val a.val.val=k.val)
  have reduce (u : U h) : cutoff r.val.val u.val.val=cutoff (f r).val.val (f u).val.val := by
    simp only [cutoff,f,PrimeFactors.AdaptiveByteFrequency.projected,Nat.mod_mod]
  have eq : univ.filter (fun a : U h=>cutoff r.val.val a.val.val=k.val)=
      univ.filter (fun a=>f a∈S) := by
    ext a; simp [S,reduce]
  have low : (f r).val.val%8=1 := by
    rw [PrimeFactors.AdaptiveByteFrequency.projected,Nat.mod_mod_of_dvd _ (by decide : 8∣32),gate]
  have tab : ∀ v : U 5,v.val.val%8=1 → ∀ i : Fin 6,
      (univ.filter (fun a : U 5=>cutoff v.val.val a.val.val=i.val)).card=count v.val.val i.val := by decide +kernel
  have size : S.card=count r.val.val k.val := by
    rw [show S.card=count (f r).val.val k.val from tab _ low k]
    simp only [count,cutoff,f,PrimeFactors.AdaptiveByteFrequency.projected,Nat.mod_mod]
  rw [eq,←sum_card_fiberwise_eq_card_filter]
  simp only [f,PrimeFactors.AdaptiveByteFrequency.project,
    PrimeFactors.PrimePowerSumCollisions.card_lift (by decide : 0<5) d,sum_const,nsmul_eq_mul,Nat.cast_id,size]

/-- At fixed public byte 17 these two distinct prime products have matching
factor residues modulo 16 and different first-certification indices. -/
theorem sixteen_insufficient :
    Nat.Prime 7 ∧ Nat.Prime 1063 ∧ Nat.Prime 23 ∧ Nat.Prime 1303 ∧
    (7*1063)%256=17 ∧ (23*1303)%256=17 ∧ 7%16=23%16 ∧ 1063%16=1303%16 ∧
    cutoff (7*1063) 7=1 ∧ cutoff (23*1303) 23=2 := by decide +kernel

open private PrimeFactors.AdaptiveByteFrequency.same_product from PrimeFactors.AdaptiveByteFrequency
open private PrimeFactors.AdaptiveByteReadings.value_congr PrimeFactors.AdaptiveByteReadings.transcript_congr
  from PrimeFactors.AdaptiveByteReadings

/-- Each modular row has actual distinct-prime realizations above every lower
bound, with the indicated public product, every proper prefix and the target
byte. There is no common upper bound on the sizes of these representatives. -/
theorem realizations {h : ℕ} (depth : 8≤h) (r a : U h) (gate : r.val.val%8=1) (B : ℕ) :
    ∃ p q : ℕ, B<p ∧ p<q ∧ p.Prime ∧ q.Prime ∧ p*q≡r.val.val [MOD 2^h] ∧
      TripledDyadicPrefix.oriented (p+q)=output r a ∧
      ∀ j<32, prefixBit r j a=decide (reading (p*q) j=1) := by
  obtain ⟨p,big,pp,pc⟩:=Nat.forall_exists_prime_gt_and_eq_mod a.isUnit B
  obtain ⟨q,lt,qp,qc⟩:=Nat.forall_exists_prime_gt_and_eq_mod (a⁻¹*r).isUnit p
  have pm : p≡a.val.val [MOD 2^h] :=
    (ZMod.natCast_eq_natCast_iff ..).mp (pc.trans (ZMod.natCast_zmod_val _).symm)
  have qm : q≡(a⁻¹*r).val.val [MOD 2^h] :=
    (ZMod.natCast_eq_natCast_iff ..).mp (qc.trans (ZMod.natCast_zmod_val _).symm)
  have prod := (pm.mul qm).trans (PrimeFactors.AdaptiveByteFrequency.same_product r a)
  have word := PrimeFactors.AdaptiveByteReadings.transcript_congr
    (pm.of_dvd (show 64∣2^h from pow_dvd_pow 2 (by omega : 6≤h)))
    (qm.of_dvd (show 64∣2^h from pow_dvd_pow 2 (by omega : 6≤h)))
  have ok : (p*q)%8=1 := Eq.trans (prod.of_dvd (show 8∣2^h from pow_dvd_pow 2 (by omega : 3≤h))) gate
  refine ⟨p,q,big,lt,pp,qp,prod,?_,fun j proper=>OneBitBytePrediction.prefix_measured depth r a pp qp lt.ne proper pm qm⟩
  rw [decode ok,decode_output depth r a gate,word]
  exact PrimeFactors.AdaptiveByteReadings.value_congr (prod.of_dvd (show 256∣2^h from pow_dvd_pow 2 depth)) _

open JointDyadicPrimeFrequency LastGridPrimeFrequency
open private PrimeFactors.NinthStoppingPrimeFrequency.endings from PrimeFactors.NinthStoppingPrimeFrequency
open private PrimeFactors.LastGridPrimeFrequency.center_pos from PrimeFactors.LastGridPrimeFrequency

attribute [local irreducible] rectangle population band

set_option maxRecDepth 4096
set_option exponentiation.threshold 4096

private theorem centered {j u v n z : ℝ} (zp : 0<z) (base : 1024*(0.99808*z)≤n)
    (eq : j+v=3*n+u)
    (plus : 352*(0.99808*z)≤u ∧ u≤352*(1.001921*z))
    (minus : 352*(0.99808*z)≤v ∧ v≤352*(1.001921*z)) :
    0<n ∧ |j/n-3|<0.001323 := by
  have pos : 0<n:=lt_of_lt_of_le (by positivity) base
  refine ⟨pos,abs_lt.mpr ⟨?_,?_⟩⟩
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ pos]
    linarith only [base,plus.1,minus.2,eq,zp]
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ pos]
    linarith only [base,plus.2,minus.1,eq,zp]

private noncomputable def cellCut (c : Cell) := cutoff (residue c.1*residue c.2) (residue c.1)

private noncomputable def pairCut (z : ℕ×ℕ) := cutoff (z.1*z.2) z.1

private theorem cell_sum : (∑ c∈eligible,(cellCut c-3))=352 ∧
    (∑ c∈eligible,(3-cellCut c))=352 := by decide +kernel

private theorem local_cut {c : Cell} {z : ℕ×ℕ} (h : z∈rectangle c) : pairCut z=cellCut c := by
  have ends:=PrimeFactors.NinthStoppingPrimeFrequency.endings (c:=c) (z:=z) h
  have low (x y : ℕ) (eq : x%128=y) : x≡y [MOD 32] :=
    (show x≡y [MOD 128] from eq ▸ (Nat.mod_modEq x 128).symm).of_dvd (by decide)
  have p:=low _ _ ends.1
  have q:=low _ _ ends.2
  simp only [pairCut,cellCut,cutoff,show (z.1*z.2)%32=(residue c.1*residue c.2)%32 from p.mul q,
    show z.1%32=residue c.1%32 from p]

private theorem weighted {l r : ℝ} (left : Endpoints false l) (right : Endpoints true r)
    (f : ℕ→ℕ) (points : (∑ c∈eligible,f (cellCut c))=352) :
    let Z:=center false*center true
    let V:=∑ z∈population eligible, f (pairCut z)
    352*(0.99808*Z)≤(V:ℝ) ∧ (V:ℝ)≤352*(1.001921*Z) := by
  have bounds:=NinthStoppingPrimeFrequency.weighted_transfer left right eligible (fun c=>f (cellCut c))
    (fun z=>f (pairCut z)) (fun _ _ _ h=>congrArg f (local_cut h))
  rw [points] at bounds
  exact bounds

private theorem center_sum (S : Finset (ℕ×ℕ)) :
    ((∑ z∈S,pairCut z:ℕ):ℝ)+(∑ z∈S,(3-pairCut z):ℕ)=
      3*(S.card:ℝ)+(∑ z∈S,(pairCut z-3):ℕ) := by
  have eq:=sum_congr (s₁:=S) rfl (fun z _=>show pairCut z+(3-pairCut z)=3+(pairCut z-3) by omega)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm S.card] at eq
  exact_mod_cast eq

private theorem eligible_count : eligible.card=1024 := by decide +kernel

/-- Mean stopping numerator among actual full-size prime products from the two
separated bands. The only analytic hypotheses are the modulus-128 endpoints.
Centering at three uses the equal total upward and downward deviations. -/
theorem prime_mean {l r : ℝ} (left : Endpoints false l) (right : Endpoints true r) :
    let S:=population eligible
    let J:=∑ z∈S,cutoff (z.1*z.2) z.1
    0<S.card ∧ |(J:ℝ)/S.card-3|<0.001323 := by
  have lower:=(transfer left right eligible).1
  rw [eligible_count] at lower
  have z:=mul_pos (PrimeFactors.LastGridPrimeFrequency.center_pos false)
    (PrimeFactors.LastGridPrimeFrequency.center_pos true)
  have ans:=centered z lower (center_sum (population eligible))
    (weighted left right (·-3) cell_sum.1) (weighted left right (3-·) cell_sum.2)
  exact ⟨Nat.cast_pos.mp ans.1,ans.2⟩

end PrimeFactors.IncreasingByteCertification
