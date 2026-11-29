import PrimeFactors.PlusGridAffineLifts
import PrimeFactors.PlusGridNewtonInversion

/-! Recover the complete positive-square parity word by endpoint readings
strictly below the first quarter of the denominator. -/
namespace PrimeFactors.QuarterEndpointRecovery

open Finset HalfIndicatorKernel PlusGridNewtonInversion PlusGridParityKernel
open DyadicParityLaneCollapse

/-- Distinct endpoint numerators at width L=8·2^d. The even positions are
the smaller problem on the half-width grid. -/
noncomputable def sites : ℕ → Finset ℕ
  | 0 => {1}
  | d+1 => sample d ∪ (sites d).image (2*·)

private theorem width (d : ℕ) : H (d+1)=8*2^d := by simp [H,pow_succ]; ring

private theorem step (d : ℕ) : H (d+2)=2*H (d+1) := by simp [H,pow_succ]; ring

private theorem site (d b : ℕ) : b∈sample d ↔ b<H (d+1)/2 ∧ (b%8=1 ∨ b%8=7) := by
  simp [sample]

/-- Exactly one endpoint per bit of the original full word. -/
theorem card_sites (d : ℕ) : (sites d).card=2^d := by
  induction d with
  | zero => simp [sites]
  | succ d ih =>
    have dis : Disjoint (sample d) ((sites d).image (2*·)) := by
      apply disjoint_left.mpr
      intro b hb he
      obtain ⟨j,_,rfl⟩ := mem_image.mp he
      have := ((site d _).mp hb).2
      omega
    rw [sites,card_union_of_disjoint dis,card_sample,card_image_of_injective,ih,pow_succ]
    · omega
    · intro i j eq
      change 2*i=2*j at eq
      omega

/-- Every access occurs at a positive position below L/4. -/
theorem site_bounds {d j : ℕ} (hit : j∈sites d) : 0<j ∧ j<2*2^d := by
  induction d generalizing j with
  | zero =>
    simp [sites] at hit
    subst j
    decide
  | succ d ih =>
    rw [sites,mem_union] at hit
    rw [pow_succ]
    rcases hit with lo|hi
    · obtain ⟨cap,lane⟩ := (site d j).mp lo
      rw [width] at cap
      omega
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      obtain ⟨pos,cap⟩ := ih ha
      omega

/-- At widths at least 32 the largest scheduled numerator equals L/4−1. -/
theorem endpoint (d : ℕ) : 2*2^(d+2)-1 ∈ sites (d+2) := by
  apply mem_union_left _
  apply (site (d+1) _).mpr
  rw [width]
  have j : 2*2^(d+2)=8*2^d := by rw [pow_add]; ring
  rw [j,pow_succ]
  have positive : 0<2^d := by positivity
  omega

/-- Recover one entry by following the mirrors. `read` supplies parities on
`sites d`; an individual lookup descends at most d times. -/
noncomputable def decode : ℕ → (ℕ → Bit) → ℕ → Bit
  | 0, read, b => read b
  | d+1, read, b =>
    let h := H (d+1)
    if b<h/2 then read b else read (h-b) + decode d (fun j => read (2*j)) (h-b)

private theorem lower_site {d b : ℕ} (hb : b∈sample (d+1)) :
    if b<H (d+1)/2 then b∈sample d else H (d+1)-b ∈ sample d := by
  obtain ⟨limit,lane⟩ := (site (d+1) b).mp hb
  rw [step] at limit
  have size := width d
  split_ifs with small
  · exact (site d b).mpr ⟨small,lane⟩
  · apply (site d _).mpr
    by_cases h : d=0
    · subst d
      norm_num [H] at *
      omega
    · obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      rw [pow_succ] at size
      omega

/-- The decoder depends only on the scheduled entries. -/
theorem decode_congr {d : ℕ} {v w : ℕ → Bit} (same : ∀ j ∈ sites d, v j=w j)
    {b : ℕ} (hb : b∈sample d) : decode d v b=decode d w b := by
  induction d generalizing b v w with
  | zero =>
    have row : b=1 := by have h:=(site 0 b).mp hb; norm_num [H] at h; omega
    subst b
    exact same 1 (by simp [sites])
  | succ d ih =>
    have lower := lower_site hb
    simp only [decode]
    split_ifs with low
    · exact same b (mem_union_left _ (by simpa [low] using lower))
    · have sub : H (d+1)-b∈sample d := by simpa [low] using lower
      rw [same _ (mem_union_left _ sub)]
      apply congrArg (_+·)
      exact ih (fun j hj => same _ (mem_union_right _ (mem_image_of_mem _ hj))) sub

private theorem even_sample (h p q j : ℕ) : PlusGridAffineLifts.raw (2*h) p q (2*j) =
    PlusGridAffineLifts.raw h p q j := by
  have unit (a : ℕ) : (2*j)*a/(2*h)=j*a/h := by
    rw [Nat.mul_assoc,Nat.mul_div_mul_left _ _ (by decide : 0<2)]
  simp only [PlusGridAffineLifts.raw,threeFloors,unit]

/-- On a genuine floor-parity word the decoder returns every original
positive-square entry, including those at the far end of the lower half. -/
theorem decode_raw {p q : ℕ} (po : Odd p) (qo : Odd q) (d b : ℕ) (hb : b∈sample d) :
    decode d (PlusGridAffineLifts.raw (H (d+1)) p q) b = PlusGridAffineLifts.raw (H (d+1)) p q b := by
  induction d generalizing b with
  | zero => rfl
  | succ d ih =>
    rw [decode]
    split_ifs with low
    · rfl
    · let h := H (d+1)
      have sub : h-b ∈ sample d := by simpa only [if_neg low,h] using lower_site hb
      have hpos : 0<h := by dsimp [h,H]; positivity
      have eight : 8 ∣ h := ⟨_,width d⟩
      have odd : Odd (h-b) := Nat.odd_iff.mpr (by have := ((site d _).mp sub).2; omega)
      have limit := ((site (d+1) _).mp hb).1
      rw [step] at limit
      have back : h-(h-b)=b := by dsimp [h]; omega
      have eq := PlusGridAffineLifts.fold hpos ((by decide : 2 ∣ 8).trans eight) po qo odd
        (Nat.sub_le h b)
      rw [back] at eq
      rw [step]
      simp only [even_sample]
      rw [ih _ sub]
      change PlusGridAffineLifts.raw (2*h) p q (h-b) + PlusGridAffineLifts.raw h p q (h-b) = _
      rw [← eq, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- At every dyadic width, equality of the scheduled parity readings and
public product implies equality of the unordered, commonly oriented endings. -/
theorem classify {d p q c z : ℕ} (pl : p<H (d+1)) (ql : q<H (d+1))
    (cl : c<H (d+1)) (zl : z<H (d+1)) (one : (p*q)%8=1)
    (product : p*q ≡ c*z [MOD H (d+1)])
    (reads : ∀ b∈sites d, threeFloors (H (d+1)) p q b ≡ threeFloors (H (d+1)) c z b [MOD 2]) :
    let L := H (d+1)
    (orient L p=orient L c ∧ orient L q=orient L z) ∨
      (orient L p=orient L z ∧ orient L q=orient L c) := by
  have eight : 8 ∣ H (d+1) := ⟨_,width d⟩
  have other : (c*z)%8=1 := Eq.trans (product.of_dvd eight).symm one
  have odd {a t : ℕ} (mod : a*t%8=1) : Odd a ∧ Odd t := by
    have oddprod : Odd (a*t) := Nat.odd_iff.mpr (by omega)
    exact Nat.odd_mul.mp oddprod
  obtain ⟨po,qo⟩ := odd one
  obtain ⟨co,zo⟩ := odd other
  apply PlusGridParityKernel.raw pl ql cl zl one product
  intro b limit lane
  have hb := (site d _).mpr ⟨limit,lane⟩
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  exact ((decode_raw po qo d b hb).symm.trans (decode_congr
    (fun j hj => (ZMod.natCast_eq_natCast_iff ..).mpr (reads j hj)) hb)).trans (decode_raw co zo d b hb)

/-- The same schedule using the actual inclusive Jacobi prefix parities on two
products of distinct primes. Only the known product residues must match. -/
theorem actual {d p q c z : ℕ} (pp : p.Prime) (qp : q.Prime) (pq : p≠q)
    (cp : c.Prime) (zp : z.Prime) (cz : c≠z) (one : (p*q)%8=1)
    (product : p*q ≡ c*z [MOD H (d+1)])
    (reads : ∀ b∈sites d,
      (JacobiEighthParity.characterSum (p*q) (b*(p*q)/H (d+1)) : Bit) =
        (JacobiEighthParity.characterSum (c*z) (b*(c*z)/H (d+1)) : Bit)) :
    let L := H (d+1)
    (orient L (p%L)=orient L (c%L) ∧ orient L (q%L)=orient L (z%L)) ∨
      (orient L (p%L)=orient L (z%L) ∧ orient L (q%L)=orient L (c%L)) := by
  let L := H (d+1)
  have lp : 0<L := by dsimp [L,H]; positivity
  have eight : 8∣L := ⟨_,width d⟩
  have other : (c*z)%8=1 := Eq.trans (product.of_dvd eight).symm one
  have red := (Nat.mod_modEq p L).mul (Nat.mod_modEq q L)
  have red' := (Nat.mod_modEq c L).mul (Nat.mod_modEq z L)
  apply classify (Nat.mod_lt _ lp) (Nat.mod_lt _ lp) (Nat.mod_lt _ lp) (Nat.mod_lt _ lp)
    (Eq.trans (red.of_dvd eight) one) ((red.trans product).trans red'.symm)
  intro b hb
  have size := (site_bounds hb).2
  have small : b < L := by dsimp [L]; rw [width]; omega
  have bit {x y : ℕ} (xp : x.Prime) (yp : y.Prime) (xy : x≠y) (mod : x*y%8=1) :
      (JacobiEighthParity.characterSum (x*y) (b*(x*y)/L) : Bit) =
        PlusGridAffineLifts.raw L (x%L) (y%L) b := by
    have odd : Odd (x*y) := Nat.odd_iff.mpr (by omega)
    obtain ⟨xo,yo⟩ := Nat.odd_mul.mp odd
    rw [JacobiResidueLift.scaled_prefix xp yp xy xo yo small ((by decide : 2∣8).trans eight)]
    simp only [JacobiResidueLift.scaledScore,PlusGridAffineLifts.raw,threeFloors,Nat.cast_add,
      sub_eq_add_neg,CharTwo.neg_eq]
  exact (ZMod.natCast_eq_natCast_iff ..).mp
    (((bit pp qp pq one).symm.trans (reads b hb)).trans (bit cp zp cz other))

end PrimeFactors.QuarterEndpointRecovery
