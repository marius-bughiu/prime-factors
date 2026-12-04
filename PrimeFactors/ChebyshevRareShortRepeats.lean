import PrimeFactors.ChebyshevTailBound

/-! Seed counts for short repeats of `x ↦ x²-2` at a fixed prime. -/
namespace PrimeFactors.ChebyshevRareShortRepeats

open scoped Classical
open Finset Function Polynomial ChebyshevOrbitShapeRealization TraceFoldedRight
open private PrimeFactors.ChebyshevTailBound.commutes from PrimeFactors.ChebyshevTailBound

/-- A known odd prime factor of a torus order, with no signed power of two
returning before the given budget expires. -/
structure Obstruction (n r T : ℕ) : Prop where
  prime : r.Prime
  odd : Odd r
  divides : r ∣ n
  avoids : ∀ k, 0 < k → k ≤ T → ¬ Signed r k

/-- Any two equal samples at times `0 ≤ i < j ≤ T`. -/
def RepeatsBy {R : Type*} [Ring R] (T : ℕ) (x : R) : Prop :=
  ∃ i j : ℕ, i < j ∧ j ≤ T ∧ step^[i] x = step^[j] x

noncomputable def shortSeeds (p T : ℕ) [Fact p.Prime] : Finset (ZMod p) := by
  classical
  exact univ.filter (RepeatsBy T)

/-- A short return excludes the obstructing prime from the order of its
trace lift, so the lift belongs to the subgroup of index `r`. -/
theorem reduced_order {F : Type*} [Field F] {z : Fˣ} {n r T : ℕ}
    (obs : Obstruction n r T) (pos : 0 < n) (div : orderOf z ∣ n)
    (repeatHit : RepeatsBy T (trace 1 z)) : orderOf z ∣ n/r := by
  have nz : orderOf z ≠ 0 := by
    intro h
    rw [h,zero_dvd_iff] at div
    omega
  obtain ⟨μ,d,od,order⟩ := Nat.exists_eq_two_pow_mul_odd nz
  obtain ⟨i,j,ij,jt,eq⟩ := repeatHit
  have kp : 0 < j-i := by omega
  have eq' : step^[i] (trace 1 z) = step^[i+(j-i)] (trace 1 z) := by simpa [Nat.add_sub_of_le ij.le] using eq
  have ret := ((signed_collision z order od kp).mp eq').2
  have cop : r.Coprime (orderOf z) := obs.prime.coprime_iff_not_dvd.mpr (by
    intro dz
    rw [order] at dz
    have rd := (obs.odd.coprime_two_right.pow_right μ).dvd_of_dvd_mul_left dz
    exact obs.avoids (j-i) kp (by omega) (ret.imp (rd.trans ·) (rd.trans ·)))
  exact (Nat.dvd_div_iff_mul_dvd obs.divides).mpr (cop.mul_dvd_of_dvd_of_dvd obs.divides div)

private abbrev Ext (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

private noncomputable def pool (p e f : ℕ) [Fact p.Prime] : Finset (Ext p) := by
  classical
  exact nthRootsFinset e 1 ∪ nthRootsFinset f 1

/-- The same finite set of trace seeds can be used as an upper cover for
any collision rule that forces the lift's order to divide `e` or `f`. -/
noncomputable def envelope (p e f : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  univ.filter (fun x => ∃ z : (AlgebraicClosure (ZMod p))ˣ,
    algebraMap (ZMod p) _ x = trace 1 z ∧ (orderOf z ∣ e ∨ orderOf z ∣ f))

theorem mem_envelope {p e f : ℕ} [Fact p.Prime] {x : ZMod p} :
    x ∈ envelope p e f ↔ ∃ z : (AlgebraicClosure (ZMod p))ˣ,
      algebraMap (ZMod p) _ x = trace 1 z ∧ (orderOf z ∣ e ∨ orderOf z ∣ f) := by
  simp [envelope]

private theorem trace_cover {p e f : ℕ} [Fact p.Prime] (ep : 0<e) (fp : 0<f) :
    (envelope p e f).image (algebraMap (ZMod p) (Ext p)) ⊆
      (pool p e f).image (fun z => z+z⁻¹) := by
  classical
  intro u hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨z,tr,ord⟩ := mem_envelope.mp hx
  have root {n : ℕ} (pos : 0<n) (dv : orderOf z ∣ n) :
      (z : Ext p) ∈ nthRootsFinset n 1 :=
    (mem_nthRootsFinset pos _).mpr (congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp dv))
  refine mem_image.mpr ⟨z,mem_union.mpr (ord.imp (root ep) (root fp)),?_⟩
  simpa only [trace,Units.val_one,one_mul,Units.val_inv_eq_inv_val] using tr.symm

theorem short_subset {p T a b : ℕ} [Fact p.Prime]
    (minus : Obstruction (p-1) a T) (plus : Obstruction (p+1) b T) :
    shortSeeds p T ⊆ envelope p ((p-1)/a) ((p+1)/b) := by
  classical
  intro x hx
  obtain ⟨z,tr,ord⟩ := ChebyshevTailBound.lift_order x
  obtain ⟨i,j,ij,jt,eq⟩ := (mem_filter.mp hx).2
  have rep : RepeatsBy T (trace 1 z) := ⟨i,j,ij,jt,by
    rw [← tr, ← PrimeFactors.ChebyshevTailBound.commutes, ← PrimeFactors.ChebyshevTailBound.commutes,eq]⟩
  have pp := (Fact.out : p.Prime).one_lt
  exact mem_envelope.mpr ⟨z,tr,ord.imp (fun d => reduced_order minus (by omega) d rep)
    (fun d => reduced_order plus (by omega) d rep)⟩

/-- Among all `p` seeds, every repeat through time `T` is covered by the
two smaller root groups. This counts all candidate pairs at once. -/
theorem local_count {p T a b : ℕ} [Fact p.Prime]
    (minus : Obstruction (p-1) a T) (plus : Obstruction (p+1) b T) :
    (shortSeeds p T).card ≤ (p-1)/a+(p+1)/b := by
  classical
  have cap (e : ℕ) : (nthRootsFinset e (1 : Ext p)).card ≤ e :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots ..)
  have pp := (Fact.out : p.Prime).one_lt
  have bound := card_le_card (trace_cover (p:=p)
    (Nat.div_pos (Nat.le_of_dvd (by omega : 0<p-1) minus.divides) minus.prime.pos)
    (Nat.div_pos (Nat.le_of_dvd (by omega : 0<p+1) plus.divides) plus.prime.pos))
  rw [card_image_of_injective _ (algebraMap (ZMod p) (Ext p)).injective] at bound
  exact (card_le_card (short_subset minus plus)).trans ((bound.trans card_image_le).trans
    ((card_union_le ..).trans (Nat.add_le_add (cap _) (cap _))))

private theorem even_pool_bound {p e f : ℕ} [Fact p.Prime] (ep : 0<e) (fp : 0<f)
    (ee : Even e) (fe : Even f) :
    2*((pool p e f).image (fun z => z+z⁻¹)).card ≤ e+f := by
  classical
  letI : LinearOrder (Ext p) := linearOrderOfSTO WellOrderingRel
  letI : DecidableEq (Ext p) := Classical.decEq _
  let A := nthRootsFinset e (1 : Ext p)
  let B := nthRootsFinset f (1 : Ext p)
  let S := pool p e f
  have stableRoot (z : Ext p) {d : ℕ} (dp : 0<d) (h : z ∈ nthRootsFinset d 1) :
      z⁻¹ ∈ nthRootsFinset d 1 := by
    rw [mem_nthRootsFinset dp] at h ⊢
    rw [inv_pow,h,inv_one]
  have stable (z : Ext p) (h : z∈S) : z⁻¹ ∈ S :=
    mem_union.mpr ((mem_union.mp h).imp (stableRoot z ep) (stableRoot z fp))
  have into (z : Ext p) (hz : z∈S) (fixed : z=z⁻¹) : z∈A∩B := by
    have nz : z≠0 := by
      rintro rfl
      rcases mem_union.mp hz with h|h
      · simp [mem_nthRootsFinset ep,zero_pow ep.ne'] at h
      · simp [mem_nthRootsFinset fp,zero_pow fp.ne'] at h
    have sq : z^2=1 := by
      rw [pow_two]
      nth_rw 2 [fixed]
      exact mul_inv_cancel₀ nz
    have root {d : ℕ} (dp : 0<d) (ev : Even d) : z∈nthRootsFinset d 1 := by
      obtain ⟨k,hk⟩ := ev.two_dvd
      rw [mem_nthRootsFinset dp,hk,pow_mul,sq,one_pow]
    exact mem_inter.mpr ⟨root ep ee,root fp fe⟩
  have reps := orbit_count S (fun z => z⁻¹) stable (fun z _ => inv_inv z)
  have images := image_keys S (fun z => z⁻¹) (fun z => z+z⁻¹) stable (fun z _ => inv_inv z)
    (fun z _ => by change z⁻¹+z⁻¹⁻¹=z+z⁻¹; rw [inv_inv,add_comm])
  have size : (S.image (fun z => z+z⁻¹)).card ≤ (representatives S (fun z => z⁻¹)).card :=
    images ▸ card_image_le
  have union : S.card+(A∩B).card = A.card+B.card := card_union_add_card_inter A B
  have cap (d : ℕ) : (nthRootsFinset d (1:Ext p)).card ≤ d :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots ..)
  have ca : A.card ≤ e := cap e
  have cb : B.card ≤ f := cap f
  calc
    2*(S.image (fun z => z+z⁻¹)).card ≤ 2*(representatives S (fun z => z⁻¹)).card :=
      Nat.mul_le_mul_left 2 size
    _ = S.card+_ := reps
    _ ≤ S.card+(A∩B).card := by
      apply Nat.add_le_add_left
      apply card_le_card
      intro z hz
      have fixed := (@mem_filter _ (fun v : Ext p => v=v⁻¹)
        (fun v => LinearOrder.toDecidableEq v v⁻¹) S z).mp hz
      exact into z fixed.1 fixed.2
    _ = A.card+B.card := union
    _ ≤ e+f := Nat.add_le_add ca cb

/-- Inversion pairs the trace lifts. Any fixed point in either of the two
reduced root groups already lies in their intersection since both orders are even. -/
theorem envelope_twice {p a b : ℕ} [Fact p.Prime] (oddPrime : 2<p)
    (ao : Odd a) (bo : Odd b) (ad : a ∣ p-1) (bd : b ∣ p+1) :
    2*(envelope p ((p-1)/a) ((p+1)/b)).card ≤ (p-1)/a+(p+1)/b := by
  classical
  have reduce {n r : ℕ} (ro : Odd r) (rd : r∣n) (ep : Even n) : Even (n/r) := by
    have mul : Even (n/r*r) := by rwa [Nat.div_mul_cancel rd]
    exact (Nat.even_mul.mp mul).resolve_right (by
      have := Nat.odd_iff.mp ro
      intro h
      have := Nat.even_iff.mp h
      omega)
  have odd := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  have ep := Nat.div_pos (Nat.le_of_dvd (by omega : 0<p-1) ad) (by obtain ⟨k,h⟩ := ao; omega)
  have fp := Nat.div_pos (Nat.le_of_dvd (by omega : 0<p+1) bd) (by obtain ⟨k,h⟩ := bo; omega)
  have cap := even_pool_bound (p:=p) ep fp (reduce ao ad (Nat.even_iff.mpr (by omega)))
    (reduce bo bd (Nat.even_iff.mpr (by omega)))
  have bound := card_le_card (trace_cover (p:=p) ep fp)
  rw [card_image_of_injective _ (algebraMap (ZMod p) (Ext p)).injective] at bound
  exact (Nat.mul_le_mul_left 2 bound).trans cap

theorem local_twice {p T a b : ℕ} [Fact p.Prime] (oddPrime : 2<p)
    (minus : Obstruction (p-1) a T) (plus : Obstruction (p+1) b T) :
    2*(shortSeeds p T).card ≤ (p-1)/a+(p+1)/b :=
  (Nat.mul_le_mul_left 2 (card_le_card (short_subset minus plus))).trans
    (envelope_twice oddPrime minus.odd plus.odd minus.divides plus.divides)

/-- Lift either of two local seed sets through the Chinese remainder equivalence. -/
noncomputable def crtUnion {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q)
    (A : Finset (ZMod p)) (B : Finset (ZMod q)) : Finset (ZMod (p*q)) :=
  ((A ×ˢ univ) ∪ (univ ×ˢ B)).map (ZMod.chineseRemainder cop).symm.toEquiv.toEmbedding

theorem mem_crtUnion {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q)
    (A : Finset (ZMod p)) (B : Finset (ZMod q)) (x : ZMod (p*q)) :
    x ∈ crtUnion cop A B ↔ (ZMod.chineseRemainder cop x).1 ∈ A ∨ (ZMod.chineseRemainder cop x).2 ∈ B := by
  simp [crtUnion,mem_map_equiv]

theorem crtUnion_exact {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q)
    (A : Finset (ZMod p)) (B : Finset (ZMod q)) :
    (crtUnion cop A B).card + A.card*B.card = A.card*q+p*B.card := by
  classical
  rw [crtUnion,card_map]
  simpa only [product_inter_product,inter_univ,univ_inter,card_product,card_univ,ZMod.card] using
    card_union_add_card_inter (A ×ˢ (univ : Finset (ZMod q))) (univ ×ˢ B)

theorem crtUnion_twice {p q U V : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q)
    {A : Finset (ZMod p)} {B : Finset (ZMod q)} (left : 2*A.card ≤ U) (right : 2*B.card ≤ V) :
    2*(crtUnion cop A B).card ≤ U*q+p*V := by
  have union := Nat.le.intro (crtUnion_exact cop A B)
  calc
    2*(crtUnion cop A B).card ≤ 2*(A.card*q+p*B.card) := Nat.mul_le_mul_left 2 union
    _ = 2*A.card*q+p*(2*B.card) := by ring
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right q left) (Nat.mul_le_mul_left p right)

/-- Product-modulus seeds with a local repeat on at least one side. -/
noncomputable def crtSeeds {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q) (T : ℕ) :
    Finset (ZMod (p*q)) :=
  crtUnion cop (shortSeeds p T) (shortSeeds q T)

theorem mem_crtSeeds {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q) (T : ℕ)
    (x : ZMod (p*q)) : x ∈ crtSeeds cop T ↔
    RepeatsBy T ((ZMod.chineseRemainder cop x).1) ∨ RepeatsBy T ((ZMod.chineseRemainder cop x).2) := by
  simp [crtSeeds,mem_crtUnion,shortSeeds]

/-- The overlap counts the seeds repeating at both prime factors. The two
repeats can use different sample pairs. -/
theorem crt_exact {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q) (T : ℕ) :
    (crtSeeds cop T).card + (shortSeeds p T).card*(shortSeeds q T).card =
      (shortSeeds p T).card*q+p*(shortSeeds q T).card :=
  crtUnion_exact cop _ _

/-- Twice the count of product-modulus seeds with any local repeat is at
most the sum of the two reciprocal-trace bounds weighted by the other prime. -/
theorem crt_twice {p q T a b c d : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q)
    (pOdd : 2<p) (qOdd : 2<q) (pMinus : Obstruction (p-1) a T) (pPlus : Obstruction (p+1) b T)
    (qMinus : Obstruction (q-1) c T) (qPlus : Obstruction (q+1) d T) :
    2*(crtSeeds cop T).card ≤ ((p-1)/a+(p+1)/b)*q+p*((q-1)/c+(q+1)/d) :=
  crtUnion_twice cop (local_twice pOdd pMinus pPlus) (local_twice qOdd qMinus qPlus)

end PrimeFactors.ChebyshevRareShortRepeats
