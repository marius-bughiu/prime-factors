import PrimeFactors.ThetaResidues
import PrimeFactors.DyadicSumMenuBudget
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # A cyclic sum coding an unordered pair of odd residues modulo sixteen

The public product fixes the involution exchanging the two possible endpoints
of each pair. A fixed weight table works modulo thirteen. Weights chosen
from the public product need just four or seven cyclic states, optimally in
each product class. The measured quantity is an exact weighted count of
nontrivial divisors. Decoding costs at most six pair comparisons once the
count is supplied. For every higher dyadic depth the exact minimum number
of cyclic states equals the number of unordered pairs in the product class.
The general proof characterizes which finite additive alphabets can label
the orbits of an arbitrary involution.
-/

namespace PrimeFactors.SixteenResiduePairSignature

open Finset
open private PrimeFactors.mem_semiprime_divisors from PrimeFactors.ThetaResidues

/-- For any involution, an orbit label can be written as a sum of vertex
weights precisely when each fixed-point label is a double. For a finite
abelian group and fixed product r, the involution is x ↦ r/x. -/
theorem orbit_label_iff {G A : Type*} [LinearOrder G] [AddCommMonoid A]
    (partner : G → G) (inv : Function.Involutive partner)
    (label : G → A) (invariant : ∀ x, label (partner x) = label x) :
    (∃ w : G → A, ∀ x, w x + w (partner x) = label x) ↔
      ∀ x, partner x = x → ∃ h : A, h+h = label x := by
  classical
  constructor
  · rintro ⟨w, hw⟩ x hx
    exact ⟨w x, by simpa [hx] using hw x⟩
  · intro halves
    let w (x : G) := if h : partner x = x then (halves x h).choose
      else if x < partner x then 0 else label x
    refine ⟨w, fun x => ?_⟩
    rcases lt_trichotomy x (partner x) with h | h | h
    · simp [w, h, h.ne', h.ne, inv x, not_lt_of_gt h, invariant x]
    · simpa [w, h.symm] using (halves x h.symm).choose_spec
    · simp [w, h, h.ne', h.ne, inv x, not_lt_of_gt h]

/-- Index 0 through 7 stands for the odd residue 1 through 15. -/
def residue (a : Fin 8) : ℕ := 2*a.val+1

noncomputable def index (n : ℕ) : Fin 8 := ⟨n%16/2, by omega⟩

theorem residue_index {n : ℕ} (odd : Odd n) : residue (index n) = n%16 := by
  have := Nat.odd_iff.mp odd
  dsimp [residue, index]
  omega

def product (v : Fin 8 × Fin 8) : ℕ := residue v.1 * residue v.2 % 16

/-- All unordered pairs of residue indices giving a prescribed product. -/
noncomputable def pairs (r : ℕ) : Finset (Fin 8 × Fin 8) :=
  univ.filter fun v => v.1 ≤ v.2 ∧ product v = r

def tag (w : Fin 8 → ℕ) (k : ℕ) (v : Fin 8 × Fin 8) : ℕ := (w v.1 + w v.2)%k

/-- Requires the given cyclic sum to separate every pair with this product. -/
def Separates (w : Fin 8 → ℕ) (k r : ℕ) : Prop :=
  Set.InjOn (tag w k) (pairs r : Set (Fin 8 × Fin 8))

/-- A single fixed table, independent of the public product. -/
noncomputable def fixedWeight : Fin 8 → ℕ := ![0,0,1,2,1,3,8,10]

/-- Four orbits for nonsquares, six with four fixed points for squares. -/
def squareClass (r : ℕ) : Bool := r == 1 || r == 9

def states (r : ℕ) : ℕ := if squareClass r then 7 else 4

/-- On a two-element orbit the smaller endpoint gets zero. Diagonal
labels in the square branches are 0,2,4,6 and the remaining labels are 1,3. -/
noncomputable def adaptiveWeight (r : ℕ) : Fin 8 → ℕ :=
  (![![0,0,0,1,2,1,3,3], ![0,0,0,1,0,2,0,3],
     ![0,0,0,1,0,0,2,3], ![0,0,0,0,0,2,1,3],
     ![0,0,1,0,1,2,3,3], ![0,0,0,0,1,0,3,2],
     ![0,0,0,0,2,3,0,1], ![0,0,1,0,2,0,3,0]] : Fin 8 → Fin 8 → ℕ) (index r)

theorem pair_counts (i : Fin 8) :
    (pairs (residue i)).card = (if squareClass (residue i) then 6 else 4) ∧
    ((pairs (residue i)).filter (fun v => v.1=v.2)).card =
      (if squareClass (residue i) then 4 else 0) := by
  revert i
  decide +kernel

private theorem tag_injective (w : Fin 8 → ℕ) (k r : ℕ)
    (h : ((pairs r).image (tag w k)).card = (pairs r).card) : Separates w k r :=
  Finset.card_image_iff.mp h

theorem fixed_separates (i : Fin 8) : Separates fixedWeight 13 (residue i) := by
  apply tag_injective
  revert i
  decide +kernel

theorem adaptive_separates (i : Fin 8) :
    Separates (adaptiveWeight (residue i)) (states (residue i)) (residue i) := by
  apply tag_injective
  revert i
  decide +kernel

/-- Each product class requires one tag per pair. At a square product
four diagonal pairs require four distinct doubles, ruling out six states. -/
theorem adaptive_optimal (i : Fin 8) (w : Fin 8 → ℕ) {k : ℕ}
    (pos : 0 < k) (sep : Separates w k (residue i)) : states (residue i) ≤ k := by
  let r := residue i
  have counts := pair_counts i
  have sub : (pairs r).image (tag w k) ⊆ range k := by
    intro a ha
    obtain ⟨v,_,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (Nat.mod_lt _ pos)
  have enough := card_le_card sub
  rw [card_image_of_injOn sep, card_range] at enough
  by_cases sq : squareClass r = true
  · have six : (pairs r).card = 6 := by simpa [r, sq] using counts.1
    have four : ((pairs r).filter (fun v => v.1=v.2)).card = 4 := by
      simpa [r, sq] using counts.2
    change (if squareClass r then 7 else 4) ≤ k
    rw [if_pos sq]
    by_contra least
    rw [six] at enough
    have hk : k = 6 := by omega
    subst k
    let diagonal := (pairs r).filter (fun v => v.1=v.2)
    have twice : diagonal.image (tag w 6) ⊆ {0,2,4} := by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      have same := (mem_filter.mp hv).2
      simp only [tag, same, mem_insert, mem_singleton]
      omega
    have cap := card_le_card twice
    rw [card_image_of_injOn (sep.mono (filter_subset ..))] at cap
    have three : ({0,2,4} : Finset ℕ).card = 3 := by decide
    change ((pairs r).filter (fun v => v.1=v.2)).card ≤ ({0,2,4} : Finset ℕ).card at cap
    rw [four, three] at cap
    omega
  · change (if squareClass r then 7 else 4) ≤ k
    rw [if_neg sq]
    simpa [r, sq] using counts.1.ge.trans enough

/-- All direct residue lanes and any weighted combination can be evaluated
on the same divisor set. Only the weights and accumulator differ. -/
noncomputable def reading (w : Fin 8 → ℕ) (k N : ℕ) : ℕ :=
  (∑ d ∈ ((N.divisors.erase 1).erase N).filter Odd, w (index d))%k

/-- Exact count in one odd residue lane, with the two trivial divisors removed. -/
noncomputable def lane (N : ℕ) (a : Fin 8) : ℕ :=
  ((((N.divisors.erase 1).erase N).filter Odd).filter (fun d => index d = a)).card

theorem reading_from_lanes (w : Fin 8 → ℕ) (k N : ℕ) :
    reading w k N = (∑ a : Fin 8, lane N a * w a)%k := by
  have regroup := sum_fiberwise_of_maps_to' (s:=((N.divisors.erase 1).erase N).filter Odd)
    (t:=univ) (g:=index) (fun _ _ => mem_univ _) w
  simp only [sum_const, nsmul_eq_mul] at regroup
  exact congrArg (·%k) regroup.symm

/-- Both adjacent cutoffs must use the same weights, including when the
target product class was used to select those weights. -/
noncomputable def prefixValue (w : Fin 8 → ℕ) (k D : ℕ) : ZMod k :=
  ∑ n ∈ range (D+1), (reading w k n : ZMod k)

theorem prefix_difference (w : Fin 8 → ℕ) (k : ℕ) {N : ℕ} (pos : 0 < N) :
    prefixValue w k N - prefixValue w k (N-1) = (reading w k N : ZMod k) := by
  obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  simp [prefixValue, sum_range_succ]

theorem semiprime_reading (w : Fin 8 → ℕ) (k : ℕ) {p q : ℕ}
    (pp : p.Prime) (qp : q.Prime) (ne : p ≠ q) (po : Odd p) (qo : Odd q) :
    reading w k (p*q) = tag w k (index p,index q) := by
  have ptop : p < p*q := by simpa using Nat.mul_lt_mul_of_pos_left qp.one_lt pp.pos
  have qtop : q < p*q := by simpa using Nat.mul_lt_mul_of_pos_right pp.one_lt qp.pos
  have support : (((p*q).divisors.erase 1).erase (p*q)) = {p,q} := by
    ext d
    simp only [mem_erase, PrimeFactors.mem_semiprime_divisors pp qp, mem_insert, mem_singleton]
    have p1 := pp.ne_one
    have q1 := qp.ne_one
    have pn := ptop.ne
    have qn := qtop.ne
    omega
  simp [reading, support, ne, tag, filter_insert, filter_singleton, po, qo]

/-- At most six pairs in the product class need their tags compared. -/
noncomputable def decode (w : Fin 8 → ℕ) (k r z : ℕ) : Finset (Fin 8 × Fin 8) :=
  (pairs r).filter fun v => tag w k v = z

noncomputable def ordered (a b : Fin 8) : Fin 8 × Fin 8 := if a ≤ b then (a,b) else (b,a)

/-- All 36 unordered residue pairs, including diagonals, occur for two
distinct odd primes in these disjoint classroom ranges. -/
theorem prime_witnesses (a b : Fin 8) :
    ∃ p ∈ [3,5,7,11,13,17,31,41], ∃ q ∈ [53,59,61,67,71,73,79,97],
      Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ p%16 = residue a ∧ q%16 = residue b := by
  revert a b
  decide +kernel

/-- One cyclic reading recovers the unordered indices of the two actual
prime residues. This applies to either certified weight table. -/
theorem decode_semiprime (w : Fin 8 → ℕ) (k : ℕ) {p q : ℕ}
    (pp : p.Prime) (qp : q.Prime) (ne : p ≠ q) (po : Odd p) (qo : Odd q)
    (sep : Separates w k ((p*q)%16)) :
    decode w k ((p*q)%16) (reading w k (p*q)) = {ordered (index p) (index q)} := by
  let a := index p
  let b := index q
  have prod : product (a,b) = (p*q)%16 := by
    simp only [product, a, b, residue_index po, residue_index qo, Nat.mul_mod_mod, Nat.mod_mul_mod]
  have mem : ordered a b ∈ pairs ((p*q)%16) := by
    by_cases ab : a ≤ b
    · simpa [pairs, ordered, ab] using prod
    · have ba := le_of_not_ge ab
      simpa [pairs, ordered, ab, ba, product, mul_comm (residue b) (residue a)] using prod
  have code : tag w k (ordered a b) = reading w k (p*q) := by
    rw [semiprime_reading w k pp qp ne po qo]
    by_cases ab : a ≤ b
    · simp only [ordered, ab, if_true]; rfl
    · simp only [ordered, ab, if_false, tag, a, b, add_comm]
  ext v
  simp only [decode, mem_filter, mem_singleton]
  exact ⟨fun h => sep h.1 mem (h.2.trans code.symm), fun eq => eq ▸ ⟨mem, code⟩⟩

section OrbitCapacity

variable {G A : Type*} [Fintype G] [LinearOrder G] [AddCommMonoid A] [Fintype A]

private noncomputable def reps (t : G → G) : Finset G := univ.filter (fun x => x ≤ t x)
private noncomputable def fixed (t : G → G) : Finset G := univ.filter (fun x => t x = x)

private theorem fixed_sub (t : G → G) : fixed t ⊆ reps t := by
  intro x hx
  simp [reps, (mem_filter.mp hx).2]

private theorem rep_count (t : G → G) (inv : Function.Involutive t) :
    2*(reps t).card = Fintype.card G + (fixed t).card := by
  classical
  let L := univ.filter fun x => x < t x
  let U := univ.filter fun x => t x < x
  have lohi : L.card = U.card := by
    apply card_nbij' t t
    · intro x hx
      simpa [L,U,inv x] using (mem_filter.mp hx).2
    · intro x hx
      simpa [L,U,inv x] using (mem_filter.mp hx).2
    · exact fun x _ => inv x
    · exact fun x _ => inv x
  have part := (univ : Finset G).filter_card_add_filter_neg_card_eq_card (fun x => x≤t x)
  have whole : (reps t).card + U.card = Fintype.card G := by
    simpa [reps,U,not_le] using part
  have rest : reps t \ fixed t = L := by
    ext x
    simp only [reps, fixed, L, mem_sdiff, mem_filter, mem_univ, true_and]
    exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2), fun h => ⟨h.le,h.ne'⟩⟩
  have part2 := card_sdiff_add_card_eq_card (fixed_sub t)
  rw [rest] at part2
  omega

omit [AddCommMonoid A] in
/-- Relabel an embedding so that the marked subset goes into a
prescribed allowed subset, exactly under the two cardinal inequalities. -/
private theorem permitted_embedding {R : Type*} [Fintype R] (marks : Finset R)
    (allowed : Finset A) (allCap : Fintype.card R ≤ Fintype.card A)
    (markCap : marks.card ≤ allowed.card) :
    ∃ e : R ↪ A, ∀ x ∈ marks, e x ∈ allowed := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le allCap
  obtain ⟨g⟩ : Nonempty (marks ↪ allowed) :=
    Function.Embedding.nonempty_of_card_le (by simpa using markCap)
  let s : marks ↪ A := (Function.Embedding.subtype _).trans e
  let d : marks ↪ A := g.trans (Function.Embedding.subtype _)
  let equiv := s.toEquivRange.symm.trans d.toEquivRange
  refine ⟨e.trans equiv.extendSubtype.toEmbedding, ?_⟩
  intro x hx
  have eq : equiv.extendSubtype (s ⟨x,hx⟩) = d ⟨x,hx⟩ := by
    rw [Equiv.extendSubtype_apply_of_mem equiv _ (Set.mem_range_self _)]
    change (d.toEquivRange (s.toEquivRange.symm ⟨s ⟨x,hx⟩,_⟩)).val = _
    rw [Function.Embedding.toEquivRange_symm_apply_self]
    rfl
  change equiv.extendSubtype (s ⟨x,hx⟩) ∈ allowed
  rw [eq]
  exact (g ⟨x,hx⟩).property

private def separatesOrbits (t : G → G) (w : G → A) : Prop :=
  Set.InjOn (fun x => w x + w (t x)) (reps t)

private theorem orbit_capacity (t : G → G) (inv : Function.Involutive t) [DecidableEq A] :
    (∃ w : G → A, separatesOrbits t w) ↔
      (reps t).card ≤ Fintype.card A ∧ (fixed t).card ≤ (univ.image (fun a : A => a+a)).card := by
  classical
  let allowed := univ.image (fun a : A => a+a)
  constructor
  · rintro ⟨w,sep⟩
    let f (x : G) := w x + w (t x)
    have bounded : (fixed t).image f ⊆ allowed := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨w x,mem_univ _, by simp [f, (mem_filter.mp hx).2]⟩
    have bc := card_le_card bounded
    have ac := card_le_univ ((reps t).image f)
    rw [card_image_of_injOn sep] at ac
    rw [card_image_of_injOn (sep.mono (fixed_sub t))] at bc
    exact ⟨ac,bc⟩
  · rintro ⟨total,diag⟩
    let marks := (univ : Finset (reps t)).filter fun x => t x.val = x.val
    have marksCard : marks.card = (fixed t).card := by
      apply card_bij (fun x _ => x.val)
      · intro x hx
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
      · intro x _ y _ h
        exact Subtype.ext h
      · intro y hy
        exact ⟨⟨y,fixed_sub t hy⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩,rfl⟩
    obtain ⟨e,perm⟩ := permitted_embedding marks allowed (by simpa using total) (marksCard.trans_le diag)
    let repr (x : G) : reps t := ⟨min x (t x), by
      rw [reps,mem_filter]
      refine ⟨mem_univ _,?_⟩
      rcases le_total x (t x) with lo|lo
      · simpa [min_eq_left lo] using lo
      · simpa [min_eq_right lo,inv x] using lo⟩
    have invariant (x : G) : repr (t x) = repr x := by
      apply Subtype.ext
      exact (show min (t x) (t (t x)) = min x (t x) by rw [inv x,min_comm])
    have half (x : G) (hx : t x=x) : ∃ h, h+h = e (repr x) := by
      have mark : repr x ∈ marks := by simp [marks,repr,hx]
      obtain ⟨a,_,eq⟩ := mem_image.mp (perm _ mark)
      exact ⟨a,eq⟩
    obtain ⟨w,hw⟩ := (orbit_label_iff t inv (fun x => e (repr x))
      (fun x => congrArg e (invariant x))).mpr half
    refine ⟨w,?_⟩
    intro x hx y hy eq
    change w x + w (t x) = w y + w (t y) at eq
    rw [hw x, hw y] at eq
    have same := congrArg Subtype.val (e.injective eq)
    simpa [repr,min_eq_left (mem_filter.mp hx).2,min_eq_left (mem_filter.mp hy).2] using same


/-- The sum of the two endpoint weights distinguishes the unordered endpoints of the
involution, in their original group rather than a chosen ordering. -/
def Distinguishes {H B : Type*} [AddCommMonoid B] (t : H → H) (w : H → B) : Prop :=
  ∀ x y, w x + w (t x) = w y + w (t y) → x=y ∨ x=t y

omit [Fintype A] in
private theorem distinguishes_iff (t : G → G) (inv : Function.Involutive t) (w : G → A) :
    Distinguishes t w ↔ separatesOrbits t w := by
  constructor
  · intro dist x hx y hy h
    rcases dist x y h with eq|eq
    · exact eq
    · have xlo := (mem_filter.mp hx).2
      have ylo := (mem_filter.mp hy).2
      rw [eq,inv y] at xlo
      exact eq.trans (le_antisymm xlo ylo)
  · intro sep x y h
    have mem (z : G) (hz : z≤t z) : z∈reps t := mem_filter.mpr ⟨mem_univ _,hz⟩
    have flip (z : G) : w (t z) + w (t (t z)) = w z + w (t z) := by rw [inv z,add_comm]
    rcases le_total x (t x) with lx|hx <;> rcases le_total y (t y) with ly|hy
    · exact Or.inl (sep (mem x lx) (mem y ly) h)
    · exact Or.inr (sep (mem x lx) (mem (t y) (by simpa [inv y] using hy)) (h.trans (flip y).symm))
    · have same := sep (mem (t x) (by simpa [inv x] using hx)) (mem y ly) ((flip x).trans h)
      exact Or.inr ((inv x).symm.trans (congrArg t same))
    · exact Or.inl (inv.injective (sep (mem (t x) (by simpa [inv x] using hx))
        (mem (t y) (by simpa [inv y] using hy)) ((flip x).trans (h.trans (flip y).symm))))

end OrbitCapacity

/-- A finite additive alphabet works exactly when it has enough entries
for all unordered pairs and enough distinct doubles for the fixed points.
This statement uses the cardinality of the full set and of the fixed points,
so no ordering or chosen representatives enter the criterion. -/
theorem capacity {G A : Type*} [Fintype G] [Fintype A] [AddCommMonoid A]
    [DecidableEq G] [DecidableEq A] (t : G → G) (inv : Function.Involutive t) :
    (∃ w : G → A, Distinguishes t w) ↔
      Fintype.card G + (univ.filter (fun x => t x=x)).card ≤ 2*Fintype.card A ∧
      (univ.filter (fun x => t x=x)).card ≤ (univ.image (fun a : A => a+a)).card := by
  let points := (univ : Finset G).filter (fun x => t x=x)
  change _ ↔ Fintype.card G + points.card ≤ _ ∧ points.card ≤ _
  classical
  letI : LinearOrder G := LinearOrder.lift' (Fintype.equivFin G) (Fintype.equivFin G).injective
  have same : fixed t = points := by ext x; simp [fixed,points]
  simp_rw [distinguishes_iff t inv]
  rw [orbit_capacity t inv, same]
  have count := rep_count t inv
  rw [same] at count
  omega

private theorem four_doubles (k : ℕ) [NeZero k] (big : 7 ≤ k) :
    4 ≤ (univ.image (fun x : ZMod k => x+x)).card := by
  rw [←card_range 4]
  let f (i : ℕ) : ZMod k := (2*i:ℕ)
  apply card_le_card_of_injOn f
  · intro i _
    exact mem_image.mpr ⟨(i:ZMod k),mem_univ _, by simp [f,two_mul]⟩
  · intro i hi j hj eq
    have ri := mem_range.mp hi
    have rj := mem_range.mp hj
    have con := (ZMod.natCast_eq_natCast_iff (2*i) (2*j) k).mp eq
    have same := con.eq_of_lt_of_lt (by omega) (by omega)
    omega

/-- At any depth e≥5 the orbit-count lower bound is attained without
rounding the cyclic alphabet up. Square products require two more states.
Weights may depend on the public product class. -/
theorem dyadic_optimal {e k : ℕ} [NeZero k] (large : 5≤e) (r : DyadicSumMenuBudget.U e) :
    (∃ w : DyadicSumMenuBudget.U e → ZMod k, Distinguishes (fun x => r/x) w) ↔
      2^(e-2) + (if r.val.val%8=1 then 2 else 0) ≤ k := by
  classical
  let t (x : DyadicSumMenuBudget.U e) := r/x
  have inv : Function.Involutive t := fun x => div_div_cancel r x
  have fixedCard : (univ.filter (fun x => t x=x)).card = if r.val.val%8=1 then 4 else 0 := by
    let raw := univ.filter (fun x : DyadicSumMenuBudget.U e => x.val.val^2 ≡ r.val.val [MOD 2^e])
    have eq : univ.filter (fun x => t x=x) = raw := by
      ext x
      simp only [raw, mem_filter, mem_univ, true_and, t, div_eq_iff_eq_mul]
      have cv := ZMod.natCast_eq_natCast_iff (x.val.val^2) r.val.val (2^e)
      rw [Nat.cast_pow,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,pow_two] at cv
      exact ⟨fun equal => cv.mp (congrArg Units.val equal).symm,
        fun congr => Units.ext (cv.mpr congr).symm⟩
    rw [eq]
    simpa [raw] using DyadicSumMenuBudget.deep_count (T:=e) (by omega) le_rfl r
  have total : Fintype.card (DyadicSumMenuBudget.U e) = 2*2^(e-2) := by
    rw [ZMod.card_units_eq_totient, show e=(e-2)+1+1 by omega,
      Nat.totient_prime_pow_succ Nat.prime_two, pow_succ]
    simp
    omega
  change (∃ w : DyadicSumMenuBudget.U e → ZMod k, Distinguishes t w) ↔ _
  rw [capacity t inv, total, fixedCard, ZMod.card k]
  have slots : 2*2^(e-2) + (if r.val.val%8=1 then 4 else 0) ≤ 2*k ↔
      2^(e-2) + (if r.val.val%8=1 then 2 else 0) ≤ k := by
    split_ifs <;> omega
  rw [slots]
  refine ⟨And.left, fun enough => ⟨enough,?_⟩⟩
  split_ifs
  · apply four_doubles
    have base : (2:ℕ)^3 ≤ 2^(e-2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · exact zero_le _

end PrimeFactors.SixteenResiduePairSignature
