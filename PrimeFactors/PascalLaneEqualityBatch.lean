import PrimeFactors.PascalLaneParity
import PrimeFactors.FactorLaneAdvice

/-! Evaluate the equality test from two adjacent Pascal lanes by an ordinary
integer gcd over lifted square residues in the smaller-factor interval. -/
namespace PrimeFactors.PascalLaneEqualityBatch

open Finset PascalLaneParity

/-- Lift each surviving root to its two possible children and test just those.
The unique residue modulo one initializes the recursion. -/
noncomputable def roots (r : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | w+1 => ((roots r w).biUnion fun a => {a, a+2^w}).filter fun a => a^2 ≡ r [MOD 2^(w+1)]

theorem root_spec (r w a : ℕ) : a ∈ roots r w ↔ a < 2^w ∧ a^2 ≡ r [MOD 2^w] := by
  induction w generalizing a with
  | zero => simp [roots, Nat.ModEq]; omega
  | succ w ih =>
    rw [roots, mem_filter]
    constructor
    · rintro ⟨pick, hit⟩
      obtain ⟨u, hu, choice⟩ := mem_biUnion.mp pick
      have small := (ih u).mp hu
      simp only [mem_insert, mem_singleton] at choice
      exact ⟨by rw [pow_succ]; omega, hit⟩
    · rintro ⟨bound, hit⟩
      refine ⟨mem_biUnion.mpr ⟨a%(2^w), (ih _).mpr ⟨Nat.mod_lt _ (by positivity),
        ((Nat.mod_modEq a (2^w)).pow 2).trans (hit.of_dvd (pow_dvd_pow _ (Nat.le_succ w)))⟩, ?_⟩, hit⟩
      simp only [mem_insert, mem_singleton]
      by_cases small : a < 2^w
      · exact Or.inl (Nat.mod_eq_of_lt small).symm
      · right
        rw [pow_succ] at bound
        rw [Nat.mod_eq_sub_mod (by omega : 2^w ≤ a), Nat.mod_eq_of_lt (by omega)]
        omega

theorem root_cap {r : ℕ} (odd : Odd r) (w : ℕ) : (roots r w).card ≤ 4 := by
  classical
  by_cases zero : w=0
  · simp [zero, roots]
  let m := 2^w
  let target := ZMod.unitOfCoprime r (odd.coprime_two_right.pow_right w)
  let lift (a : ℕ) : (ZMod m)ˣ := if h : Odd a then
    ZMod.unitOfCoprime a (h.coprime_two_right.pow_right w) else 1
  have root_odd {a} (ha : a ∈ roots r w) : Odd a := by
    have red := ((root_spec ..).mp ha).2.of_dvd (dvd_pow_self 2 zero)
    have ro := Nat.odd_iff.mp odd
    change a^2%2 = r%2 at red
    rw [Nat.pow_mod] at red
    rcases Nat.mod_two_eq_zero_or_one a with h | h
    · simp [h, ro] at red
    · exact Nat.odd_iff.mpr h
  refine le_trans (?_ : _ ≤ strideUnitRoots target) (strideUnitRoots_two_pow_le_four w target)
  unfold strideUnitRoots
  apply card_le_card_of_injOn lift
  · intro a ha
    apply mem_filter.mpr
    refine ⟨mem_univ _, Units.ext ?_⟩
    simp only [lift, dif_pos (root_odd ha), target, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
    exact_mod_cast (ZMod.natCast_eq_natCast_iff ..).mpr ((root_spec ..).mp ha).2
  · intro a ha b hb eq
    have h := congrArg (fun x : (ZMod m)ˣ => (x:ZMod m)) eq
    simp only [lift, dif_pos (root_odd ha), dif_pos (root_odd hb), ZMod.coe_unitOfCoprime] at h
    obtain ⟨sa, _⟩ := (root_spec ..).mp ha
    obtain ⟨sb, _⟩ := (root_spec ..).mp hb
    simpa only [m, Nat.mod_eq_of_lt sa, Nat.mod_eq_of_lt sb] using (ZMod.natCast_eq_natCast_iff' ..).mp h

/-- Visit just one arithmetic progression by its quotient indices. -/
noncomputable def progression (L U m a : ℕ) : Finset ℕ :=
  ((Icc (L/m) (U/m)).image fun k => m*k+a).filter fun u => L ≤ u ∧ u ≤ U

private theorem progression_spec {L U m a u : ℕ} (small : a < m) :
    u ∈ progression L U m a ↔ u ∈ Icc L U ∧ u%m=a := by
  constructor
  · intro hu
    obtain ⟨im, bounds⟩ := mem_filter.mp hu
    obtain ⟨k, _, rfl⟩ := mem_image.mp im
    exact ⟨mem_Icc.mpr bounds, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt small]⟩
  · rintro ⟨bounds, rem⟩
    obtain ⟨lo, hi⟩ := mem_Icc.mp bounds
    refine mem_filter.mpr ⟨mem_image.mpr ⟨u/m, mem_Icc.mpr ⟨Nat.div_le_div_right lo,
      Nat.div_le_div_right hi⟩, ?_⟩, lo, hi⟩
    rw [← rem, Nat.add_comm, Nat.mod_add_div]

noncomputable def candidates (L U w r : ℕ) : Finset ℕ := (roots r w).biUnion (progression L U (2^w))

theorem candidate_spec (L U w r u : ℕ) :
    u ∈ candidates L U w r ↔ u ∈ Icc L U ∧ u^2 ≡ r [MOD 2^w] := by
  constructor
  · intro hu
    obtain ⟨a, ha, lane⟩ := mem_biUnion.mp hu
    obtain ⟨small, eq⟩ := (root_spec ..).mp ha
    obtain ⟨bounds, rem⟩ := (progression_spec small).mp lane
    exact ⟨bounds, ((Nat.mod_modEq u (2^w)).symm.pow 2).trans (rem ▸ eq)⟩
  · rintro ⟨bounds, eq⟩
    have small : u%(2^w) < 2^w := Nat.mod_lt _ (by positivity)
    exact mem_biUnion.mpr ⟨_, (root_spec ..).mpr ⟨small, ((Nat.mod_modEq u (2^w)).pow 2).trans eq⟩,
      (progression_spec small).mpr ⟨bounds, rfl⟩⟩

/-- Public gcd leaf count with U-L+1 positions and at most four progressions. -/
theorem candidate_cap {L U w r B : ℕ} (odd : Odd r) (width : U < L+B*(2^w)) :
    (candidates L U w r).card ≤ 4*B := by
  calc
    _ ≤ ∑ a ∈ roots r w, (progression L U (2^w) a).card := card_biUnion_le
    _ ≤ ∑ _ ∈ roots r w, B := by
      apply sum_le_sum
      intro a ha
      have small := ((root_spec ..).mp ha).1
      apply FactorLaneAdvice.interval_residue_card (start:=L) (a:=a) (by positivity : 0<2^w)
      intro u hu
      obtain ⟨bounds, rem⟩ := (progression_spec small).mp hu
      exact ⟨(mem_Icc.mp bounds).1, (mem_Icc.mp bounds).2.trans_lt width,
        by simpa only [Nat.ModEq, Nat.mod_eq_of_lt small] using rem⟩
    _ ≤ _ := by simpa only [sum_const, nsmul_eq_mul] using Nat.mul_le_mul_right B (root_cap odd w)

/-- On a nonempty interval, no more than four times its width divided by
the modulus and rounded up are multiplied. -/
theorem ceiling_cap {L U w r : ℕ} (odd : Odd r) (valid : L ≤ U) :
    (candidates L U w r).card ≤ 4*((U-L)/(2^w)+1) := by
  apply candidate_cap odd
  have hi := Nat.lt_mul_div_succ (U-L) (show 0<2^w by positivity)
  rw [Nat.mul_comm (2^w)] at hi
  omega

/-- The batch receives only the product, interval, dyadic width and proposed
square residue. -/
noncomputable def batch (n L U w r : ℕ) : ℕ :=
  (∏ u ∈ candidates L U w r, (u : ZMod n)).val.gcd n

private theorem product_gcd (n L U w r : ℕ) :
    batch n L U w r = (∏ u ∈ candidates L U w r, u).gcd n := by
  rw [batch, ← Nat.cast_prod, ZMod.val_natCast, ← Nat.gcd_rec, Nat.gcd_comm]

theorem exact {p q L U w r : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) (band : q<2*p)
    (pos : 0<L) (lo : L≤p) (hi : p≤U) (top : U≤(p*q).sqrt) :
    batch (p*q) L U w r = if p^2 ≡ r [MOD 2^w] then p else 1 := by
  let S := candidates L U w r
  have belowQ := Nat.sqrt_lt.mpr (Nat.mul_lt_mul_of_pos_right lt hq.pos)
  have range {u} (hu : u ∈ S) : 0<u ∧ u≤(p*q).sqrt := by
    obtain ⟨lower, upper⟩ := mem_Icc.mp ((candidate_spec ..).mp hu).1
    exact ⟨pos.trans_le lower, upper.trans top⟩
  rw [product_gcd]
  split_ifs with hit
  · apply NormBatchGCD.threshold_gcd S id hp hq lt (fun _ hu => range hu)
    exact ⟨p, (candidate_spec ..).mpr ⟨mem_Icc.mpr ⟨lo,hi⟩,hit⟩, dvd_rfl⟩
  · have missP : ¬p ∣ ∏ u ∈ S, u := by
      intro div
      obtain ⟨u, hu, hpu⟩ := (hp.prime.dvd_finset_prod_iff id).mp div
      obtain ⟨k, eq⟩ := hpu
      change u=p*k at eq
      have small : u < 2*p := (range hu).2.trans_lt (belowQ.trans band)
      have kp : 0<k := by by_contra! h; have := (range hu).1; simp [show k=0 by omega, eq] at this
      have ku : k < 2 := Nat.lt_of_mul_lt_mul_left (show p*k < p*2 by rw [←eq, Nat.mul_comm p 2]; exact small)
      have same : u = p := by simpa only [show k=1 by omega, Nat.mul_one] using eq
      exact hit (same ▸ ((candidate_spec ..).mp hu).2)
    have missQ : ¬q ∣ ∏ u ∈ S, u := by
      intro div
      obtain ⟨u, hu, hqu⟩ := (hq.prime.dvd_finset_prod_iff id).mp div
      exact Nat.not_dvd_of_pos_of_lt (range hu).1 ((range hu).2.trans_lt belowQ) hqu
    exact (Nat.coprime_mul_iff_right.mpr ⟨(hp.coprime_iff_not_dvd.mpr missP).symm,
      (hq.coprime_iff_not_dvd.mpr missQ).symm⟩).gcd_eq_one

/- The executable product uses first-order list traversal. This avoids
specialized Finset compiler helpers in Lean 4.19's declaration audit. -/
private def clip (L U : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if L ≤ x ∧ x ≤ U then x :: clip L U xs else clip L U xs

private theorem clip_filter (L U : ℕ) (xs : List ℕ) :
    clip L U xs = xs.filter (fun x => decide (L≤x ∧ x≤U)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : L≤x ∧ x≤U <;> simp [clip,h,ih]

private def laneList (L U m a : ℕ) :=
  clip L U (List.range' (m*(L/m)+a) (U/m+1-L/m) m)

private theorem laneList_mem {L U m a u : ℕ} (small : a<m) :
    u ∈ laneList L U m a ↔ u ∈ Icc L U ∧ u%m=a := by
  rw [laneList, clip_filter, List.mem_filter, List.mem_range']
  simp only [decide_eq_true_eq, mem_Icc]
  constructor
  · rintro ⟨⟨j,_,rfl⟩,bounds⟩
    refine ⟨bounds,?_⟩
    rw [show m*(L/m)+a+m*j=m*(L/m+j)+a by ring,Nat.mul_add_mod,Nat.mod_eq_of_lt small]
  · rintro ⟨⟨lo,hi⟩,rem⟩
    have left : L/m ≤ u/m := Nat.div_le_div_right lo
    have right : u/m ≤ U/m := Nat.div_le_div_right hi
    refine ⟨⟨u/m-L/m,by omega,?_⟩,lo,hi⟩
    have shifted : L/m+(u/m-L/m)=u/m := by omega
    calc u = m*(u/m)+a := by rw [←rem,Nat.add_comm,Nat.mod_add_div]
         _ = m*(L/m+(u/m-L/m))+a := by rw [shifted]
         _ = _ := by ring

/-- Descend only through compatible residue children. At a leaf generate
its progression between the endpoint quotient blocks. -/
private def leaves (L U r : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, m, a => if a^2%m=r%m then laneList L U m a else []
  | d+1, m, a => if a^2%m=r%m then
      leaves L U r d (m*2) a ++ leaves L U r d (m*2) (a+m) else []

private theorem child_residue {a m u : ℕ} (small : a<m) :
    (u%(m*2)=a ∨ u%(m*2)=a+m) ↔ u%m=a := by
  have reduce := Nat.mod_mod_of_dvd u (dvd_mul_right m 2)
  have size := Nat.mod_lt u (show 0<m*2 by omega)
  by_cases tiny : u%(m*2)<m
  · rw [Nat.mod_eq_of_lt tiny] at reduce
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : m≤u%(m*2)), Nat.mod_eq_of_lt (by omega)] at reduce
    omega

private theorem leaves_mem {L U r m a u : ℕ} (d : ℕ) (small : a<m) :
    u ∈ leaves L U r d m a ↔ u∈Icc L U ∧ u%m=a ∧ u^2 ≡ r [MOD m*2^d] := by
  have agree {m a : ℕ} (small : a<m) (rem : u%m=a) : u^2 ≡ a^2 [MOD m] :=
    (show u ≡ a [MOD m] by simpa [Nat.ModEq,Nat.mod_eq_of_lt small] using rem).pow 2
  have necessary {m a d : ℕ} (small : a<m) (rem : u%m=a) (hit : u^2 ≡ r [MOD m*2^d]) : a^2%m=r%m :=
    (agree small rem).symm.trans (hit.of_dvd (dvd_mul_right m (2^d)))
  induction d generalizing m a with
  | zero =>
    rw [leaves]
    by_cases h : a^2%m=r%m
    · simp only [h, if_true, laneList_mem small, pow_zero,mul_one]
      exact ⟨fun ⟨bounds,rem⟩ => ⟨bounds,rem,(agree small rem).trans h⟩,fun ⟨bounds,rem,_⟩ => ⟨bounds,rem⟩⟩
    · simp only [if_neg h,List.not_mem_nil,false_iff,not_and]
      exact fun _ rem hit => h (necessary small rem hit)
  | succ d ih =>
    rw [leaves]
    by_cases h : a^2%m=r%m
    · rw [if_pos h,List.mem_append,show m*2^(d+1)=m*2*2^d by rw [pow_succ];ring]
      have left := ih (m:=m*2) (a:=a) (by omega)
      have right := ih (m:=m*2) (a:=a+m) (by omega)
      have split := child_residue (u:=u) small
      exact (or_congr left right).trans (by tauto)
    · simp only [if_neg h,List.not_mem_nil,false_iff,not_and]
      exact fun _ rem hit => h (necessary small rem hit)

private theorem leaves_nodup (L U r d m a : ℕ) (small : a<m) : (leaves L U r d m a).Nodup := by
  induction d generalizing m a with
  | zero =>
    rw [leaves]
    split
    · rw [laneList,clip_filter]
      exact (List.nodup_range' m (by omega)).filter _
    · exact List.nodup_nil
  | succ d ih =>
    rw [leaves]
    split
    · rw [List.nodup_append]
      refine ⟨ih _ _ (by omega),ih _ _ (by omega),?_⟩
      intro u hl hr
      have l := ((leaves_mem d (by omega : a<m*2)).mp hl).2.1
      have rgt := ((leaves_mem d (by omega : a+m<m*2)).mp hr).2.1
      omega
    · exact List.nodup_nil

/-- The executable candidate list, in dyadic tree order. -/
def candidateList (L U w r : ℕ) : List ℕ := leaves L U r w 1 0

theorem candidateList_spec (L U w r : ℕ) :
    (candidateList L U w r).Nodup ∧ (candidateList L U w r).toFinset = candidates L U w r := by
  refine ⟨leaves_nodup _ _ _ _ _ _ (by decide), ?_⟩
  ext u
  simp only [candidateList, List.mem_toFinset, leaves_mem w (by decide : 0<1),Nat.mod_one,
    one_mul, true_and, candidate_spec]

private def productMod (n : ℕ) : List ℕ → ℕ
  | [] => 1%n
  | x::xs => (x*productMod n xs)%n

private theorem productMod_eq (n : ℕ) (xs : List ℕ) : productMod n xs = xs.prod%n := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [productMod,ih,List.prod_cons,Nat.mul_mod_mod]

private def batchNative (n L U w r : ℕ) : ℕ := (productMod n (leaves L U r w 1 0)).gcd n

@[csimp] private theorem batch_native_eq : @batch = @batchNative := by
  funext n L U w r
  obtain ⟨nodup,same⟩ := candidateList_spec L U w r
  rw [product_gcd, ←same, List.prod_toFinset _ nodup]
  unfold batchNative
  rw [productMod_eq, ← Nat.gcd_rec, Nat.gcd_comm]
  simp [candidateList]

/-- A balanced product supplies both endpoints of the trial interval. -/
def evaluate (n w r : ℕ) : ℕ := batch n ((n/2).sqrt+1) n.sqrt w r

theorem evaluate_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) (band : q<2*p)
    (w r : ℕ) : evaluate (p*q) w r = if p^2 ≡ r [MOD 2^w] then p else 1 := by
  have upper : p ≤ (p*q).sqrt := Nat.le_sqrt.mpr (Nat.mul_le_mul_left p lt.le)
  have lower : (p*q/2).sqrt < p := by
    apply Nat.sqrt_lt.mpr
    apply (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_left band hp.pos
  exact exact hp hq lt band (Nat.succ_pos _) lower upper le_rfl

/-- Every positive-width odd ending equality has a product-only test with
no Pascal coefficient evaluation. A positive answer gives the entire factor. -/
theorem adjacent {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) (band : q<2*p)
    (op : Odd p) (oq : Odd q) (orr : Odd r) (w : ℕ) :
    evaluate (p*q) (w+1) r =
      if Odd (lane (p*q) ((r:ZMod (2*2^w))-1) + lane (p*q) (r:ZMod (2*2^w))) then p else 1 := by
  simp only [evaluate_eq hp hq lt band, odd_ending hp hq lt band op oq orr, pow_succ, Nat.mul_comm (2^w) 2]

/-- The two children of a digit query partition the previous candidates.
In particular a negative query discards a disjoint batch of tested leaves. -/
theorem partition {r L U w : ℕ} (short : r < 2^w) :
    Disjoint (candidates L U (w+1) r) (candidates L U (w+1) (r+2^w)) ∧
    candidates L U (w+1) r ∪ candidates L U (w+1) (r+2^w) = candidates L U w r := by
  let m := 2^w
  have wide : 2^(w+1)=m*2 := pow_succ ..
  have small : r < m := short
  have classify (a : ℕ) : (a%(m*2)=r ∨ a%(m*2)=r+m) ↔ a%m=r := by
    have reduce := Nat.mod_mod_of_dvd a (dvd_mul_right m 2)
    have max := Nat.mod_lt a (show 0<m*2 by omega)
    by_cases tiny : a%(m*2)<m
    · rw [Nat.mod_eq_of_lt tiny] at reduce
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : m ≤ a%(m*2)), Nat.mod_eq_of_lt (by omega)] at reduce
      omega
  have unfoldLow (a : ℕ) : a ≡ r [MOD 2^w] ↔ a%m=r := by simp only [Nat.ModEq, Nat.mod_eq_of_lt short, m]
  have unfoldLeft (a : ℕ) : a ≡ r [MOD 2^(w+1)] ↔ a%(m*2)=r := by
    simp only [Nat.ModEq, wide, Nat.mod_eq_of_lt (by omega : r < m*2)]
  have unfoldRight (a : ℕ) : a ≡ r+2^w [MOD 2^(w+1)] ↔ a%(m*2)=r+m := by
    change (a%(m*2)=(r+m)%(m*2)) ↔ _
    rw [Nat.mod_eq_of_lt (by omega : r+m<m*2)]
  constructor
  · apply Finset.disjoint_left.mpr
    intro a ha hb
    have left := (unfoldLeft _).mp ((candidate_spec ..).mp ha).2
    have right := (unfoldRight _).mp ((candidate_spec ..).mp hb).2
    omega
  · ext a
    simp only [mem_union, candidate_spec, unfoldLeft, unfoldRight, unfoldLow, ← and_or_left, classify]

theorem control : ExactFactorization 34717 [149,233] ∧
    evaluate 34717 4 1 = 1 ∧ evaluate 34717 5 9 = 1 ∧
    evaluate 34717 6 25 = 1 ∧ evaluate 34717 7 57 = 149 := by
  refine ⟨by norm_num [ExactFactorization], ?_⟩
  have checks := evaluate_eq (by norm_num : Nat.Prime 149) (by norm_num : Nat.Prime 233)
    (by decide : 149 < 233) (by decide : 233 < 2*149)
  rw [show 34717=149*233 by decide, checks, checks, checks, checks]
  decide

end PrimeFactors.PascalLaneEqualityBatch
