import PrimeFactors.SignedDigitResidueRead

/-! If each factor consists of an odd grid core and one exceptional digit,
two separated residue groups can retain the exceptional digit of one factor
times the core of the other. The odd parts and signed powers of two then
reconstruct both factors. The mixed exceptional term can belong to a third
group or be absorbed by carries in the regular part of the product. -/
namespace PrimeFactors.SignedCrossedDigitGroups

open SignedBinaryWeight SignedDigitResidueRead
open private PrimeFactors.SignedDigitResidueRead.term_shift from PrimeFactors.SignedDigitResidueRead
open private PrimeFactors.SignedDigitResidueRead.value_shift from PrimeFactors.SignedDigitResidueRead

structure Core (d A p : ℕ) (u : Digit) (xs : List Digit) : Prop where
  value_eq : value xs=A
  odd : Odd A
  onGrid : ∀ x∈xs, x.1%d=0
  ordered : xs.Pairwise (fun a z => a.1+2≤z.1)
  represents : (p:ℤ)=A+term u

/-- Two residue classes are distinct and not cyclic neighbors. -/
def Far (d i j : ℕ) : Prop := i≠j ∧ (i+1)%d≠j ∧ (j+1)%d≠i

/-- Finite separation test on the regular band and the three exceptional
residues. It needs no normalization of the whole product. -/
structure Guard (d w : ℕ) (u v : Digit) : Prop where
  band : ∀ i : Fin (w+1), Far d i (u.1%d) ∧ Far d i (v.1%d) ∧ Far d i ((u.1+v.1)%d)
  uv : Far d (u.1%d) (v.1%d)
  uc : Far d (u.1%d) ((u.1+v.1)%d)
  vc : Far d (v.1%d) ((u.1+v.1)%d)

noncomputable def group (N d r : ℕ) : ℤ := slice d r (target N)

private def Gap (a b : Digit) := a.1+2≤b.1 ∨ b.1+2≤a.1

private theorem residue_gap {d : ℕ} (a b : Digit) (far : Far d (a.1%d) (b.1%d)) : Gap a b := by
  obtain ⟨diff,left,right⟩ := far
  by_contra! h
  change ¬(a.1+2≤b.1 ∨ b.1+2≤a.1) at h
  have cases' : a.1=b.1 ∨ a.1+1=b.1 ∨ b.1+1=a.1 := by omega
  rcases cases' with eq|eq|eq
  · exact diff (congrArg (·%d) eq)
  · exact left (by rw [Nat.mod_add_mod,eq])
  · exact right (by rw [Nat.mod_add_mod,eq])

private theorem normalized_perm {N : ℕ} (xs : List Digit) (rep : value xs=N)
    (apart : xs.Pairwise Gap) : (target N).Perm xs := by
  let cmp (a b : Digit) := decide (a.1≤b.1)
  let word := xs.mergeSort cmp
  have perm : word.Perm xs := List.mergeSort_perm _ _
  have gap : word.Pairwise Gap := perm.symm.pairwise apart (fun h => h.symm)
  have sorted : word.Pairwise (fun a b => cmp a b=true) := List.sorted_mergeSort (le:=cmp)
    (by intro a b c ab bc; exact decide_eq_true (le_trans (of_decide_eq_true ab) (of_decide_eq_true bc)))
    (by intro a b; simpa [cmp] using le_total a.1 b.1) xs
  have order : word.Pairwise (fun a b => a.1+2≤b.1) := (sorted.and gap).imp (by
    intro a b h
    have le : a.1≤b.1 := of_decide_eq_true h.1
    rcases h.2 with good|opp
    · exact good
    · omega)
  rw [target_of_separated word order (((perm.map term).sum_eq : value word=value xs).trans rep)]
  exact perm

private theorem shift_class {d : ℕ} (e : Digit) (xs : List Digit) (grid : ∀ x∈xs, x.1%d=0) :
    ∀ x∈xs.map (shift e), x.1%d=e.1%d := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  simp [shift,Nat.add_mod (e.1),grid _ hy]

private theorem shift_gaps (e : Digit) (xs : List Digit) (ord : xs.Pairwise (fun a z => a.1+2≤z.1)) :
    (xs.map (shift e)).Pairwise Gap :=
  List.pairwise_map.mpr (ord.imp (by intro a z sep; apply Or.inl; simp only [shift]; omega))

private theorem slice_append (d r : ℕ) (xs ys : List Digit) :
    slice d r (xs++ys)=slice d r xs+slice d r ys := by simp [SignedDigitResidueRead.slice]

private theorem one_class {d s : ℕ} (r : ℕ) (xs : List Digit) (mono : ∀ x∈xs, x.1%d=s) :
    slice d r xs=(if s=r then value xs else 0) := by
  induction xs with
  | nil => simp [SignedDigitResidueRead.slice,value]
  | cons x xs ih =>
    have head := mono x List.mem_cons_self
    have tail := ih (fun z hz => mono z (List.mem_cons_of_mem _ hz))
    change (if x.1%d=r then term x else 0)+slice d r xs=_
    rw [head,tail]
    by_cases h : s=r <;> simp [h,value]

private theorem empty_class {d r : ℕ} (xs : List Digit) (away : ∀ x∈xs, x.1%d≠r) :
    slice d r xs=0 := by
  rw [filtered,List.filter_eq_nil_iff.mpr (fun x hx => by simp [away x hx])]
  rfl

/-- The three product-only group identities, assuming separated source bands.
Normalizing the integer AB independently supplies the regular word. -/
theorem identities {d w A B p q : ℕ} {u v : Digit} {xs ys : List Digit}
    (cp : Core d A p u xs) (cq : Core d B q v ys) (regular : List Digit)
    (rep : value regular=(A:ℤ)*B) (ord : regular.Pairwise (fun a b => a.1+2≤b.1))
    (band : ∀ x∈regular, x.1%d≤w) (safe : Guard d w u v) :
    group (p*q) d (u.1%d)=(B:ℤ)*term u ∧ group (p*q) d (v.1%d)=(A:ℤ)*term v ∧
    group (p*q) d ((u.1+v.1)%d)=term u*term v := by
  let U := ys.map (shift u)
  let V := xs.map (shift v)
  let C := [shift u v]
  let raw := regular++(U++(V++C))
  have uc := shift_class u ys cq.onGrid
  have vc := shift_class v xs cp.onGrid
  have cc (z : Digit) (hz : z∈C) : z.1%d=(u.1+v.1)%d := by
    obtain rfl := List.mem_singleton.mp hz
    rfl
  have reg (z : Digit) (hz : z∈regular) := safe.band ⟨z.1%d,Nat.lt_succ_of_le (band z hz)⟩
  have gaps : raw.Pairwise Gap := by
    apply List.pairwise_append.mpr
    refine ⟨ord.imp (fun h => Or.inl h),?_,?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨shift_gaps u ys cq.ordered,?_,?_⟩
      · apply List.pairwise_append.mpr
        exact ⟨shift_gaps v xs cp.ordered,by simp [C],fun a ha b hb =>
          residue_gap a b (by rw [vc a ha,cc b hb]; exact safe.vc)⟩
      · intro a ha b hb
        apply residue_gap
        rw [uc a ha]
        rcases List.mem_append.mp hb with hv|hc
        · rw [vc b hv]; exact safe.uv
        · rw [cc b hc]; exact safe.uc
    · intro a ha b hb
      apply residue_gap
      rcases List.mem_append.mp hb with hu|rest
      · rw [uc b hu]; exact (reg a ha).1
      rcases List.mem_append.mp rest with hv|hc
      · rw [vc b hv]; exact (reg a ha).2.1
      · rw [cc b hc]; exact (reg a ha).2.2
  have valU : value U=(B:ℤ)*term u := (PrimeFactors.SignedDigitResidueRead.value_shift u ys).trans (by rw [cq.value_eq])
  have valV : value V=(A:ℤ)*term v := (PrimeFactors.SignedDigitResidueRead.value_shift v xs).trans (by rw [cp.value_eq])
  have valC : value C=term u*term v := by simp [C,value,PrimeFactors.SignedDigitResidueRead.term_shift,mul_comm]
  have add (l m : List Digit) : value (l++m)=value l+value m := by simp [value]
  have total : value raw=p*q := by
    simp only [raw,add,valU,valV,valC,rep,cp.represents,cq.represents]
    ring
  have perm := normalized_perm raw (N:=p*q) (by exact_mod_cast total) gaps
  have atClass (r : ℕ) (away : ∀ x∈regular, x.1%d≠r) :
      group (p*q) d r=(if u.1%d=r then (B:ℤ)*term u else 0)+
        (if v.1%d=r then (A:ℤ)*term v else 0)+
        (if (u.1+v.1)%d=r then term u*term v else 0) := by
    have eq : group (p*q) d r=slice d r raw :=
      (perm.map (fun x : Digit => if x.1%d=r then term x else 0)).sum_eq
    rw [eq]
    simp only [raw,slice_append,empty_class _ away,one_class r U uc,one_class r V vc,
      one_class r C cc,valU,valV,valC]
    ring
  exact ⟨by simpa [safe.uv.1.symm,safe.uc.1.symm] using atClass (u.1%d) (fun x hx => (reg x hx).1.1),
    by simpa [safe.uv.1,safe.vc.1.symm] using atClass (v.1%d) (fun x hx => (reg x hx).2.1.1),
    by simpa [safe.uc.1,safe.vc.1] using atClass ((u.1+v.1)%d) (fun x hx => (reg x hx).2.2.1)⟩

/-- The two protected classes can also be separated from a single joint
regular word representing AB plus the product of the exceptional terms. -/
structure TwoGuard (d w : ℕ) (u v : Digit) : Prop where
  band : ∀ i : Fin (w+1), Far d i (u.1%d) ∧ Far d i (v.1%d)
  uv : Far d (u.1%d) (v.1%d)

/-- Only two classes need survive. The product of the exceptional terms
may cancel or carry anywhere in the independently normalized regular band. -/
theorem two_groups {d w A B p q : ℕ} {u v : Digit} {xs ys : List Digit}
    (cp : Core d A p u xs) (cq : Core d B q v ys) (regular : List Digit)
    (rep : value regular=(A:ℤ)*B+term u*term v)
    (ord : regular.Pairwise (fun a b => a.1+2≤b.1))
    (band : ∀ x∈regular, x.1%d≤w) (safe : TwoGuard d w u v) :
    group (p*q) d (u.1%d)=(B:ℤ)*term u ∧ group (p*q) d (v.1%d)=(A:ℤ)*term v := by
  let U := ys.map (shift u)
  let V := xs.map (shift v)
  let raw := regular++(U++V)
  have uc := shift_class u ys cq.onGrid
  have vc := shift_class v xs cp.onGrid
  have reg (z : Digit) (hz : z∈regular) := safe.band ⟨z.1%d,Nat.lt_succ_of_le (band z hz)⟩
  have crossUV (x : Digit) (hx : x∈U) (y : Digit) (hy : y∈V) : Gap x y :=
    residue_gap x y (by rw [uc x hx,vc y hy]; exact safe.uv)
  have gaps : raw.Pairwise Gap := by
    refine List.pairwise_append.mpr ⟨ord.imp (fun h => Or.inl h),
      List.pairwise_append.mpr ⟨shift_gaps u ys cq.ordered,shift_gaps v xs cp.ordered,crossUV⟩,?_⟩
    intro x hx y hy
    apply residue_gap
    rcases List.mem_append.mp hy with hu|hv
    · rw [uc y hu]; exact (reg x hx).1
    · rw [vc y hv]; exact (reg x hx).2
  have valU : value U=(B:ℤ)*term u := (PrimeFactors.SignedDigitResidueRead.value_shift u ys).trans (by rw [cq.value_eq])
  have valV : value V=(A:ℤ)*term v := (PrimeFactors.SignedDigitResidueRead.value_shift v xs).trans (by rw [cp.value_eq])
  have add (l m : List Digit) : value (l++m)=value l+value m := by simp [value]
  have total : value raw=p*q := by
    simp only [raw,add,valU,valV,rep,cp.represents,cq.represents]
    ring
  have perm := normalized_perm raw (N:=p*q) (by exact_mod_cast total) gaps
  have atClass (r : ℕ) (away : ∀ x∈regular, x.1%d≠r) :
      group (p*q) d r=(if u.1%d=r then (B:ℤ)*term u else 0)+
        (if v.1%d=r then (A:ℤ)*term v else 0) := by
    have eq : group (p*q) d r=slice d r raw :=
      (perm.map (fun x : Digit => if x.1%d=r then term x else 0)).sum_eq
    rw [eq]
    simp only [raw,slice_append,empty_class _ away,one_class r U uc,one_class r V vc,valU,valV,zero_add]
  exact ⟨by simpa [safe.uv.1.symm] using atClass (u.1%d) (fun x hx => (reg x hx).1.1),
    by simpa [safe.uv.1] using atClass (v.1%d) (fun x hx => (reg x hx).2.1)⟩

noncomputable def oddMagnitude (S : ℤ) := S.natAbs / FloorSquareShift.twoPart S.natAbs

noncomputable def signedScale (S : ℤ) : ℤ :=
  if S<0 then -(FloorSquareShift.twoPart S.natAbs:ℤ) else (FloorSquareShift.twoPart S.natAbs:ℤ)

/-- Assemble the odd core in the second group with the signed exceptional
binary power in the first. Switching the two labels gives the other factor. -/
noncomputable def factor (N d r t : ℕ) : ℤ :=
  oddMagnitude (group N d t) + signedScale (group N d r)

theorem read_core (A : ℕ) (odd : Odd A) (u : Digit) :
    oddMagnitude ((A:ℤ)*term u)=A ∧ signedScale ((A:ℤ)*term u)=term u ∧
    FloorSquareShift.twoPart ((A:ℤ)*term u).natAbs=2^u.1 := by
  have mag : (term u).natAbs=2^u.1 := by
    rcases u with ⟨i,s⟩
    cases s <;> simp [term,sign,Int.natAbs_pow]
  have scale : FloorSquareShift.twoPart ((A:ℤ)*term u).natAbs=2^u.1 := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,mag,FloorSquareShift.twoPart_odd_mul _ odd]
  refine ⟨odd_part u odd rfl,?_,scale⟩
  have pos : (0:ℤ)<A := by exact_mod_cast odd.pos
  rcases u with ⟨i,s⟩
  cases s with
  | false =>
    have neg : (A:ℤ)*term (i,false)<0 :=
      mul_neg_of_pos_of_neg pos (by simp [term,sign])
    rw [signedScale,if_pos neg,scale]
    simp [term,sign]
  | true =>
    have nonneg : 0≤(A:ℤ)*term (i,true) :=
      mul_nonneg pos.le (by simp [term,sign])
    rw [signedScale,if_neg (not_lt.mpr nonneg),scale]
    simp [term,sign]

/-- From the two group identities alone, recover both factors and the
magnitudes of the two exceptional powers using the product and class labels. -/
theorem recover_of_groups {N d r t A B p q : ℕ} {u v : Digit} {xs ys : List Digit}
    (cp : Core d A p u xs) (cq : Core d B q v ys)
    (eu : group N d r=(B:ℤ)*term u) (ev : group N d t=(A:ℤ)*term v) :
    factor N d r t=p ∧ factor N d t r=q ∧
    FloorSquareShift.twoPart (group N d r).natAbs=2^u.1 ∧
    FloorSquareShift.twoPart (group N d t).natAbs=2^v.1 := by
  have one := read_core B cq.odd u
  have two := read_core A cp.odd v
  simp only [factor,eu,ev,one.1,one.2.1,one.2.2,two.1,two.2.1,two.2.2,cp.represents,cq.represents,
    and_self]

/-- The two product-only readings recover the factors even when the mixed
exceptional term is absorbed into the regular band. -/
theorem recover_two {d w A B p q : ℕ} {u v : Digit} {xs ys : List Digit}
    (cp : Core d A p u xs) (cq : Core d B q v ys) (regular : List Digit)
    (rep : value regular=(A:ℤ)*B+term u*term v)
    (ord : regular.Pairwise (fun a b => a.1+2≤b.1))
    (band : ∀ x∈regular, x.1%d≤w) (safe : TwoGuard d w u v) :
    factor (p*q) d (u.1%d) (v.1%d)=p ∧ factor (p*q) d (v.1%d) (u.1%d)=q := by
  have groups := two_groups cp cq regular rep ord band safe
  have both := recover_of_groups cp cq groups.1 groups.2
  exact ⟨both.1,both.2.1⟩

/-- At stride seven each occupied group is coprime to this semiprime.
The odd part of each exceptional group completes the other group's factor. -/
theorem control :
    131*97=12707 ∧ Nat.Prime 131 ∧ Nat.Prime 97 ∧
    group 12707 7 0=16255 ∧ group 12707 7 2=516 ∧ group 12707 7 5= -4064 ∧
    Nat.gcd 12707 16255=1 ∧ Nat.gcd 12707 516=1 ∧ Nat.gcd 12707 4064=1 ∧
    factor 12707 7 2 5=131 ∧ factor 12707 7 5 2=97 := by
  let word : List Digit := [(0,false),(2,true),(5,true),(7,false),(9,true),(12,false),(14,true)]
  have canonical : target 12707=word := target_of_separated word (by decide) (by decide)
  have reg : group 12707 7 0=16255 := by rw [group,canonical]; decide
  have left : group 12707 7 2=516 := by rw [group,canonical]; decide
  have right : group 12707 7 5= -4064 := by rw [group,canonical]; decide
  have ru := read_core 129 (show Odd 129 from ⟨64,by decide⟩) (2,true)
  have rv := read_core 127 (show Odd 127 from ⟨63,by decide⟩) (5,false)
  norm_num [term,sign] at ru rv
  refine ⟨by decide,by decide,by decide,reg,left,right,by decide,by decide,by decide,?_,?_⟩
  · rw [factor,left,right,rv.1,ru.2.1]; decide
  · rw [factor,left,right,ru.1,rv.2.1]; decide

end PrimeFactors.SignedCrossedDigitGroups
