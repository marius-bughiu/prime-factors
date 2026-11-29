import PrimeFactors.SixteenResiduePairSignature

/-! The minimum size of a single cyclic alphabet for all eight product
classes. The small exhaustive check uses an input translation and an
output translation, both of which preserve all unordered-pair distinctions. -/
namespace PrimeFactors.FixedSixteenWeightMinimum
open SixteenResiduePairSignature Finset

/-- A graph in a product of abelian groups has unique unordered sums exactly
when all its nonzero directional differences take distinct values. -/
theorem directional {G A : Type*} [AddCommGroup G] [AddCommGroup A] (w : G → A) :
    (∀ x y u v, x+y=u+v → w x+w y=w u+w v → (x=u ∧ y=v) ∨ (x=v ∧ y=u)) ↔
      ∀ t : G, t≠0 → Function.Injective (fun x => w (x+t)-w x) := by
  constructor
  · intro sep t ne x y h
    have same : w (x+t)+w y = w (y+t)+w x := by
      change w (x+t)-w x=w (y+t)-w y at h
      simpa [add_comm] using sub_eq_sub_iff_add_eq_add.mp h
    rcases sep (x+t) y (y+t) x (by abel) same with pair | pair
    · exact pair.2.symm
    · exact (ne (add_eq_left.mp pair.1)).elim
  · intro dif x y u v sums codes
    by_cases xu : x=u
    · exact Or.inl ⟨xu,add_left_cancel (xu ▸ sums)⟩
    · have delta : x-u≠0 := sub_ne_zero.mpr xu
      have h : y+(x-u)=v := by rw [←add_sub_assoc,add_comm y x,sums]; abel
      have uy := dif (x-u) delta (a₁:=u) (a₂:=y) (by
        change w (u+(x-u))-w u=w (y+(x-u))-w y
        rw [show u+(x-u)=x by abel,h]
        exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using codes))
      exact Or.inr ⟨by rw [←h,←uy]; abel,uy.symm⟩

private noncomputable def move (t i : Fin 8) : Fin 8 := index (residue t*residue i)

private theorem canonical {k : ℕ} (w : Fin 8 → ℕ) (sep : ∀ i, Separates w k (residue i))
    {a b c d : Fin 8} (same : product (a,b)=product (c,d))
    (distinct : ordered a b≠ordered c d) :
    (w a+w b)%k≠(w c+w d)%k := by
  have mem : ∀ i j : Fin 8, ordered i j∈pairs (residue (index (product (i,j)))) := by decide +kernel
  have tagEq (i j : Fin 8) : tag w k (ordered i j)=(w i+w j)%k := by
    by_cases le : i≤j <;> simp [ordered,le,tag,Nat.add_comm]
  intro eq
  apply distinct
  apply sep (index (product (a,b))) (mem a b) (same ▸ mem c d)
  rwa [tagEq,tagEq]

private noncomputable def mate (i : Fin 8) : Fin 8 := move i 4

private theorem move_one (i : Fin 8) : move i 0=i := by revert i; decide +kernel
private theorem mate_twice (i : Fin 8) : mate (mate i)=i := by revert i; decide +kernel

private theorem small_step {k : ℕ} (pos : 0<k) (small : k≤12) (w : Fin 8 → ℕ)
    (sep : ∀ i, Separates w k (residue i)) :
    ∃ t : Fin 8, ((w (mate t) : ZMod k)-w t).val.Coprime k := by
  letI : NeZero k := ⟨pos.ne'⟩
  let diff (i : Fin 8) := (w (mate i) : ZMod k)-w i
  have toggle (i : Fin 8) : diff (mate i)= -diff i := by simp [diff,mate_twice]
  have inj : Function.Injective diff := by
    intro i j eq
    by_contra ne
    have tab : ∀ i j : Fin 8, i≠j →
        product (mate i,j)=product (mate j,i) ∧ ordered (mate i) j≠ordered (mate j) i := by decide +kernel
    have h := tab i j ne
    apply canonical w sep h.1 h.2
    change (w (mate i) : ZMod k)-w i=w (mate j)-w j at eq
    have sums : (w (mate i):ZMod k)+w j=w (mate j)+w i := by
      linear_combination eq
    have cast : ((w (mate i)+w j:ℕ):ZMod k)=((w (mate j)+w i:ℕ):ZMod k) := by simpa using sums
    exact (ZMod.natCast_eq_natCast_iff ..).mp cast
  by_contra no
  have miss (i : Fin 8) : ¬(diff i).val.Coprime k := fun h => no ⟨i,h⟩
  let mask (m : ℕ) [NeZero m] := (univ : Finset (ZMod m)).filter fun z =>
    ¬z.val.Coprime m ∧ z≠ -z
  have cap : ∀ j : Fin 12, (mask (j.val+1)).card<8 := by decide +kernel
  have sub : univ.image diff ⊆ mask k := by
    intro d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    apply mem_filter.mpr
    refine ⟨mem_univ _,miss i,?_⟩
    intro h
    have hi := inj (h.trans (toggle i).symm)
    exact (by decide +kernel : ∀ v : Fin 8, v≠mate v) i hi
  have bound := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at bound
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  exact (Nat.not_le_of_gt (cap ⟨j,by omega⟩)) bound

private noncomputable def roots : Fin 4 → Fin 8 := ![1,5,2,6]

/-- The square subgroup generator 9 is fixed. The generator 7 can have
either image 7 or 15 and the generator 3 can have any of its four images. -/
private noncomputable def relabel (s : Bool) (j : Fin 4) : Fin 8 → Fin 8 :=
  let b : Fin 8 := if s then 7 else 3
  let d := roots j
  ![0,d,move b d,b,4,mate d,mate (move b d),mate b]

private theorem move_inj (t : Fin 8) : Function.Injective (move t) := by
  change ∀ ⦃i j : Fin 8⦄, move t i=move t j → i=j
  revert t; decide +kernel

private theorem relabel_inj (s : Bool) (j : Fin 4) : Function.Injective (relabel s j) := by
  change ∀ ⦃i l : Fin 8⦄, relabel s j i=relabel s j l → i=l
  revert s j; decide +kernel

private theorem move_product (t a b : Fin 8) : product (move t a,move t b) =
    (residue t^2*product (a,b))%16 := by revert t a b; decide +kernel

private theorem relabel_product (s : Bool) (j : Fin 4) (a b : Fin 8) :
    product (relabel s j a,relabel s j b)=residue (relabel s j (index (product (a,b)))) := by
  revert s j a b; decide +kernel

private theorem ordered_eq {a b c d : Fin 8} :
    ordered a b=ordered c d ↔ (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  simp only [ordered]; split_ifs <;> simp [Prod.mk.injEq] <;> omega


/-- Positions u,a,b,c,d,e,f,g correspond to residues 1,9,7,15,3,11,5,13.
Each stage compares precisely those tags which share a product and which
first become known at the newly assigned position. The witness proof below
derives these comparisons from the original eight product fibers. -/
private def stage2 (k u a b : ℕ) : Bool :=
  ((u+u)%k != (b+b)%k) && ((a+a)%k != (b+b)%k)

private def stage3 (k u a b c : ℕ) : Bool :=
  ((u+u)%k != (c+c)%k) && ((u+a)%k != (b+c)%k) &&
  ((u+b)%k != (a+c)%k) && ((u+c)%k != (a+b)%k) &&
  ((a+a)%k != (c+c)%k) && ((b+b)%k != (c+c)%k)

private def stage4 (k u a b c d : ℕ) : Bool :=
  ((u+a)%k != (d+d)%k) && ((b+c)%k != (d+d)%k)

private def stage5 (k u a b c d e : ℕ) : Bool :=
  ((u+u)%k != (d+e)%k) && ((u+a)%k != (e+e)%k) &&
  ((u+d)%k != (a+e)%k) && ((u+e)%k != (a+d)%k) &&
  ((a+a)%k != (d+e)%k) && ((b+b)%k != (d+e)%k) &&
  ((b+c)%k != (e+e)%k) && ((b+d)%k != (c+e)%k) &&
  ((b+e)%k != (c+d)%k) && ((c+c)%k != (d+e)%k) &&
  ((d+d)%k != (e+e)%k)

private def stage6 (k u a b c d e f : ℕ) : Bool :=
  ((u+a)%k != (f+f)%k) && ((u+b)%k != (e+f)%k) &&
  ((u+c)%k != (d+f)%k) && ((u+d)%k != (b+f)%k) &&
  ((u+e)%k != (c+f)%k) && ((u+f)%k != (b+d)%k) &&
  ((u+f)%k != (c+e)%k) && ((a+b)%k != (d+f)%k) &&
  ((a+c)%k != (e+f)%k) && ((a+d)%k != (c+f)%k) &&
  ((a+e)%k != (b+f)%k) && ((a+f)%k != (b+e)%k) &&
  ((a+f)%k != (c+d)%k) && ((b+c)%k != (f+f)%k) &&
  ((d+d)%k != (f+f)%k) && ((e+e)%k != (f+f)%k)

private def stage7 (k u a b c d e f g : ℕ) : Bool :=
  ((u+u)%k != (f+g)%k) && ((u+a)%k != (g+g)%k) &&
  ((u+b)%k != (d+g)%k) && ((u+c)%k != (e+g)%k) &&
  ((u+d)%k != (c+g)%k) && ((u+e)%k != (b+g)%k) &&
  ((u+f)%k != (a+g)%k) && ((u+g)%k != (a+f)%k) &&
  ((u+g)%k != (b+e)%k) && ((u+g)%k != (c+d)%k) &&
  ((a+a)%k != (f+g)%k) && ((a+b)%k != (e+g)%k) &&
  ((a+c)%k != (d+g)%k) && ((a+d)%k != (b+g)%k) &&
  ((a+e)%k != (c+g)%k) && ((a+g)%k != (b+d)%k) &&
  ((a+g)%k != (c+e)%k) && ((b+b)%k != (f+g)%k) &&
  ((b+c)%k != (g+g)%k) && ((b+f)%k != (c+g)%k) &&
  ((b+g)%k != (c+f)%k) && ((c+c)%k != (f+g)%k) &&
  ((d+d)%k != (g+g)%k) && ((d+e)%k != (f+g)%k) &&
  ((d+f)%k != (e+g)%k) && ((d+g)%k != (e+f)%k) &&
  ((e+e)%k != (g+g)%k) && ((f+f)%k != (g+g)%k)

private def someBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n+1 => f n || someBelow f n

private theorem someBelow_of {f : ℕ → Bool} {x k : ℕ} (less : x<k) (ok : f x=true) :
    someBelow f k=true := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : x=k
    · simp [someBelow,←h,ok]
    · rw [someBelow,Bool.or_eq_true]
      exact Or.inr (ih (by omega))

private def hasTable (k : ℕ) : Bool :=
  someBelow (fun b => stage2 k 0 1 b &&
    someBelow (fun c => (b≤c) && stage3 k 0 1 b c &&
      someBelow (fun d => stage4 k 0 1 b c d &&
        someBelow (fun e => (d≤e) && stage5 k 0 1 b c d e &&
          someBelow (fun f => (d≤f) && stage6 k 0 1 b c d e f &&
            someBelow (fun g => (d≤g) && stage7 k 0 1 b c d e f g) k) k) k) k) k) k

private theorem stages {k : ℕ} (v : Fin 8 → ℕ)
    (ok : ∀ a b c d : Fin 8, product (a,b)=product (c,d) → ordered a b≠ordered c d →
      (v a+v b)%k≠(v c+v d)%k) :
    stage2 k (v 0) (v 4) (v 3)=true ∧
    stage3 k (v 0) (v 4) (v 3) (v 7)=true ∧
    stage4 k (v 0) (v 4) (v 3) (v 7) (v 1)=true ∧
    stage5 k (v 0) (v 4) (v 3) (v 7) (v 1) (v 5)=true ∧
    stage6 k (v 0) (v 4) (v 3) (v 7) (v 1) (v 5) (v 2)=true ∧
    stage7 k (v 0) (v 4) (v 3) (v 7) (v 1) (v 5) (v 2) (v 6)=true := by
  simp only [stage2,stage3,stage4,stage5,stage6,stage7,Bool.and_eq_true,bne_iff_ne]
  repeat' apply And.intro
  all_goals apply ok <;> decide +kernel

private theorem accepted {k : ℕ} (large : 7≤k) (small : k≤12)
    (w : Fin 8 → ℕ) (sep : ∀ i, Separates w k (residue i)) : hasTable k=true := by
  letI : NeZero k := ⟨by omega⟩
  obtain ⟨t,unit⟩ := small_step (by omega) small w sep
  let diff := (w (mate t):ZMod k)-w t
  let u := ZMod.unitOfCoprime diff.val unit
  have ud : (u : ZMod k)=diff := by simp [u]
  let z (i : Fin 8) : ZMod k := (↑u⁻¹ : ZMod k)*((w (move t i) : ZMod k)-w t)
  have zero : z 0=0 := by simp [z,move_one]
  have one : z 4=1 := by
    change (↑u⁻¹ : ZMod k)*diff=1
    rw [←ud,Units.inv_mul]
  have undo (i : Fin 8) : (u:ZMod k)*z i = (w (move t i):ZMod k)-w t := by
    simp [z,←mul_assoc]
  let s := decide ((z 7).val < (z 3).val)
  obtain ⟨j,_,least⟩ := Finset.exists_min_image (univ : Finset (Fin 4))
    (fun j => (z (roots j)).val) univ_nonempty
  let v (i : Fin 8) := (z (relabel s j i)).val
  have v0 : v 0=0 := by simpa [v,relabel] using congrArg ZMod.val zero
  have v4 : v 4=1 := by
    change (z 4).val=1
    rw [one,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega)]
  have bc : v 3≤v 7 := by
    by_cases h : (z 7).val < (z 3).val
    · simpa [v,s,relabel,h,show mate 7=3 by decide +kernel] using h.le
    · simpa [v,s,relabel,h,show mate 3=7 by decide +kernel] using le_of_not_gt h
  have dl (i : Fin 8) (inside : i=5 ∨ i=2 ∨ i=6) : v 1≤v i := by
    have h : ∀ s j i, i=5 ∨ i=2 ∨ i=6 → ∃ h, relabel s j i=roots h := by decide +kernel
    obtain ⟨e,he⟩ := h s j i inside
    change (z (roots j)).val≤(z (relabel s j i)).val
    rw [he]; exact least e (mem_univ _)
  have ok (a b c d : Fin 8) (same : product (a,b)=product (c,d))
      (distinct : ordered a b≠ordered c d) : (v a+v b)%k≠(v c+v d)%k := by
    let image (i : Fin 8) := move t (relabel s j i)
    have mapProduct : product (image a,image b)=product (image c,image d) := by
      simp only [image,move_product,relabel_product,same]
    have inject : Function.Injective image := (move_inj t).comp (relabel_inj s j)
    have separate : ordered (image a) (image b)≠ordered (image c) (image d) := by
      intro he
      apply distinct
      rw [ordered_eq] at he ⊢
      simpa only [inject.eq_iff] using he
    intro eq
    apply canonical w sep mapProduct separate
    have he : z (relabel s j a)+z (relabel s j b) = z (relabel s j c)+z (relabel s j d) :=
      ZMod.val_injective k (by simpa [ZMod.val_add,v] using eq)
    have raw := congrArg (fun x => (u:ZMod k)*x) he
    simp only [mul_add,undo] at raw
    have cast : ((w (image a)+w (image b):ℕ):ZMod k)=((w (image c)+w (image d):ℕ):ZMod k) := by
      push_cast; dsimp only [image]; linear_combination raw
    exact (ZMod.natCast_eq_natCast_iff ..).mp cast
  have proofs := stages v ok
  rw [v0,v4] at proofs
  rcases proofs with ⟨hb,hc,hd,he,hf,hg⟩
  have vr (i : Fin 8) : v i<k := ZMod.val_lt _
  unfold hasTable
  apply someBelow_of (vr 3)
  rw [hb,Bool.true_and]
  apply someBelow_of (vr 7)
  simp only [bc,decide_true,hc,Bool.true_and]
  apply someBelow_of (vr 1)
  rw [hd,Bool.true_and]
  apply someBelow_of (vr 5)
  simp only [dl 5 (Or.inl rfl),decide_true,he,Bool.true_and]
  apply someBelow_of (vr 2)
  simp only [dl 2 (Or.inr (Or.inl rfl)),decide_true,hf,Bool.true_and]
  apply someBelow_of (vr 6)
  simp [dl 6 (Or.inr (Or.inr rfl)),hg]

set_option maxHeartbeats 0 in
private theorem no_table : ∀ k : Fin 6, hasTable (7+k.val)=false := by decide +kernel

/-- A fixed cyclic sum for all product classes needs at least 13 states. -/
theorem lower_bound {k : ℕ} (pos : 0<k) (w : Fin 8 → ℕ)
    (sep : ∀ i, Separates w k (residue i)) : 13≤k := by
  have least : 7≤k := adaptive_optimal 0 w pos (sep 0)
  by_contra low
  have yes := accepted least (by omega) w sep
  have no := no_table ⟨k-7,by omega⟩
  change hasTable (7+(k-7))=false at no
  rw [Nat.add_sub_of_le least,yes] at no
  contradiction

/-- Minimum over all positive moduli and all fixed tables, including tables
assigning the same weight to different residues. -/
theorem minimum : IsLeast {k : ℕ | 0<k ∧ ∃ w : Fin 8 → ℕ,
    ∀ i, Separates w k (residue i)} 13 := by
  refine ⟨⟨by decide,fixedWeight,fixed_separates⟩,?_⟩
  rintro k ⟨pos,w,sep⟩
  exact lower_bound pos w sep

/-- The tag 6 at product residue 9 identifies the diagonal pair of residue
indices 5,5, i.e. the odd residues 11,11. -/
theorem decoder_example : decode fixedWeight 13 9 6 = {(5,5)} := by decide +kernel

end PrimeFactors.FixedSixteenWeightMinimum
