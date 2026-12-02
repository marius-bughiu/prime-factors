import PrimeFactors.OddPrefixDistance
import PrimeFactors.OddPrefixSineSites

/-! A short signed simultaneous shift with odd total nearly exchanges the two
values of a four-column discrepancy. This gives distance and prefix bounds for
every common dilation; the shift itself need not be an observed site. -/
namespace PrimeFactors.OddGridOddShiftDistance

open Finset OddPrefixShiftKernel OddPrefixDistance
open private even_word from PrimeFactors.OddPrefixDistance
open scoped Classical

private noncomputable def exceptional {d : ℕ} [NeZero d] (a : (ZMod d)ˣ) (s : ZMod d) (v : ℕ) :=
  univ.filter fun j : ZMod d => column a (j+s) ≠ column a j + (v:Bit)

private theorem positive_shift {d v : ℕ} [NeZero d] (a : (ZMod d)ˣ) (s : ZMod d)
    (vl : v<d) (plus : s*a.val=(v:ZMod d)) : (exceptional a s v).card ≤ v := by
  let f (j : ZMod d) := d-1-(j*a.val).val
  have maps (j : ZMod d) (hj : j∈exceptional a s v) : f j ∈ range v := by
    have wrap : d≤(j*a.val).val+v := by
      by_contra! no
      have nv : ((v:ZMod d)).val=v := (ZMod.val_natCast ..).trans (Nat.mod_eq_of_lt vl)
      apply (mem_filter.mp hj).2
      have nowrap : (j*a.val).val+((v:ZMod d)).val<d := by rwa [nv]
      simp only [column,add_mul,plus,ZMod.val_add_of_lt nowrap,nv,Nat.cast_add]
    have room := (j*a.val).val_lt
    apply mem_range.mpr; dsimp [f]; omega
  have inj : Set.InjOn f (exceptional a s v) := by
    intro x _ y _ eq
    have h := (x*a.val).val_lt
    have k := (y*a.val).val_lt
    apply a.isUnit.mul_right_cancel
    apply ZMod.val_injective
    dsimp [f] at eq
    omega
  simpa only [card_range] using card_le_card_of_injOn f maps inj

/-- Apart from at most v full-grid sites this column changes by v modulo two.
The signed representative can have either sign. -/
private theorem signed_shift {d v : ℕ} [NeZero d] (a : (ZMod d)ˣ) (s : ZMod d)
    (vl : v<d) (rep : s*a.val=(v:ZMod d) ∨ s*a.val= -(v:ZMod d)) :
    (exceptional a s v).card≤v := by
  rcases rep with plus|minus
  · exact positive_shift a s vl plus
  · have maps (j : ZMod d) (hj : j∈exceptional a s v) : j+s∈exceptional a (-s) v := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      simp only [add_neg_cancel_right]
      intro h
      apply (mem_filter.mp hj).2
      rw [h,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    have bound := card_le_card_of_injOn (·+s) maps (add_left_injective s).injOn
    exact bound.trans (positive_shift a (-s) vl (by rw [neg_mul,minus,neg_neg]))

noncomputable def sites {d : ℕ} [NeZero d] (a : Fin 4 → (ZMod d)ˣ) (J : ℕ) :=
  (Icc 1 J).filter fun j : ℕ => discrepancy a (j:ZMod d)≠0

/-- Every common shift with short signed displacements and odd total gives
both a lower and an upper bound on the number of disagreements. -/
theorem full {d : ℕ} [NeZero d] (a : Fin 4 → (ZMod d)ˣ) (s : ZMod d) (v : Fin 4→ℕ)
    (bound : ∀ i,v i<d) (rep : ∀i,s*(a i).val=(v i:ZMod d) ∨ s*(a i).val= -(v i:ZMod d))
    (odd : Odd (∑i,v i)) :
    let S := univ.filter fun j : ZMod d => discrepancy a j≠0
    d≤2*S.card+∑i,v i ∧ 2*S.card≤d+∑i,v i := by
  classical
  let S := univ.filter fun j : ZMod d => discrepancy a j≠0
  let B := univ.biUnion fun i => exceptional (a i) s (v i)
  have size : B.card≤∑i,v i := card_biUnion_le.trans
    (sum_le_sum fun i _=>signed_shift (a i) s (bound i) (rep i))
  have toggle (j : ZMod d) (out : j∉B) : discrepancy a (j+s)=discrepancy a j+1 := by
    have one (i : Fin 4) : column (a i) (j+s)=column (a i) j+(v i:Bit) := by
      by_contra no
      exact out (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,no⟩⟩)
    have parity : ((∑i,v i:ℕ):Bit)=1 := (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.odd_iff.mp odd)
    simp only [Fin.sum_univ_four,Nat.cast_add] at parity
    simp only [discrepancy,one]
    linear_combination parity
  have cover (T : Finset (ZMod d)) (test : ∀j,j∉B → j∉T → j+s∈T) :
      d≤2*T.card+B.card := by
    have inc : univ ⊆ T ∪ T.image (·-s) ∪ B := by
      intro j _
      by_cases fail : j∈B
      · exact mem_union_right _ fail
      by_cases f : j∈T
      · exact mem_union_left _ (mem_union_left _ f)
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨j+s,test j fail f,add_sub_cancel_right ..⟩))
    have h := (card_le_card inc).trans (card_union_le ..)
    have h' := card_union_le T (T.image (·-s))
    have h'' := card_image_le (s:=T) (f:= (·-s))
    rw [card_univ,ZMod.card] at h
    omega
  have lower := cover S (by
    intro j out hj
    have z : discrepancy a j=0 := by simpa [S] using hj
    simp [S,toggle j out,z])
  have upper := cover Sᶜ (by
    intro j out hj
    have z : discrepancy a j≠0 := by simpa [S] using hj
    have one : discrepancy a j=1 := by
      rcases (ZMod.finEquiv 2).surjective (discrepancy a j) with ⟨u,hu⟩
      fin_cases u <;> first | exact (z hu.symm).elim | exact hu.symm
    simp [S,toggle j out,one,CharTwo.add_self_eq_zero])
  have total := card_add_card_compl S
  rw [ZMod.card] at total
  change _≤2*S.card+_ ∧ 2*S.card≤_+_
  omega

/-- At least J-(d+R-2)/4 of the first J sites must distinguish the two
pairs, up to integer rounding, where R is the sum of the signed magnitudes. -/
theorem prefix_bound {d J : ℕ} [NeZero d] (oddD : Odd d) (a : Fin 4 → (ZMod d)ˣ)
    (s : ZMod d) (v : Fin 4→ℕ) (bound : ∀ i,v i<d)
    (rep : ∀i,s*(a i).val=(v i:ZMod d) ∨ s*(a i).val= -(v i:ZMod d))
    (odd : Odd (∑i,v i)) (half : J≤d/2) :
    4*J+2≤d+(∑i,v i)+4*(sites a J).card := by
  let P (j : ZMod d) := discrepancy a j≠0
  have zero : ¬P 0 := by simp [P,discrepancy,column]
  have refl (j : ZMod d) : P (-j) ↔ P j := by dsimp only [P]; rw [even_word oddD]
  let low : Finset ℕ := @Finset.filter ℕ (fun j =>P (j:ZMod d))
    (fun j => Classical.propDecidable _) (Icc 1 (d/2))
  have both := OddPrefixSineSites.symmetric_count oddD P zero refl
  have eq : (univ.filter fun j : ZMod d => discrepancy a j≠0) =
      @Finset.filter (ZMod d) P (fun j => Classical.propDecidable _) univ := by
    ext x; simp only [mem_filter,P]
  have sym : (univ.filter fun j : ZMod d => discrepancy a j≠0).card=2*low.card :=
    (congrArg Finset.card eq).trans both
  have h := (full a s v bound rep odd).1
  rw [sym] at h
  have sub : low ⊆ sites a J ∪ Ioc J (d/2) := by
    intro j hj
    have info : j∈Icc 1 (d/2) ∧ P (j:ZMod d) := by simpa only [low,mem_filter] using hj
    obtain ⟨inside,diff⟩ := info
    obtain ⟨jp,jh⟩ := mem_Icc.mp inside
    by_cases small : j≤J
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨jp,small⟩,diff⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,jh⟩)
  have count := (card_le_card sub).trans (card_union_le ..)
  rw [Nat.card_Ioc] at count
  have parity := Nat.odd_iff.mp oddD
  omega

/-- A displacement sum at most one third of the width forces an actual site
in the ceiling third where the two rows differ. -/
theorem first_third {d : ℕ} [NeZero d] (oddD : Odd d) (size : 3≤d)
    (a : Fin 4 → (ZMod d)ˣ) (s : ZMod d) (v : Fin 4→ℕ)
    (bound : ∀ i,v i<d) (rep : ∀i,s*(a i).val=(v i:ZMod d) ∨ s*(a i).val= -(v i:ZMod d))
    (odd : Odd (∑i,v i)) (small : 3*(∑i,v i)≤d) :
    ∃ j : ℕ, 0<j ∧ j≤(d+2)/3 ∧ column (a 0) (j:ZMod d)+column (a 1) j≠
      column (a 2) j+column (a 3) j := by
  have h := prefix_bound (J:=(d+2)/3) oddD a s v bound rep odd (by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0<(sites a ((d+2)/3)).card)
  obtain ⟨inc,ne⟩ := mem_filter.mp hj
  refine ⟨j,(mem_Icc.mp inc).1,(mem_Icc.mp inc).2,?_⟩
  intro eq
  apply ne
  change _+_+_+_=0
  rw [eq]
  linear_combination (norm := (ring_nf; rfl))

/-- The two pairs (h, huv) and (hu, hv) have the same product. -/
noncomputable def rectangle {d : ℕ} (h u v : (ZMod d)ˣ) : Fin 4 → (ZMod d)ˣ :=
  ![h,h*(u*v),h*u,h*v]

theorem rectangle_product {d : ℕ} (h u v : (ZMod d)ˣ) :
    rectangle h u v 0*rectangle h u v 1=rectangle h u v 2*rectangle h u v 3 := by
  change h*(h*(u*v))=h*u*(h*v)
  ac_rfl

/-- Two even multiplier ratios make the total displacement (u+1)(v+1)
odd. The initial units h vary freely across the entire common dilation orbit. -/
theorem even_rectangle {d J u v : ℕ} [NeZero d] (oddD : Odd d) (h : (ZMod d)ˣ)
    (uc : u.Coprime d) (vc : v.Coprime d) (ue : Even u) (ve : Even v)
    (wide : 1<d) (small : (u+1)*(v+1)≤d) (half : J≤d/2) :
    4*J+2≤d+(u+1)*(v+1)+4*(sites (rectangle h (ZMod.unitOfCoprime u uc) (ZMod.unitOfCoprime v vc)) J).card := by
  let m : Fin 4 → ℕ := ![1,u*v,u,v]
  let a := rectangle h (ZMod.unitOfCoprime u uc) (ZMod.unitOfCoprime v vc)
  have size : (∑i,m i)=(u+1)*(v+1) := by simp [m,Fin.sum_univ_four]; ring
  have sumOdd : Odd (∑i,m i) := by
    rw [size]
    have inc {w : ℕ} (e : Even w) : Odd (w+1) := by
      obtain ⟨k,hk⟩ := e
      exact ⟨k,by omega⟩
    exact (inc ue).mul (inc ve)
  have vals : ∀i,m i<d := by
    intro i
    have uv : u*v+u+v+1≤d := by calc
      _ = (u+1)*(v+1) := by ring
      _ ≤ _ := small
    fin_cases i <;> simp [m] <;> omega
  have short (i : Fin 4) : h⁻¹.val*(a i).val=(m i:ZMod d) := by
    fin_cases i <;> simp [m,a,rectangle,Units.val_mul,←mul_assoc]
  have result := prefix_bound oddD a h⁻¹.val m vals (fun i=>Or.inl (short i)) sumOdd half
  rwa [size] at result

/-- Every dilation at width 1,009 has at least 82 disagreements among the
first 337 sites for (h,8h) and (2h,4h). -/
theorem width1009 (h : (ZMod 1009)ˣ) :
    82 ≤ (sites (rectangle h (ZMod.unitOfCoprime 2 (by decide)) (ZMod.unitOfCoprime 4 (by decide))) 337).card := by
  have bound := even_rectangle (d:=1009) (J:=337) (u:=2) (v:=4)
    (by decide) h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  omega

end PrimeFactors.OddGridOddShiftDistance
