import PrimeFactors.OddGridHarmonicExceptions
import PrimeFactors.OddGridProfileMultiplicity

/-! Competitors having a short odd relation. Fixing the first coefficient
positive removes the common sign. Four modular representatives give the
same word except on the two flat branches. -/
namespace PrimeFactors.OddThirdWordCells

open Finset OddGridHarmonics OddGridHarmonicExceptions OddPrefixShiftKernel
open private card_harmonics coeff_ne from PrimeFactors.OddGridHarmonicExceptions
open private skew twice from PrimeFactors.OddGridProfileMultiplicity
open scoped Classical

abbrev U (d : ℕ) := (ZMod d)ˣ

private theorem opposite_mode {R : ℕ} {a : ℤ} (ha : a∈harmonics R) : -a∈harmonics R := by
  obtain ⟨le,odd⟩:=mem_harmonics.mp ha
  exact mem_harmonics.mpr ⟨by omega,odd.neg⟩

/-- The two possible signs of an entire relation give the same quadratic.
Choose its first coefficient positive before counting. -/
theorem normalized_exceptions {d R : ℕ} [Fact d.Prime] (small : R<d) (od : Odd R)
    (a b : ZMod d) (an : a≠0) (bn : b≠0) :
    (exceptional R a b).card ≤ (R+1)^4 := by
  let H := harmonics R
  let pos := (range ((R+1)/2)).image (fun t : ℕ=>(2*(t:ℤ)+1))
  let T := pos ×ˢ (H ×ˢ (H ×ˢ H))
  let u (v : ℤ×ℤ×ℤ×ℤ) : ZMod d := v.2.2.1
  let v (w : ℤ×ℤ×ℤ×ℤ) : ZMod d := (w.1:ZMod d)*a+(w.2.1:ZMod d)*b
  let w (v : ℤ×ℤ×ℤ×ℤ) : ZMod d := v.2.2.2
  have covers (i : ℤ) (hi : i∈H) (ip : 0 < i) : i∈pos := by
    obtain ⟨bounds,io⟩:=mem_harmonics.mp hi
    obtain ⟨t,eq⟩:=io
    have nat : (t.toNat:ℤ)=t := Int.toNat_of_nonneg (by omega)
    refine mem_image.mpr ⟨t.toNat,mem_range.mpr (by omega),by omega⟩
  have cap := linear_family T u v w (a*b) (mul_ne_zero an bn)
    (fun z hz=>Or.inl (coeff_ne small (mem_product.mp (mem_product.mp (mem_product.mp hz).2).2).1))
    (exceptional R a b) (by
      intro c hc
      obtain ⟨cn,h⟩ := (mem_filter.mp hc).2
      refine ⟨cn,?_⟩
      unfold NoRelation at h; push_neg at h
      obtain ⟨i,j,k,m,hi,hj,hk,hm,eq⟩:=h
      by_cases ip : 0 < i
      · refine ⟨(i,j,k,m),mem_product.mpr ⟨covers i hi ip,mem_product.mpr ⟨hj,mem_product.mpr ⟨hk,hm⟩⟩⟩,?_⟩
        dsimp only [u,v,w]; linear_combination eq
      · have ine : i≠0 := by intro z; subst i; simpa using (mem_harmonics.mp hi).2
        refine ⟨(-i,-j,-k,-m),mem_product.mpr ⟨covers _ (opposite_mode hi) (by omega),
          mem_product.mpr ⟨opposite_mode hj,mem_product.mpr ⟨opposite_mode hk,opposite_mode hm⟩⟩⟩,?_⟩
        dsimp only [u,v,w]; push_cast; linear_combination -eq)
  have pp : pos.card≤(R+1)/2 := card_image_le.trans_eq (card_range _)
  have hp := card_harmonics od
  have even : 2*((R+1)/2)=R+1 := by obtain ⟨t,h⟩:=od; omega
  calc _ ≤ _ := cap
       _ = (2*pos.card)*H.card^3 := by simp only [T,card_product]; ring
       _ ≤ (2*((R+1)/2))*(R+1)^3 := by gcongr
       _ = _ := by rw [even]; ring

noncomputable def row {d : ℕ} (n a : U d) (j : ℕ) : Bit := column a j+column (n/a) j

/-- Every nonflat word in an orbit-closed population has four different
first endings. The diagonal and opposite pairs generate at most two words. -/
theorem words {d : ℕ} [Fact d.Prime] (od : Odd d) (wide : 2<d) (n : U d) (C : Finset (U d))
    (closed : ∀a∈C,∀x,row n a=row n x → x∈C) :
    (C.image (row n)).card ≤ C.card/4+2 := by
  classical
  let W := C.image (row n)
  let flat₀ : ℕ→Bit := fun _=>0
  let flat₁ : ℕ→Bit := fun j=>if (j:ZMod d)=0 then 0 else 1
  let T := W \ {flat₀,flat₁}
  have flat (a : U d) : (n/a=a → row n a=flat₀) ∧ (n/a= -a → row n a=flat₁) := by
    constructor
    · intro h; funext j; simp only [row,h,flat₀,CharTwo.add_self_eq_zero]
    · intro h; funext j; simpa only [row,h,flat₁] using skew od a (j:ZMod d)
  have each (f : ℕ→Bit) (hf : f∈T) : 4≤(C.filter (fun a=>row n a=f)).card := by
    obtain ⟨inside,nonflat⟩ := mem_sdiff.mp hf
    obtain ⟨a,ha,rfl⟩:=mem_image.mp inside
    let b:=n/a
    have ba : b≠a := fun h=>nonflat (by simp [(flat a).1 h])
    have ban : b≠ -a := fun h=>nonflat (by simp [(flat a).2 h])
    have ab : a≠ -b := by intro h; apply ban; rw [h,neg_neg]
    have size := OddGridProfileMultiplicity.ordinary_count (by omega : 1<d) od a b ba.symm ab
    have sub : OddGridProfileMultiplicity.candidates a b ⊆ C.filter (fun x=>row n x=row n a) := by
      intro x hx
      have eq := (mem_filter.mp hx).2
      have prod : a*b=n := by dsimp [b]; simp
      rw [prod] at eq
      have same : row n a=row n x := funext (fun j=>congrFun eq (j:ZMod d))
      exact mem_filter.mpr ⟨closed a ha x same,same.symm⟩
    rw [←size]; exact card_le_card sub
  have sum := sum_le_sum (s:=T) each
  rw [sum_const,Nat.nsmul_eq_mul,sum_card_fiberwise_eq_card_filter C T (row n)] at sum
  have cap := sum.trans (card_filter_le ..)
  have decomp : W⊆T∪{flat₀,flat₁} := by
    intro f hf
    by_cases h : f∈({flat₀,flat₁}:Finset (ℕ→Bit))
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hf,h⟩)
  have total := (card_le_card decomp).trans (card_union_le ..)
  have two : ({flat₀,flat₁}:Finset (ℕ→Bit)).card≤2 := card_insert_le .. |>.trans (by simp)
  change W.card≤_
  omega

end PrimeFactors.OddThirdWordCells
