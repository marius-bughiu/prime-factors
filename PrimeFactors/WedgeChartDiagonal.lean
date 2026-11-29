import PrimeFactors.DivisorPrefixModFour

/-! # A strict disk diagonal counted by positive gaps

Above the radius, every allowed gap is shorter than the diagonal label. Matching
parity therefore recovers positive integer coordinates without a second cutoff.
-/

namespace PrimeFactors.WedgeChartDiagonal

open Finset DivisorPrefixModFour
open private PrimeFactors.DivisorPrefixModFour.mem_wedge from PrimeFactors.DivisorPrefixModFour

private noncomputable def gaps (c t : ℕ) := (Ioc 0 t).filter fun g => g%2=c%2

private theorem in_gaps {c t g : ℕ} : g∈gaps c t ↔ 0<g ∧ g≤t ∧ g%2=c%2 := by
  simp [gaps,and_assoc]

private theorem gaps_card (c t : ℕ) : (gaps c t).card=(t+c%2)/2 := by
  let count := (t+c%2)/2
  let gap (i : ℕ) := 2*(i+1)-c%2
  have enumerated : gaps c t=(range count).image gap := by
    ext g
    simp only [in_gaps,mem_image,mem_range]
    constructor
    · rintro ⟨pos,cap,par⟩
      refine ⟨(g-1)/2,?_,?_⟩ <;> dsimp only [count,gap] <;> omega
    · rintro ⟨i,hi,rfl⟩
      dsimp only [gap,count] at *
      omega
  have inject : Function.Injective gap := by intro i j eq; dsimp only [gap] at eq; omega
  rw [enumerated,card_image_of_injective _ inject,card_range]

private theorem norm {a b : ℕ} (ab : a≤b) :
    (a+b)^2+(b-a)^2=2*(a^2+b^2) := by
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le ab
  rw [Nat.add_sub_cancel_left]
  ring

/-- On an upper diagonal c, one integer square root bounds the positive
gaps g=b−a. The parity of c selects the odd or even gaps. -/
theorem diagonal_count {D c : ℕ} (above : D.sqrt < c) (below : c ≤ (2*D).sqrt) :
    ((DivisorPrefixModFour.wedge D).filter (fun z => z.1+z.2=c)).card =
      ((2*D-c^2).sqrt + c%2)/2 := by
  let t := (2*D-c^2).sqrt
  have cap := Nat.le_sqrt'.mp below
  have big := Nat.sqrt_lt'.mp above
  have short : t<c := Nat.sqrt_lt'.mpr (by omega)
  have rest := Nat.sub_add_cancel cap
  let pair (g : ℕ) := ((c-g)/2,(c+g)/2)
  have eq : ((wedge D).filter (fun z => z.1+z.2=c))=(gaps c t).image pair := by
    ext ⟨a,b⟩
    simp only [mem_filter,PrimeFactors.DivisorPrefixModFour.mem_wedge,mem_image,in_gaps]
    constructor
    · rintro ⟨⟨pa,ab,within⟩,sum⟩
      have id := norm ab.le
      rw [sum] at id
      refine ⟨b-a,⟨by omega,Nat.le_sqrt'.mpr (by omega),by omega⟩,?_⟩
      apply Prod.ext <;> dsimp only [pair] <;> omega
    · rintro ⟨g,⟨pos,limit,par⟩,coords⟩
      have eqs := Prod.mk.inj coords
      change (c-g)/2=a ∧ (c+g)/2=b at eqs
      have ab : a<b := by omega
      have sum : a+b=c := by omega
      have delta : b-a=g := by omega
      have id := norm ab.le
      have good := Nat.le_sqrt'.mp limit
      rw [sum,delta] at id
      exact ⟨⟨by omega,ab,by omega⟩,sum⟩
  have inject : Set.InjOn pair (gaps c t) := by
    intro x hx y hy same
    have ex := in_gaps.mp hx
    have ey := in_gaps.mp hy
    have p := congrArg Prod.snd same
    change (c+x)/2=(c+y)/2 at p
    omega
  rw [eq,card_image_of_injOn inject,gaps_card]

end PrimeFactors.WedgeChartDiagonal
