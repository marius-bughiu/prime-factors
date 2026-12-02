import PrimeFactors.ThirdGridFlatProfiles

/-! # A shared individual floor vector settles a product-matched first-third comparison -/

namespace PrimeFactors.OddPrefixThirdSharedFloors

open OddPrefixShiftKernel
open private PrimeFactors.ThirdGridFlatProfiles.step PrimeFactors.ThirdGridFlatProfiles.decompose
  from PrimeFactors.ThirdGridFlatProfiles

abbrev U (d : ℕ) := (ZMod d)ˣ

/-- Two individual slopes occupy the same interval cut by all rational
breakpoints through denominator K, with the floor convention at endpoints. -/
def Shared {d : ℕ} (K : ℕ) (a c : U d) :=
  ∀j≤K, j*a.val.val/d=j*c.val.val/d

/-- If one coordinate pair shares its floors, observation equality transfers
the full integer floors to the other pair, at any positive horizon. -/
theorem transfer {d K : ℕ} [NeZero d] (odd : Odd d) (kp : 0<K)
    (a b c e : U d) (same : ∀j : ℕ, 0<j → j≤K →
      column a (j:ZMod d)+column b (j:ZMod d)=column c (j:ZMod d)+column e (j:ZMod d))
    (ac : Shared K a c) : Shared K b e := by
  have values : (a.val.val:Bit)+b.val.val=c.val.val+e.val.val:=by
    simpa [column] using same 1 (by decide) kp
  intro j hj
  induction j with
  | zero=>simp
  | succ j ih=>
    have prev:=ih (by omega)
    have counted : (((j+1)*b.val.val/d:ℕ):Bit)=(((j+1)*e.val.val/d:ℕ):Bit):=by
      linear_combination PrimeFactors.ThirdGridFlatProfiles.decompose odd a (j+1) +
        PrimeFactors.ThirdGridFlatProfiles.decompose odd b (j+1) -
        PrimeFactors.ThirdGridFlatProfiles.decompose odd c (j+1) -
        PrimeFactors.ThirdGridFlatProfiles.decompose odd e (j+1) -
        same (j+1) (by omega) hj - congrArg (Nat.cast : ℕ→Bit) (ac (j+1) hj) +
        ((j+1:ℕ):Bit)*values
    have parity : ((j+1)*b.val.val/d)%2=((j+1)*e.val.val/d)%2:=(ZMod.natCast_eq_natCast_iff ..).mp counted
    have l:=PrimeFactors.ThirdGridFlatProfiles.step b.val.val_lt j
    have r:=PrimeFactors.ThirdGridFlatProfiles.step e.val.val_lt j
    omega

private theorem close {d : ℕ} [NeZero d] (size : 1<d) (a c : U d)
    (ac : Shared (ThirdGridFlatProfiles.cutoff d) a c) :
    a.val=c.val ∨ a.val=c.val+1 ∨ c.val=a.val+1 := by
  have noGap {u v : U d} (floors : Shared (ThirdGridFlatProfiles.cutoff d) u v) :
      u.val.val+2>v.val.val:=by
    by_contra! h
    have cp:=ZMod.val_coe_unit_coprime u
    have pos : 0<u.val.val:=by
      by_contra! z
      rw [show u.val.val=0 by omega,Nat.coprime_zero_left] at cp
      omega
    obtain ⟨j,k,_,jk,lo,hi⟩:=ThirdGridFlatProfiles.between pos h v.val.val_lt cp
    have l:=(Nat.div_lt_iff_lt_mul (by omega : 0<d)).mpr lo
    have r:=(Nat.le_div_iff_mul_le (by omega : 0<d)).mpr hi
    have eq:=floors j jk
    omega
  have l:=noGap ac
  have r:=noGap (u:=c) (v:=a) (fun j jk=>(ac j jk).symm)
  rcases (show a.val.val=c.val.val ∨ a.val.val=c.val.val+1 ∨ c.val.val=a.val.val+1 by omega) with eq|eq|eq
  · exact Or.inl (ZMod.val_injective d eq)
  · exact Or.inr (Or.inl (by simpa using congrArg (Nat.cast : ℕ→ZMod d) eq))
  · exact Or.inr (Or.inr (by simpa using congrArg (Nat.cast : ℕ→ZMod d) eq))

private theorem nearby_pairs {d : ℕ} [Fact d.Prime] (a b c e : U d) (prod : a*b=c*e)
    (ac : a.val=c.val ∨ a.val=c.val+1 ∨ c.val=a.val+1)
    (be : b.val=e.val ∨ b.val=e.val+1 ∨ e.val=b.val+1) : Equivalent a b c e := by
  have p := congrArg Units.val prod
  simp only [Units.val_mul] at p
  rcases ac with eq|up|down
  · have sameOther:=mul_left_cancel₀ c.ne_zero (eq ▸ p)
    exact Or.inl ⟨Units.ext eq,Units.ext sameOther⟩
  · rcases be with eq|up'|down'
    · have sameOther:=mul_right_cancel₀ e.ne_zero (eq ▸ p)
      exact Or.inl ⟨Units.ext sameOther,Units.ext eq⟩
    · rw [up,up'] at p
      refine Or.inr (Or.inr (Or.inr ⟨Units.ext ?_,Units.ext ?_⟩)) <;>
        simp only [Units.val_neg,up,up'] <;> linear_combination p
    · rw [up,down'] at p
      refine Or.inr (Or.inl ⟨Units.ext ?_,Units.ext ?_⟩) <;>
        (try simp only [up,down']) <;> first | linear_combination p | linear_combination -p
  · rcases be with eq|up'|down'
    · have sameOther:=mul_right_cancel₀ e.ne_zero (eq ▸ p)
      exact Or.inl ⟨Units.ext sameOther,Units.ext eq⟩
    · rw [down,up'] at p
      refine Or.inr (Or.inl ⟨Units.ext ?_,Units.ext ?_⟩) <;>
        (try simp only [down,up']) <;> first | linear_combination p | linear_combination -p
    · rw [down,down'] at p
      refine Or.inr (Or.inr (Or.inr ⟨Units.ext ?_,Units.ext ?_⟩)) <;>
        simp only [Units.val_neg,down,down'] <;> linear_combination -p

/-- The ceiling first-third comparison is conclusive whenever one pair of
coordinate slopes has identical floor counts. Both words may be nonconstant. -/
theorem identify {d : ℕ} [prime : Fact d.Prime] (odd : Odd d)
    (a b c e : U d) (prod : a*b=c*e)
    (same : ∀j : ℕ, 0<j → j≤ThirdGridFlatProfiles.cutoff d →
      column a (j:ZMod d)+column b (j:ZMod d)=column c (j:ZMod d)+column e (j:ZMod d))
    (ac : Shared (ThirdGridFlatProfiles.cutoff d) a c) : Equivalent a b c e := by
  have size:=prime.out.one_lt
  have kp : 0<ThirdGridFlatProfiles.cutoff d:=by dsimp [ThirdGridFlatProfiles.cutoff]; omega
  exact nearby_pairs a b c e prod (close size a c ac) (close size b e (transfer odd kp a b c e same ac))

/-- In particular, two candidate pairs which each have a positive ending at
most two are distinguished by the ceiling-third word up to swap/common sign. -/
theorem small_endings {d : ℕ} [Fact d.Prime] (odd : Odd d) (large : 6<d)
    (a b c e : U d) (prod : a*b=c*e)
    (same : ∀j : ℕ, 0<j → j≤ThirdGridFlatProfiles.cutoff d →
      column a (j:ZMod d)+column b (j:ZMod d)=column c (j:ZMod d)+column e (j:ZMod d))
    (smallA : a.val.val≤2) (smallC : c.val.val≤2) : Equivalent a b c e := by
  apply identify odd a b c e prod same
  intro j jk
  have two : j*2<d:=by dsimp [ThirdGridFlatProfiles.cutoff] at jk; omega
  rw [Nat.div_eq_of_lt ((Nat.mul_le_mul_left j smallA).trans_lt two),
    Nat.div_eq_of_lt ((Nat.mul_le_mul_left j smallC).trans_lt two)]

end PrimeFactors.OddPrefixThirdSharedFloors
