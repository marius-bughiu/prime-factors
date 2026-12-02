import PrimeFactors.OddGridRankOneCoefficientBound
import PrimeFactors.OddGridAbsoluteSineMean
import PrimeFactors.OddGridSignedRelationThird

/-! # First-third separation in the presence of a short odd relation

All odd resonances through degree 25 may lie on one integer line. If each
coordinate of the line is nonzero and one has magnitude at least three,
the actual parity profiles differ already in the initial third. -/
namespace PrimeFactors.OddGridRankOneThird

open Finset OddGridRankOneCoefficientBound OddGridDegreeTwentyFive
open OddGridPolynomialCertificate OddPrefixSineWave OddPrefixShiftKernel

/-- A lower bound for the number of differing positive half-grid sites. -/
theorem distance {d : ℕ} [Fact d.Prime] (odd : Odd d) (wide : 50<d)
    (a b c e : (ZMod d)ˣ) (A : Fin 4→ℤ) (nz : ∀ i,A i≠0)
    (large : ∃ i,3≤(A i).natAbs) (line : OnLine ![a.val,b.val,c.val,e.val] A) :
    66727*d+300000<400000*OddGridNearHalf.distance a b c e := by
  have smoothed := rank_one _ A nz large line
  have upper : (∑t : ZMod d,poly (sine (t*a.val))*poly (sine (t*b.val))*
      poly (sine (t*c.val))*poly (sine (t*e.val)))<(10273:ℝ)/100000*d := by
    simpa [Fin.prod_univ_succ,mul_assoc] using (abs_lt.mp smoothed).2
  have err := (le_abs_self _).trans (OddGridAbsoluteSineMean.finite_error odd wide a b c e)
  have h : 66727*(d:ℝ)+300000<400000*(OddGridNearHalf.distance a b c e:ℝ) := by
    linarith only [upper,err]
  exact_mod_cast h

/-- Quantitative first-third separation, including when several short
relations survive on the same line. -/
theorem many_third {d : ℕ} [Fact d.Prime] (odd : Odd d) (wide : 50<d)
    (a b c e : (ZMod d)ˣ) (A : Fin 4→ℤ) (nz : ∀ i,A i≠0)
    (large : ∃ i,3≤(A i).natAbs) (line : OnLine ![a.val,b.val,c.val,e.val] A) :
    181*d < 1200000*(sites a b c e ((d+2)/3)).card := by
  have lower := distance odd wide a b c e A nz large line
  have cap := suffix_cap (J:=(d+2)/3) a b c e
  omega

open OddGridRankOneSpectrum OddGridResonantCoefficientSum

/-- For inequivalent equal-product rows, every line of short resonances
suffices, including an empty resonance set and all-sign lines. -/
theorem first_third {d : ℕ} [Fact d.Prime] (odd : Odd d) (wide : 50<d)
    (a b c e : (ZMod d)ˣ) (product : a.val*b.val=c.val*e.val)
    (different : ¬Equivalent a.val b.val c.val e.val) (A : Fin 4→ℤ)
    (line : OnLine ![a.val,b.val,c.val,e.val] A) :
    ∃ j : ℕ, 0<j ∧ j≤(d+2)/3 ∧ column a (j:ZMod d)+column b j≠column c j+column e j := by
  let row : Fin 4→ZMod d := ![a.val,b.val,c.val,e.val]
  have quantitative (V : Fin 4→ℤ) (nz : ∀ i,V i≠0) (large : ∃ i,3≤(V i).natAbs)
      (cover : OnLine row V) := many_third odd wide a b c e V nz large cover
  suffices (181*d < 1200000*(sites a b c e ((d+2)/3)).card) ∨
      OddGridSignedRelation.Relation a.val b.val c.val e.val by
    rcases this with n|rel
    · obtain ⟨j,hj⟩:=card_pos.mp (by omega : 0<(sites a b c e ((d+2)/3)).card)
      obtain ⟨inside,ne⟩:=mem_filter.mp hj
      exact ⟨j,(mem_Icc.mp inside).1,(mem_Icc.mp inside).2,ne⟩
    · exact (OddGridSignedRelationThird.separation odd a b c e product different rel).2
  by_cases inhabited : (resonances row).Nonempty
  · obtain ⟨f,hf⟩:=inhabited
    obtain ⟨t,eq⟩:=line f hf
    have oddA (i) : Odd (A i) := (Int.odd_mul.mp ((eq i) ▸ index_odd (f i))).2
    have nz (i) : A i≠0 := by obtain ⟨z,h⟩:=oddA i; omega
    by_cases large : ∃ i,3≤(A i).natAbs
    · exact Or.inl (quantitative A nz large line)
    right
    have signs (i) : A i=1 ∨ A i= -1 := by
      have small : (A i).natAbs<3 := lt_of_not_ge (fun h=>large ⟨i,h⟩)
      obtain ⟨z,hz⟩:=oddA i; omega
    have factor : (t:ZMod d)≠0 := by
      intro z
      have cast : (index (f 0):ZMod d)=0 := by rw [eq,Int.cast_mul,z,zero_mul]
      have dvd := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp cast)
      rw [index_abs,Int.natAbs_natCast] at dvd
      have high := Nat.le_of_dvd (by omega) dvd
      have low := (f 0).2.isLt
      omega
    have van : ∑ i,(index (f i):ZMod d)*row i=0 := (mem_filter.mp hf).2
    have strip : ∑ i,(A i:ZMod d)*row i=0 := by
      apply (mul_eq_zero.mp (show (t:ZMod d)*(∑ i,(A i:ZMod d)*row i)=0 by
        simpa only [mul_sum,eq,Int.cast_mul,mul_assoc] using van)).resolve_left factor
    let pos (i : Fin 4) := decide (A i=1)
    have match_sign (i) : OddGridSignedRelation.signed (pos i) (row i)=(A i:ZMod d)*row i := by
      rcases signs i with h|h <;> simp [OddGridSignedRelation.signed,pos,h]
    refine ⟨pos 0,pos 1,pos 2,pos 3,?_⟩
    change OddGridSignedRelation.signed (pos 0) (row 0)+OddGridSignedRelation.signed (pos 1) (row 1)+
      OddGridSignedRelation.signed (pos 2) (row 2)+OddGridSignedRelation.signed (pos 3) (row 3)=0
    simp only [match_sign]
    simpa [Fin.sum_univ_succ,add_assoc] using strip
  · exact Or.inl (quantitative (fun _=>3) (by decide) ⟨0,by decide⟩ (fun f hf=>False.elim (inhabited ⟨f,hf⟩)))

end PrimeFactors.OddGridRankOneThird
