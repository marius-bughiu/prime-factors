import PrimeFactors.GaussianTraceRecovery
import PrimeFactors.DivisorPrefixModFour

/-! # Exactly two strict representations at a product of distinct split primes

The two Gaussian products, with and without conjugating the second factor,
exhaust the signed representations up to permutation. An invariant separating
them avoids assuming the Jacobi counting formula.
-/

namespace PrimeFactors.GaussianSemiprimeShell

open Finset GaussianTraceRecovery DivisorPrefixModFour
open private PrimeFactors.DivisorPrefixModFour.mem_wedge from PrimeFactors.DivisorPrefixModFour
open private PrimeFactors.GaussianTraceRecovery.phases PrimeFactors.GaussianTraceRecovery.conjugates from PrimeFactors.GaussianTraceRecovery

private def sortPair (x y : ℕ) : ℕ×ℕ := (min x y,max x y)
private def canon (z : GaussianInt) := sortPair z.re.natAbs z.im.natAbs

private theorem swap (x y : ℕ) : sortPair x y=sortPair y x := by
  simp only [sortPair,min_comm x y,max_comm x y]

private theorem orbit {w z : GaussianInt} (mem : w∈orientations z) : canon w=canon z := by
  obtain ⟨v,hv,h⟩ := mem_biUnion.mp mem
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  simp only [PrimeFactors.GaussianTraceRecovery.conjugates,mem_insert,mem_singleton] at hv
  simp only [PrimeFactors.GaussianTraceRecovery.phases,mem_insert,mem_singleton] at hu
  rcases hv with rfl|rfl <;> rcases hu with rfl|rfl|rfl|rfl <;>
    simp [canon,Zsqrtd.mul_re,Zsqrtd.mul_im,Zsqrtd.star_re,Zsqrtd.star_im,swap]

private theorem norm_coords (z : GaussianInt) :
    z.re^2+z.im^2=z.norm := by
  simp only [Zsqrtd.norm]; ring

private theorem canonical_norm (z : GaussianInt) {n : ℕ} (h : z.norm=n) :
    (canon z).1^2+(canon z).2^2=n := by
  have norm : z.re.natAbs^2+z.im.natAbs^2=n := by
    exact_mod_cast (show ((z.re.natAbs:ℤ)^2+(z.im.natAbs:ℤ)^2)=(n:ℤ) by
      simpa only [Int.natCast_natAbs,sq_abs] using (norm_coords z).trans h)
  rcases le_total z.re.natAbs z.im.natAbs with le|le
  · simpa only [canon,sortPair,min_eq_left le,max_eq_right le] using norm
  · simpa only [canon,sortPair,min_eq_right le,max_eq_left le,add_comm] using norm

private theorem strict {x y n : ℕ} (ord : x≤y) (eq : x^2+y^2=n) (sf : Squarefree n)
    (big : 1<n) (odd : n%2=1) : 0<x ∧ x<y := by
  constructor
  · by_contra! h
    have eq' : n=y^2 := by simpa [show x=0 by omega] using eq.symm
    have one := Nat.isUnit_iff.mp (sf y (by rw [eq',pow_two]))
    simp [one] at eq'
    omega
  · by_contra! h
    have same : x=y := by omega
    rw [same] at eq
    omega

private theorem canonical_strict (z : GaussianInt) {n : ℕ} (hn : z.norm=n) (sf : Squarefree n)
    (big : 1<n) (odd : n%2=1) : 0<(canon z).1 ∧ (canon z).1<(canon z).2 := by
  exact strict (min_le_max ..) (canonical_norm z hn) sf big odd

private def signature (s : ℕ×ℕ) : ℤ := ((s.1:ℤ)^2-(s.2:ℤ)^2)^2

private theorem signature_eq (z : GaussianInt) : signature (canon z)=(z.re^2-z.im^2)^2 := by
  rcases le_total z.re.natAbs z.im.natAbs with le|le
  all_goals
    simp only [signature,canon,sortPair,min_eq_left le,max_eq_right le,min_eq_right le,max_eq_left le,
      Int.natCast_natAbs,sq_abs]
    <;> ring

private def asGaussian (a b : ℕ) : GaussianInt := ⟨a,b⟩

private theorem gaussian_norm {a b p : ℕ} (eq : a^2+b^2=p) : (asGaussian a b).norm=p := by
  rw [←norm_coords]
  change (a:ℤ)^2+b^2=p
  exact_mod_cast eq

private theorem distinct {a b c d : ℕ} (ap : 0<a) (ab : a<b) (cp : 0<c) (cd : c<d) :
    canon (asGaussian a b * asGaussian c d) ≠ canon (asGaussian a b * star (asGaussian c d)) := by
  intro same
  have eq := congrArg signature same
  simp only [signature_eq,Zsqrtd.mul_re,Zsqrtd.mul_im,Zsqrtd.star_re,Zsqrtd.star_im,asGaussian] at eq
  have diff : (16:ℤ)*a*b*c*d*((b:ℤ)^2-a^2)*((d:ℤ)^2-c^2)=0 := by
    linear_combination -eq
  have h₁ : (a:ℤ)^2<b^2 := by exact_mod_cast Nat.pow_lt_pow_left ab (by decide : 2≠0)
  have h₂ : (c:ℤ)^2<d^2 := by exact_mod_cast Nat.pow_lt_pow_left cd (by decide : 2≠0)
  have p₁ : (0:ℤ)<a := by exact_mod_cast ap
  have p₂ : (0:ℤ)<b := by exact_mod_cast ap.trans ab
  have p₃ : (0:ℤ)<c := by exact_mod_cast cp
  have p₄ : (0:ℤ)<d := by exact_mod_cast cp.trans cd
  have pos : 0<(16:ℤ)*a*b*c*d*((b:ℤ)^2-a^2)*((d:ℤ)^2-c^2) :=
    mul_pos (mul_pos (by positivity) (sub_pos.mpr h₁)) (sub_pos.mpr h₂)
  omega

private theorem prime_coords {p : ℕ} (hp : p.Prime) (split : p%4=1) :
    ∃ a b : ℕ, 0<a ∧ a<b ∧ a^2+b^2=p := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,e⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
  let z := asGaussian x y
  have n : z.norm=p := gaussian_norm e
  obtain ⟨pos,lt⟩ := canonical_strict z n hp.squarefree hp.one_lt (by omega)
  exact ⟨_,_,pos,lt,canonical_norm z n⟩

/-- Exactly two points enter the strict sector. This only assumes the primality,
distinctness and split residue of the two primes. -/
theorem jump_two {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (sp : p%4=1) (sq : q%4=1) :
    (wedge (p*q)).card-(wedge (p*q-1)).card=2 := by
  obtain ⟨a,b,ap,ab,pn⟩ := prime_coords pp sp
  obtain ⟨c,d,cp,cd,qn⟩ := prime_coords qp sq
  let A := asGaussian a b
  let C := asGaussian c d
  have pa : A.norm=p := gaussian_norm pn
  have qc : C.norm=q := gaussian_norm qn
  have n₁ : (A*C).norm=(p*q:ℕ) := by rw [Zsqrtd.norm_mul,pa,qc,Nat.cast_mul]
  have n₂ : (A*star C).norm=(p*q:ℕ) := by rw [Zsqrtd.norm_mul,Zsqrtd.norm_conj,pa,qc,Nat.cast_mul]
  have big : 1<p*q := pp.one_lt.trans_le (Nat.le_mul_of_pos_right p qp.pos)
  have sf := (Nat.squarefree_mul ((Nat.coprime_primes pp qp).mpr ne)).mpr ⟨pp.squarefree,qp.squarefree⟩
  have odd : (p*q)%2=1 := by
    rw [Nat.mul_mod,show p%2=1 by omega,show q%2=1 by omega]
  have enters (z : GaussianInt) (n : z.norm=(p*q:ℕ)) : canon z∈wedge (p*q) \ wedge (p*q-1) := by
    obtain ⟨pos,lt⟩ := canonical_strict z n sf big odd
    have h := canonical_norm z n
    change ((canon z).1,(canon z).2)∈_
    simp only [mem_sdiff,PrimeFactors.DivisorPrefixModFour.mem_wedge]
    exact ⟨⟨pos,lt,h.le⟩,fun old => by omega⟩
  have shape : wedge (p*q) \ wedge (p*q-1)={canon (A*C),canon (A*star C)} := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨new,old⟩ := mem_sdiff.mp h
      obtain ⟨pos,lt,disk⟩ := PrimeFactors.DivisorPrefixModFour.mem_wedge.mp new
      have eq : x^2+y^2=p*q := by
        by_contra! bad
        exact old (PrimeFactors.DivisorPrefixModFour.mem_wedge.mpr ⟨pos,lt,by omega⟩)
      let z := asGaussian x y
      have n : z.norm=(p*q:ℕ) := gaussian_norm eq
      rw [Nat.cast_mul] at n
      have fixed : canon z=(x,y) := by simp [canon,z,asGaussian,sortPair,min_eq_left lt.le,max_eq_right lt.le]
      obtain ⟨v,mem,forms⟩ := orient_product pp qp pa qc n
      have cv := (orbit mem).trans fixed
      simp only [mem_insert,mem_singleton]
      rcases forms with rfl|rfl <;> first | exact Or.inl cv.symm | exact Or.inr cv.symm
    · intro h
      simp only [mem_insert,mem_singleton] at h
      rcases h with eq|eq
      · exact eq ▸ enters _ n₁
      · exact eq ▸ enters _ n₂
  have sub : wedge (p*q-1)⊆wedge (p*q) := by
    rintro ⟨x,y⟩ h
    obtain ⟨pos,lt,disk⟩ := PrimeFactors.DivisorPrefixModFour.mem_wedge.mp h
    exact PrimeFactors.DivisorPrefixModFour.mem_wedge.mpr ⟨pos,lt,by omega⟩
  rw [←card_sdiff sub,shape,card_pair (distinct ap ab cp cd)]

end PrimeFactors.GaussianSemiprimeShell
