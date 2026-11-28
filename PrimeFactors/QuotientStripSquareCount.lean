import PrimeFactors.Isolation
import Mathlib.Tactic

/-! # How many of the small discriminants can actually be squares?

A square splits a multiple of pq into two nearby integers. Each integer is
too small to contain both prime factors. If one entry is a·p, there is at
most one compatible multiple b·q within the required distance. This counts
distinct square values, allowing repetitions across directions and blocks.
-/

namespace PrimeFactors.QuotientStripSquareCount

open Finset
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

private theorem split_pair {p q x y m : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (pos : 0<x ∧ 0<y) (small : x<p*q ∧ y<p*q) (prod : x*y=m*(p*q)) :
    (p∣x ∧ q∣y) ∨ (p∣y ∧ q∣x) := by
  have cp := (Nat.coprime_primes hp hq).mpr ne
  have pn : p∣x*y := prod ▸ dvd_mul_of_dvd_right (dvd_mul_right p q) m
  have qn : q∣x*y := prod ▸ dvd_mul_of_dvd_right (dvd_mul_left q p) m
  rcases hp.dvd_mul.mp pn with px|py <;> rcases hq.dvd_mul.mp qn with qx|qy
  · exact False.elim ((not_le_of_gt small.1) (Nat.le_of_dvd pos.1 (cp.mul_dvd_of_dvd_of_dvd px qx)))
  · exact Or.inl ⟨px,qy⟩
  · exact Or.inr ⟨py,qx⟩
  · exact False.elim ((not_le_of_gt small.2) (Nat.le_of_dvd pos.2 (cp.mul_dvd_of_dvd_of_dvd py qy)))

private theorem coordinates {p q m : ℕ} {D z : ℤ} (hp : p.Prime) (hq : q.Prime)
    (ne : p≠q) (pl : 2^1023≤p) (ql : 2^1023≤q) (wp : 0<m)
    (zp : 0<z) (zs : z<2^1356) (ds : D<2^1374)
    (eqn : D=z^2-4*(m:ℤ)*((p*q:ℕ):ℤ)) (square : IsSquare D) :
    ∃ a : ℕ, a < 2^333 ∧ ∃ b : ℕ, D=((a:ℤ)*p-b*q)^2 ∧ |(a:ℤ)*p-b*q|<2^687 := by
  let s := z.toNat
  have sc : (s:ℤ)=z := Int.toNat_of_nonneg zp.le
  obtain ⟨d,hd⟩ := square
  let g := d.natAbs
  have ee : s^2=4*(m*(p*q))+g^2 := by
    have absSq : (g:ℤ)^2=d^2 := by simp [g,Int.natCast_natAbs]
    exact_mod_cast (show (s:ℤ)^2=4*((m:ℤ)*(p*q))+(g:ℤ)^2 by
      rw [sc,absSq]; push_cast at eqn; nlinarith only [hd,eqn])
  have le : g≤s := Nat.mul_self_le_mul_self_iff.mp (by simpa only [←pow_two] using (show g^2≤s^2 by omega))
  have parity : Even s ↔ Even g := calc
    Even s ↔ Even (s^2) := (Nat.even_pow' (by decide)).symm
    _ ↔ Even g := by rw [ee]; simp [Nat.even_add,Nat.even_mul,Nat.even_pow,show Even (4:ℕ) from ⟨2,rfl⟩]
  obtain ⟨x,y,_,prod,sum⟩ := (exists_ordered_pair_iff_square_gap (m*(p*q)) s).mpr
    ⟨g,ee,le,(Nat.even_sub le).mpr parity⟩
  have xypos : 0<x*y := prod ▸ Nat.mul_pos wp (Nat.mul_pos hp.pos hq.pos)
  have pos : 0<x ∧ 0<y := ⟨Nat.pos_of_mul_pos_right xypos,Nat.pos_of_mul_pos_left xypos⟩
  have cap : s<2^1356 := by exact_mod_cast sc.trans_lt zs
  have pqlo := Nat.mul_le_mul pl ql
  have sm : x<p*q ∧ y<p*q := by omega
  have give (X Y : ℕ) (mulXY : X*Y=m*(p*q)) (addXY : X+Y=s)
      (partP : p∣X) (partQ : q∣Y) : ∃ a : ℕ, a < 2^333 ∧ ∃ b : ℕ,
        D=((a:ℤ)*p-b*q)^2 ∧ |(a:ℤ)*p-b*q|<2^687 := by
    obtain ⟨a,rfl⟩ := partP
    obtain ⟨b,rfl⟩ := partQ
    have bound : a<2^333 := by
      apply lt_of_not_ge
      intro large
      have h := Nat.mul_le_mul pl large
      omega
    have Z : (p:ℤ)*a+q*b=z := by exact_mod_cast (show ((p*a+q*b:ℕ):ℤ)=z by rw [addXY,sc])
    have mulZ : ((p:ℤ)*a)*(q*b)=m*(p*q) := by exact_mod_cast mulXY
    have delta : D=((a:ℤ)*p-b*q)^2 := by
      rw [eqn,← Z]; push_cast; linear_combination 4*mulZ
    have h : ((a:ℤ)*p-b*q)^2 < ((2:ℤ)^687)^2 := by
      rw [←delta]; exact ds
    refine ⟨a,bound,b,delta,?_⟩
    simpa only [abs_of_pos (by positivity : (0:ℤ)<2^687)] using (sq_lt_sq.mp h)
  rcases split_pair hp hq ne pos sm prod with ⟨px,qy⟩|⟨py,qx⟩
  · exact give x y prod sum px qy
  · exact give y x ((Nat.mul_comm y x).trans prod) ((Nat.add_comm y x).trans sum) py qx

private theorem unique_partner {p q a b c : ℕ} (ql : 2^1023≤q)
    (hb : |(a:ℤ)*p-b*q|<2^687) (hc : |(a:ℤ)*p-c*q|<2^687) : b=c := by
  have big : (2:ℤ)^1023≤q := by exact_mod_cast ql
  obtain ⟨b₁,b₂⟩ := abs_lt.mp hb
  obtain ⟨c₁,c₂⟩ := abs_lt.mp hc
  have step {i j : ℕ} (h : i<j) : (i:ℤ)*q+q≤j*q := by
    have jump := Nat.mul_le_mul_right q (Nat.succ_le_of_lt h)
    exact_mod_cast (show i*q+q≤j*q by simpa only [Nat.succ_mul] using jump)
  rcases lt_trichotomy b c with lt|eq|gt
  · have := step lt; omega
  · exact eq
  · have := step gt; omega

open Classical in
/-- Among the witnessed small discriminants at most 2^333 are integer squares. -/
theorem square_bound {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (pl : 2^1023≤p) (ql : 2^1023≤q) (S : Finset ℤ)
    (rows : ∀ D∈S, 0<D ∧ D<2^1374 ∧ ∃ (u v : ℕ) (z : ℤ),
      0<u*v ∧ 0<z ∧ z<2^1356 ∧ D=z^2-4*((u*v:ℕ):ℤ)*((p*q:ℕ):ℤ)) :
    (S.filter IsSquare).card≤2^333 := by
  classical
  let P (D : ℤ) (a : ℕ) := a<2^333 ∧ ∃ b : ℕ,
    D=((a:ℤ)*p-b*q)^2 ∧ |(a:ℤ)*p-b*q|<2^687
  let code (D : ℤ) := Classical.epsilon (P D)
  have good (D : ℤ) (h : D ∈ S.filter IsSquare) : P D (code D) := by
    obtain ⟨mem,sq⟩ := mem_filter.mp h
    obtain ⟨_,ds,u,v,z,wp,zp,zs,e⟩ := rows D mem
    exact Classical.epsilon_spec (p:=P D) (coordinates hp hq ne pl ql wp zp zs ds e sq)
  rw [←card_range (2^333)]
  apply card_le_card_of_injOn code
  · intro D h
    exact mem_range.mpr (good D h).1
  · intro D h E k same
    obtain ⟨b,hb,smallB⟩ := (good D h).2
    obtain ⟨c,hc,smallC⟩ := (good E k).2
    rw [same] at hb smallB
    rw [unique_partner ql smallB smallC] at hb
    exact hb.trans hc.symm

open Classical in
theorem false_bound {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (pl : 2^1023≤p) (ql : 2^1023≤q) (S : Finset ℤ)
    (rows : ∀ D∈S, 0<D ∧ D<2^1374 ∧ ∃ (u v : ℕ) (z : ℤ),
      0<u*v ∧ 0<z ∧ z<2^1356 ∧ D=z^2-4*((u*v:ℕ):ℤ)*((p*q:ℕ):ℤ))
    {C : ℕ} (count : C+2^333<S.card) :
    C < (S.filter (fun D => ¬IsSquare D)).card := by
  classical
  have bound := square_bound hp hq ne pl ql S rows
  have split := filter_card_add_filter_neg_card_eq_card (s:=S) IsSquare
  omega

end PrimeFactors.QuotientStripSquareCount
