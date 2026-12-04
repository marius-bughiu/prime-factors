import PrimeFactors.BinarySplitScaleReadout
import PrimeFactors.PrimeGridWindowPopulation

/-! Population of actual exact-square and rounded-gcd successes of the
one coefficient readout. The two primes need only have the specified bit
widths, distinctness, and a full-width product. -/
namespace PrimeFactors.BinarySplitScalePopulation

open Finset MixedPrefixSample BinarySplitScaleReadout
open scoped Classical
set_option exponentiation.threshold 4096
set_option maxRecDepth 3000
attribute [local irreducible] eligible sample ordered primes

private def anchor (k : ℕ) := if k≤510 then 5*2^(1021-k) else 2^(1023-k)
private def width (k : ℕ) := if k≤510 then 3*2^(1021-k) else 2^(1023-k)
private def height (k : ℕ) := min (2^(k-1)) (2^(1023-k))

private noncomputable def cell (k : ℕ) :=
  (range (width k) ×ˢ range (height k)).image fun z =>
    let c := anchor k+z.1+1
    (c*2^k-1, (c+2*z.2+1)*2^k+1)

private noncomputable def allCells := (range 1024).biUnion cell
attribute [local irreducible] allCells cell

private theorem shape_cell {p q : ℕ} (xp : X≤p) (qu : q<2*X) (size : 2*X^2≤p*q)
    (shape : Shape p q) : (p,q)∈allCells := by
  obtain ⟨k,c,d,kp,cp,db,odd,left,right⟩ := shape
  let b := 2^k
  change p=c*b-1 at left
  change q=(c+d)*b+1 at right
  have bp : 0<b := by dsimp [b]; positivity
  have cpb : b≤c*b := Nat.le_mul_of_pos_left b cp
  have pq : p+1=c*b := by omega
  have diff : q=p+d*b+2 := by rw [Nat.add_mul,←pq] at right; omega
  have klt : k<1024 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    change b<2*X
    omega
  have cut : 2^(1023-k)*b=X := by
    change 2^(1023-k)*2^k=2^1023
    rw [←pow_add,show 1023-k+k=1023 by omega]
  have span : (anchor k+width k)*b=2*X ∧ anchor k*b≤p := by
    by_cases small : k≤510
    · have h : 2^(1021-k)*b=2^1021 := by
        change 2^(1021-k)*2^k=2^1021
        rw [←pow_add,show 1021-k+k=1021 by omega]
      have smallB : b≤2^510 := Nat.pow_le_pow_right (by decide) small
      have gap : q≤p+2^1020+2 := by
        have := Nat.mul_le_mul (db.le.trans smallB) smallB
        omega
      have lower : 5*2^1021≤p := by
        by_contra! less
        have pu : p≤5*2^1021 := less.le
        have qu' : q≤3*2^1022 := by omega
        have over := Nat.mul_le_mul pu qu'
        change 2*(2^1023)^2≤p*q at size
        omega
      simp only [anchor,width,if_pos small,Nat.add_mul,Nat.mul_assoc,h]
      exact ⟨by decide,lower⟩
    · simp only [anchor,width,if_neg small,Nat.add_mul,cut]
      exact ⟨by omega,xp⟩
  have ca : anchor k<c := by
    by_contra! h
    have := Nat.mul_le_mul_right b h
    omega
  have top : c≤anchor k+width k := by
    apply Nat.le_of_mul_le_mul_right (c:=b) _ bp
    omega
  let j := d/2
  have dj : d=2*j+1 := by dsimp [j]; omega
  have half : 2*2^(k-1)=b := by
    change 2*2^(k-1)=2^k
    rw [←pow_succ',show k-1+1=k by omega]
  have ha : j<2^(k-1) := by change d<b at db; omega
  have hb : j<2^(1023-k) := by
    by_contra! ge
    have mul := Nat.mul_le_mul_right b ge
    have jle : j*b≤d*b := Nat.mul_le_mul_right b (by omega)
    omega
  rw [allCells,mem_biUnion]
  refine ⟨k,mem_range.mpr klt,?_⟩
  rw [cell]
  refine mem_image.mpr
    ⟨(c-anchor k-1,j),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (lt_min ha hb)⟩,?_⟩
  dsimp only
  rw [show anchor k+(c-anchor k-1)+1=c by omega]
  change (c*b-1,(c+2*j+1)*b+1)=(p,q)
  rw [←left,show c+2*j+1=c+d by omega,←right]

private noncomputable def gapEight := (range X).image fun t => (X+t,X+t+8)

noncomputable def hits := eligible.filter fun z => Hit (z.1*z.2)
noncomputable def squares := eligible.filter fun z => Square (z.1*z.2)

attribute [local irreducible] gapEight hits squares

private theorem cover : hits⊆allCells ∪ gapEight := by
  rintro ⟨p,q⟩ hz
  rw [hits,mem_filter] at hz
  obtain ⟨member,hit⟩ := hz
  obtain ⟨pp,qp,ord,xp,qu,size⟩ := PrimeGridWindowPopulation.pair_spec member
  have big := (by decide : 20≤X).trans xp
  rcases (hit_iff pp qp big ord (by omega)).mp hit with square|eight
  · exact mem_union_left _ (shape_cell xp qu size (shape_of_square pp qp big ord square))
  · apply mem_union_right
    rw [gapEight]
    refine mem_image.mpr ⟨p-X,mem_range.mpr (by omega),?_⟩
    change (X+(p-X),X+(p-X)+8)=(p,q)
    rw [show X+(p-X)=p by omega,eight]

private noncomputable def capacity := X+∑ k∈range 1024,width k*height k

theorem count : hits.card≤capacity := by
  have per (k : ℕ) : (cell k).card≤width k*height k := by
    rw [cell]
    apply card_image_le.trans
    simp
  calc
    hits.card ≤ ((range 1024).biUnion cell ∪ gapEight).card := by rw [←allCells]; exact card_le_card cover
    _ ≤ ((range 1024).biUnion cell).card+gapEight.card := card_union_le ..
    _ ≤ (∑ k∈range 1024,width k*height k)+X :=
      Nat.add_le_add (card_biUnion_le.trans (sum_le_sum fun k _ => per k))
        (by rw [gapEight]; exact card_image_le.trans (card_range X).le)
    _ = capacity := Nat.add_comm ..

theorem fraction : 2^991*hits.card<eligible.card := by
  have limit : 21000000*(2^991*capacity)≤2^2046 := by decide +kernel
  exact Nat.lt_of_mul_lt_mul_left
    (((Nat.mul_le_mul_left 21000000 (Nat.mul_le_mul_left (2^991) count)).trans limit).trans_lt
      ChebyshevPrimeSample.eligible_count)

theorem square_fraction : 2^991*squares.card<eligible.card := by
  have subset : squares⊆hits := by
    rintro ⟨p,q⟩ hz
    rw [squares,mem_filter] at hz
    obtain ⟨member,square⟩ := hz
    obtain ⟨pp,qp,ord,xp,qu,_⟩ := PrimeGridWindowPopulation.pair_spec member
    rw [hits,mem_filter]
    exact ⟨member,(hit_iff pp qp ((by decide : 20≤X).trans xp)
      ord (by omega)).mpr (Or.inl square)⟩
  exact (Nat.mul_le_mul_left _ (card_le_card subset)).trans_lt fraction

end PrimeFactors.BinarySplitScalePopulation
