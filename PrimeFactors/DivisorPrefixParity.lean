import PrimeFactors.ModularDivisorPrefix
import PrimeFactors.OrderDivisorSumBits

/-!
# A divisor-prefix bit from two integer square roots

The parity of the weighted pair sum is the parity of the number of odd first
coordinates. Swapping coordinates pairs off the off-diagonal points; halving
an even first coordinate reduces to the same count at half the cutoff. The
formula uses two input-sized integer square roots and elementary arithmetic.
At adjacent cutoffs of an odd semiprime the two residues coincide.
-/

namespace PrimeFactors.DivisorPrefixParity
open Finset ModularDivisorPrefix DivisorFourierSupport DivisorAliasInterval

private theorem symmetric (D : ℕ) {x : ℕ × ℕ} (hx : x ∈ support D) : x.swap ∈ support D := by
  obtain ⟨a,b,p⟩ := mem_support.mp hx
  exact mem_support.mpr ⟨b,a,(Nat.mul_comm ..).trans_le p⟩

private theorem diagonal (D : ℕ) :
    ((support D).filter (fun p => p.1=p.2)).card = D.sqrt-1 := by
  have setEq : (support D).filter (fun p => p.1=p.2) =
      (Icc 2 D.sqrt).image (fun a => (a,a)) := by
    ext ⟨a,b⟩
    simp only [mem_filter, mem_support, mem_image, mem_Icc, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨lo, _, top⟩, rfl⟩
      exact ⟨a, ⟨lo, Nat.le_sqrt.mpr top⟩, rfl, rfl⟩
    · rintro ⟨c,⟨lo,top⟩,rfl,rfl⟩
      exact ⟨⟨lo,lo,Nat.le_sqrt.mp top⟩,rfl⟩
  rw [setEq, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), Nat.card_Icc]
  omega

private theorem card_parity (D : ℕ) : (support D).card % 2 = (D.sqrt-1)%2 := by
  let S := support D
  let off := S.filter (fun p => p.1 ≠ p.2)
  have part := filter_card_add_filter_neg_card_eq_card (s:=S) (fun p => p.1=p.2)
  change ((support D).filter _).card + off.card = (support D).card at part
  rw [diagonal] at part
  have split := filter_card_add_filter_neg_card_eq_card (s:=off) (fun p => p.1<p.2)
  have mirror : (off.filter (fun p => p.1<p.2)).card = (off.filter (fun p => ¬p.1<p.2)).card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · intro p hp
      obtain ⟨⟨inside,ne⟩,lt⟩ := mem_filter.mp hp |>.imp_left mem_filter.mp
      apply mem_filter.mpr
      exact ⟨mem_filter.mpr ⟨symmetric D inside, ne.symm⟩, Nat.not_lt_of_le lt.le⟩
    · intro p hp
      obtain ⟨⟨inside,ne⟩,lt⟩ := mem_filter.mp hp |>.imp_left mem_filter.mp
      apply mem_filter.mpr
      exact ⟨mem_filter.mpr ⟨symmetric D inside, ne.symm⟩, lt_of_le_of_ne (Nat.le_of_not_gt lt) ne.symm⟩
  omega

private theorem weighted_parity (S : Finset (ℕ×ℕ)) :
    (∑ p ∈ S, p.1)%2 = (S.card+(S.filter (fun p => 2∣p.1)).card)%2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S fresh ih =>
    have unused : p ∉ S.filter (fun x => 2∣x.1) := fun h => fresh (mem_filter.mp h).1
    by_cases even : 2∣p.1
    · simp only [sum_insert fresh, card_insert_of_not_mem fresh, filter_insert, if_pos even,
        card_insert_of_not_mem unused]
      omega
    · simp only [sum_insert fresh, card_insert_of_not_mem fresh, filter_insert, if_neg even]
      omega

private theorem even_first (D : ℕ) :
    ((support D).filter (fun p => 2∣p.1)).card = (support (D/2)).card + (D/2-1) := by
  let E := (Icc 2 (D/2)).image (fun b => (1,b))
  let scale (p : ℕ×ℕ) := (2*p.1,p.2)
  have eq : (support D).filter (fun p => 2∣p.1) = ((support (D/2)) ∪ E).image scale := by
    ext ⟨a,b⟩
    simp only [mem_filter, mem_support, mem_image, mem_union, E, mem_Icc, scale, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨al,bl,top⟩,c,rfl⟩
      have mul : c*b ≤ D/2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith only [top])
      refine ⟨(c,b), ?_,rfl,rfl⟩
      by_cases lone : c=1
      · subst c
        exact Or.inr ⟨b,⟨bl,by simpa using mul⟩,rfl⟩
      · exact Or.inl ⟨by omega,bl,mul⟩
    · rintro ⟨⟨c,d⟩,left|right,rfl,rfl⟩
      · obtain ⟨cl,dl,cap⟩ := left
        have top := (Nat.le_div_iff_mul_le (by decide : 0<2)).mp cap
        exact ⟨⟨by omega,dl,by nlinarith only [top]⟩,c,rfl⟩
      · obtain ⟨b,⟨lo,hi⟩,e⟩ := right
        cases e
        exact ⟨⟨by change 2 ≤ 2*1; decide,lo,by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (by decide : 0<2)).mp hi⟩,1,rfl⟩
  have dis : Disjoint (support (D/2)) E := by
    apply disjoint_left.mpr
    intro x hx he
    obtain ⟨b,_,rfl⟩ := mem_image.mp he
    have := (mem_support.mp hx).1
    omega
  have inj : Function.Injective scale := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    change (2*a,b) = (2*c,d) at h
    obtain ⟨one,two⟩ := Prod.mk.inj h
    exact Prod.ext (by dsimp; omega) two
  rw [eq,card_image_of_injective _ inj,card_union_of_disjoint dis]
  have ei : Function.Injective (fun b : ℕ => ((1:ℕ),b)) := fun _ _ h => congrArg Prod.snd h
  simp only [E,card_image_of_injective _ ei,Nat.card_Icc]
  omega

/-- Exact single-prefix residue with no enumeration of factor pairs. -/
def bit (D : ℕ) := ((D.sqrt-1) + (D/2).sqrt + D/2)%2

theorem exact_bit (D : ℕ) : prefixValue D % 2 = bit D := by
  have complex := (unit_root D).trans (grid_support D 1 1)
  simp only [one_mul, one_pow, mul_one, ←Nat.cast_sum] at complex
  have natural : prefixValue D = ∑ p ∈ support D, p.1 := by exact_mod_cast complex
  rw [natural, weighted_parity, even_first, bit]
  have one := card_parity D
  have two := card_parity (D/2)
  by_cases zero : D/2=0
  · simp [zero] at two ⊢
    omega
  · have pos := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero zero)
    omega


private theorem triangle_correction (D : ℕ) :
    (D*(D+1)/2+D)%2 = (D/2)%2 := by
  let k := D/2
  have split : D=2*k ∨ D=2*k+1 := by dsimp [k]; omega
  rcases split with eq | eq
  · rw [eq, show 2*k*(2*k+1)=(k+2*(k*k))*2 by ring,
      Nat.mul_div_cancel _ (by decide : 0<2)]
    omega
  · rw [eq, show (2*k+1)*(2*k+1+1)=(k+1+2*(k*(k+1)))*2 by ring,
      Nat.mul_div_cancel _ (by decide : 0<2)]
    omega

/-- Equivalently, count squares and twice-squares, then remove the public
triangular and constant contributions from the divisor coefficients. -/
theorem triangular_bit {D : ℕ} (pos : 0<D) :
    prefixValue D % 2 = (D.sqrt+(D/2).sqrt+D*(D+1)/2+D+1)%2 := by
  rw [exact_bit,bit]
  have nonzero := Nat.sqrt_pos.mpr pos
  have correction := triangle_correction D
  omega

private theorem jump {n : ℕ} (enough : 2≤n) :
    prefixValue n + n + 1 = prefixValue (n-1) + ArithmeticFunction.sigma 1 n := by
  have add := sum_Icc_succ_top (show 2≤n-1+1 by omega) (fun j => (coeff j).toNat)
  rw [show n-1+1=n by omega] at add
  change prefixValue n = prefixValue (n-1) + (coeff n).toNat at add
  have nonneg : 0 ≤ coeff n := by rw [coeff_pairs enough]; positivity
  have value : ((coeff n).toNat:ℤ)+n+1 = (ArithmeticFunction.sigma 1 n : ℕ) := by
    rw [Int.toNat_of_nonneg nonneg, coeff]
    ring
  have identity : (coeff n).toNat+n+1 = ArithmeticFunction.sigma 1 n := by exact_mod_cast value
  omega

private theorem root_step (n : ℕ) : (n+1).sqrt = n.sqrt + if IsSquare (n+1) then 1 else 0 := by
  have lower : n.sqrt ≤ (n+1).sqrt := Nat.sqrt_le_sqrt (Nat.le_succ n)
  have upper : (n+1).sqrt ≤ n.sqrt+1 := Nat.sqrt_succ_le_succ_sqrt n
  by_cases sq : IsSquare (n+1)
  · rw [if_pos sq]
    obtain ⟨a, eq⟩ := sq
    have exact : (n+1).sqrt=a := eq ▸ Nat.sqrt_eq a
    have smaller : n.sqrt<a := Nat.sqrt_lt.mpr (show n<a*a by omega)
    omega
  · rw [if_neg sq, Nat.add_zero]
    apply le_antisymm _ lower
    by_contra! less
    have up := Nat.sqrt_lt.mp less
    have top := Nat.sqrt_le (n+1)
    exact sq ⟨(n+1).sqrt, by omega⟩

private theorem not_both {v : ℕ} (pos : 0<v) (one : IsSquare (2*v)) (two : IsSquare v) : False := by
  obtain ⟨x,xsq⟩ := one
  obtain ⟨y,ysq⟩ := two
  have xnz : x ≠ 0 := by rintro rfl; simp at xsq; omega
  have ynz : y ≠ 0 := by rintro rfl; simp at ysq; omega
  rw [ysq] at xsq
  have val := congrArg (fun n : ℕ => n.factorization 2) xsq
  simp only [Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) (mul_ne_zero ynz ynz),
    Nat.factorization_mul ynz ynz, Nat.factorization_mul xnz xnz,
    Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two] at val
  omega

private theorem parity_step {A B h u v w n x y s e f t j : ℕ}
    (a : A%2=(h-1+u+x)%2) (b : B%2=(v-1+w+y)%2)
    (jump : A+n+1=B+s) (hl : 0<v) (hr : h=v+e) (ur : u=w+f)
    (xstep : x=y+t) (par : n%2=j) :
    s%2=(e+f+t+j+1)%2 := by omega

/-- The positive integers with odd divisor sum are precisely squares and twice
squares. This consequence also checks the two square-root jumps individually. -/
theorem odd_sigma {n : ℕ} (pos : 0<n) :
    Odd (ArithmeticFunction.sigma 1 n) ↔ IsSquare n ∨ ∃ a, n=2*(a*a) := by
  by_cases lone : n = 1
  · subst n
    simp [show ArithmeticFunction.sigma 1 1 = 1 by decide +kernel]
  have enough : 2≤n := by omega
  have D : n-1+1=n := by omega
  have base := exact_bit n
  have prev := exact_bit (n-1)
  have add := jump enough
  have sq := root_step (n-1)
  rw [D] at sq
  have hp := Nat.sqrt_pos.mpr (show 0<n-1 by omega)
  dsimp [bit] at base prev
  rw [Nat.odd_iff]
  by_cases parity : 2 ∣ n
  · obtain ⟨v,rfl⟩ := parity
    have vp : 0 < v := by omega
    have half : 2*v/2=v := by omega
    have prevHalf : (2*v-1)/2=v-1 := by omega
    rw [half] at base
    rw [prevHalf] at prev
    have halfRoot := root_step (v-1)
    rw [show v-1+1=v by omega] at halfRoot
    have iff : (∃ a, 2*v=2*(a*a)) ↔ IsSquare v := by
      constructor
      · rintro ⟨a,h⟩; exact ⟨a, by omega⟩
      · rintro ⟨a,h⟩; exact ⟨a,by rw [h]⟩
    rw [iff]
    have step := parity_step base prev add hp sq halfRoot
      (show v=v-1+1 by omega) (show (2*v)%2=0 by omega)
    clear base prev add hp sq halfRoot
    by_cases a : IsSquare (2*v) <;> by_cases b : IsSquare v
    · exact (not_both vp a b).elim
    all_goals simp [a,b] at step ⊢; omega
  · have same : n/2=(n-1)/2 := by omega
    have no : ¬∃ a,n=2*(a*a) := by rintro ⟨a,h⟩; exact parity ⟨a*a,h⟩
    have step := parity_step base prev add hp sq
      (show (n/2).sqrt=((n-1)/2).sqrt+0 by rw [same, Nat.add_zero])
      (show n/2=(n-1)/2+0 by omega) (show n%2=1 by omega)
    clear base prev add hp sq
    by_cases a : IsSquare n <;> simp [a,no] at step ⊢ <;> omega

private theorem factor_jump {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p<q) :
    prefixValue (p*q) = prefixValue (p*q-1) + (p+q) := by
  have val := jump (hp.two_le.trans (Nat.le_mul_of_pos_right p hq.pos))
  rw [sigma_semiprime hp hq ord.ne] at val
  omega

/-- On odd semiprimes the two adjacent prefix parities coincide and are public
functions of the cutoff. -/
theorem adjacent_parity {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p<q)
    (po : Odd p) (qo : Odd q) :
    prefixValue (p*q)%2 = bit (p*q) ∧ prefixValue (p*q-1)%2 = bit (p*q) := by
  have j := factor_jump hp hq ord
  have a := Nat.odd_iff.mp po
  have b := Nat.odd_iff.mp qo
  exact ⟨exact_bit _,by have := exact_bit (p*q); omega⟩

/-- For product 1 modulo four, the known square-class test for the next sum
bit applies unchanged to the adjacent prefix difference modulo eight. -/
theorem adjacent_eight {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p<q)
    (po : p≠2) (qo : q≠2) (one : (p*q)%4=1) :
    prefixValue (p*q) ≡ prefixValue (p*q-1) + (p*q+1) [MOD 8] ↔ IsSquare (-1 : ZMod (p*q)) := by
  rw [factor_jump hp hq ord]
  exact Iff.trans ⟨Nat.ModEq.add_left_cancel' _, Nat.ModEq.add_left _⟩
    (OrderDivisorSumBits.first_unknown_bit hp hq ord.ne po qo one)

/-- Products congruent to three modulo four fix even this higher difference
using only the product. -/
theorem three_mod_four {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p<q)
    (po : Odd p) (qo : Odd q) (three : (p*q)%4=3) :
    prefixValue (p*q) ≡ prefixValue (p*q-1) + (p*q+1) [MOD 8] := by
  rw [factor_jump hp hq ord]
  exact (OrderDivisorSumBits.sum_of_three_mod_four po qo three).add_left _

/-- Both parities occur even on products of distinct odd primes. -/
theorem controls :
    prefixValue (5*13)%2 = 0 ∧ prefixValue (5*13-1)%2 = 0 ∧
    prefixValue (17*19)%2 = 1 ∧ prefixValue (17*19-1)%2 = 1 := by
  simp only [exact_bit]
  decide +kernel

end PrimeFactors.DivisorPrefixParity
