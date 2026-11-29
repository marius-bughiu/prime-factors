import PrimeFactors.DivisorPrefixModThree
import PrimeFactors.DivisorPrefixParity
import Mathlib.NumberTheory.SumTwoSquares

/-!
# The second divisor-prefix bit and the Gaussian circle

The even-divisor correction modulo four uses two integer square roots. The
odd-divisor contribution is the prefix of the character sum of conductor four.
Jacobi's two-square counting formula identifies it with a quarter-disk count.
The geometric interpretation takes the counting formula as an explicit
hypothesis. The divisor decomposition and the semiprime statements are
unconditional. [Jacobi's two-square identity](https://dlmf.nist.gov/27.13.E7)

Modulo eight a separate reduction uses the signed, ordered four-ball count modulo
64 and two square roots, conditional on Jacobi's four-square formula.
[Four-square identity, equation 1.1](https://web.maths.unsw.edu.au/~mikeh/webpapers/paper18.pdf)
-/

namespace PrimeFactors.DivisorPrefixModFour
open Finset ArithmeticFunction ModularDivisorPrefix
open private PrimeFactors.DivisorPrefixModThree.correct from PrimeFactors.DivisorPrefixModThree
open private PrimeFactors.DivisorPrefixParity.factor_jump from PrimeFactors.DivisorPrefixParity

noncomputable def sigmaPrefix (D : ℕ) : ℕ := ∑ n ∈ Icc 1 D, sigma 1 n

noncomputable def characterSum (n : ℕ) : ℤ := ∑ d ∈ n.divisors, ZMod.χ₄ d

noncomputable def characterPrefix (D : ℕ) : ℤ := ∑ n ∈ Icc 1 D, characterSum n

private theorem sum_congr_four {ι : Type*} (A : Finset ι) (f g : ι → ℤ)
    (same : ∀ i∈A, f i ≡ g i [ZMOD 4]) : (∑ i∈A, f i) ≡ ∑ i∈A, g i [ZMOD 4] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ 4).mp
  simp only [Int.cast_sum]
  exact sum_congr rfl (fun i hi => (ZMod.intCast_eq_intCast_iff _ _ 4).mpr (same i hi))

private theorem multiple_weight (k n : ℕ) (kp : 0<k) :
    (∑ d ∈ n.divisors, if k∣d then d else 0) = if k∣n then k*sigma 1 (n/k) else 0 := by
  rw [←sum_filter]
  split_ifs with div
  · obtain ⟨v,rfl⟩ := div
    have setEq : (k*v).divisors.filter (fun d => k∣d) = v.divisors.image (fun d => k*d) := by
      ext d
      simp only [mem_filter,Nat.mem_divisors,mem_image]
      constructor
      · rintro ⟨⟨div,nz⟩,a,rfl⟩
        exact ⟨a,⟨(Nat.mul_dvd_mul_iff_left kp).mp div,right_ne_zero_of_mul nz⟩,rfl⟩
      · rintro ⟨a,⟨div,nz⟩,rfl⟩
        exact ⟨⟨Nat.mul_dvd_mul_left k div,mul_ne_zero kp.ne' nz⟩,dvd_mul_right ..⟩
    rw [setEq,sum_image (by intro x hx y hy eq; exact Nat.eq_of_mul_eq_mul_left kp eq),
      Nat.mul_div_cancel_left _ kp,sigma_one_apply,mul_sum]
  · exact sum_eq_zero fun d hd => (div ((mem_filter.mp hd).2.trans (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1))).elim

/-- Splitting off the even divisors leaves the nontrivial character modulo four. -/
theorem sigma_character (n : ℕ) : (sigma 1 n : ℤ) ≡
    characterSum n + (if 2∣n then 2*(sigma 1 (n/2):ℕ) else 0) [ZMOD 4] := by
  rw [←multiple_weight 2 n (by decide),characterSum,sigma_one_apply,Nat.cast_sum,Nat.cast_sum]
  simp only [Nat.cast_ite,Nat.cast_zero,←sum_add_distrib]
  apply sum_congr_four
  intro d _
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  simp only [Int.ModEq]
  split_ifs <;> omega

private theorem multiple_prefix (k D : ℕ) (kp : 0<k) :
    (∑ n∈Icc 1 D, if k∣n then k*sigma 1 (n/k) else 0) = k*sigmaPrefix (D/k) := by
  have setEq : (Icc 1 D).filter (fun n => k∣n) = (Icc 1 (D/k)).image (fun v => k*v) := by
    ext n
    simp only [mem_Icc,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨pos,le⟩,v,rfl⟩
      exact ⟨v,⟨Nat.pos_of_ne_zero (right_ne_zero_of_mul (Nat.ne_of_gt pos)),
        (Nat.le_div_iff_mul_le kp).mpr ((Nat.mul_comm ..).trans_le le)⟩,rfl⟩
    · rintro ⟨v,⟨pos,le⟩,rfl⟩
      exact ⟨⟨Nat.mul_pos kp pos,(Nat.mul_comm ..).trans_le ((Nat.le_div_iff_mul_le kp).mp le)⟩,dvd_mul_right ..⟩
  rw [←sum_filter,setEq,sum_image (by intro x hx y hy eq; exact Nat.eq_of_mul_eq_mul_left kp eq),sigmaPrefix,mul_sum]
  simp only [Nat.mul_div_cancel_left _ kp]

private theorem triangle (D : ℕ) : (∑ i ∈ Icc 1 D,i) = D*(D+1)/2 := by
  have eq : insert 0 (Icc 1 D) = range (D+1) := by ext i; simp; omega
  have h := sum_range_id (D+1)
  rw [←eq,sum_insert (by simp)] at h
  simpa only [Nat.zero_add,Nat.add_sub_cancel,Nat.mul_comm (D+1) D] using h

/-- Removing the full diagonal and the unit divisors relates the full prefix
to the proper-divisor prefix used by the adjacent measurements. -/
theorem proper_correction {D : ℕ} (pos : 0<D) :
    sigmaPrefix D + 1 = prefixValue D + D*(D+1)/2 + D := by
  simpa only [sigmaPrefix,triangle] using PrimeFactors.DivisorPrefixModThree.correct pos

theorem sigma_parity (D : ℕ) : sigmaPrefix D % 2 = (D.sqrt+(D/2).sqrt)%2 := by
  by_cases zs : D=0
  · subst D; decide
  have corr := proper_correction (Nat.pos_of_ne_zero zs)
  have bits := DivisorPrefixParity.triangular_bit (Nat.pos_of_ne_zero zs)
  omega

/-- The entire even-divisor correction needs only the square roots at the half
and quarter cutoffs. The remaining term is a signed odd-divisor count. -/
theorem sigma_four (D : ℕ) : (sigmaPrefix D : ℤ) ≡
    characterPrefix D + 2*((D/2).sqrt+(D/4).sqrt:ℕ) [ZMOD 4] := by
  have sum := sum_congr_four (Icc 1 D) (fun n => (sigma 1 n:ℤ)) _ (fun n _ => sigma_character n)
  simp only [sum_add_distrib,←Nat.cast_sum,multiple_prefix 2 D (by decide),Nat.cast_mul,Nat.cast_ofNat] at sum
  change (sigmaPrefix D:ℤ) ≡ characterPrefix D + 2*(sigmaPrefix (D/2):ℤ) [ZMOD 4] at sum
  have par := sigma_parity (D/2)
  rw [Nat.div_div_eq_div_mul] at par
  change sigmaPrefix (D/2)%2=((D/2).sqrt+(D/4).sqrt)%2 at par
  unfold Int.ModEq at *
  omega

/-- Positive ordered points in the disk, excluding the axes. -/
noncomputable def positiveDisk (D : ℕ) : Finset (ℕ×ℕ) :=
  ((Icc 1 D.sqrt) ×ˢ (Icc 1 D.sqrt)).filter fun t => t.1*t.1+t.2*t.2≤D

/-- Each off-diagonal pair occurs just once in this angular sector. -/
noncomputable def wedge (D : ℕ) : Finset (ℕ×ℕ) :=
  (positiveDisk D).filter fun t => t.1<t.2

/-- Representatives of quarter turns: positive first coordinate and
nonnegative second coordinate. The first term counts the horizontal axis. -/
noncomputable def quarter (D : ℕ) : ℕ := D.sqrt+(positiveDisk D).card

/-- Jacobi's counting identity in quarter-turn normalization. The difference
on the right counts the representatives of norm exactly n. -/
def JacobiTwoSquares : Prop := ∀ n : ℕ, 0<n →
  characterSum n = (quarter n:ℤ) - quarter (n-1)

private theorem disk_sym {D : ℕ} {x : ℕ×ℕ} (mem : x∈positiveDisk D) : x.swap∈positiveDisk D := by
  obtain ⟨⟨a,b⟩,bound⟩ := mem_filter.mp mem |>.imp_left mem_product.mp
  exact mem_filter.mpr ⟨mem_product.mpr ⟨b,a⟩,by simpa only [Prod.fst_swap,Prod.snd_swap,add_comm] using bound⟩

/-- The positive quadrant consists of diagonal points and two copies of
the strict wedge. This counts diagonal and axis boundary points separately. -/
theorem quarter_wedge (D : ℕ) : quarter D = D.sqrt+(D/2).sqrt+2*(wedge D).card := by
  let S := positiveDisk D
  let off := S.filter (fun t => t.1≠t.2)
  have diag : S.filter (fun t => t.1=t.2) = (Icc 1 (D/2).sqrt).image (fun a => (a,a)) := by
    ext ⟨a,b⟩
    simp only [S,positiveDisk,mem_filter,mem_product,mem_Icc,mem_image,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨⟨ap,_⟩,_⟩,cap⟩,rfl⟩
      exact ⟨a,⟨ap,Nat.le_sqrt.mpr (by omega)⟩,rfl,rfl⟩
    · rintro ⟨c,⟨pos,cap⟩,rfl,rfl⟩
      have sqr := Nat.le_sqrt.mp cap
      have top := Nat.le_sqrt.mpr (by omega : c*c≤D)
      exact ⟨⟨⟨⟨pos,top⟩,⟨pos,top⟩⟩,by omega⟩,rfl⟩
  have total := filter_card_add_filter_neg_card_eq_card (s:=S) (fun t => t.1=t.2)
  change _ + off.card = S.card at total
  rw [diag,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),Nat.card_Icc] at total
  have split := filter_card_add_filter_neg_card_eq_card (s:=off) (fun t => t.1<t.2)
  have left : off.filter (fun t => t.1<t.2)=wedge D := by ext t; simp [off,S,wedge]; omega
  have same : (off.filter (fun t => t.1<t.2)).card = (off.filter (fun t => ¬t.1<t.2)).card := by
    refine card_bij' (fun t _ => t.swap) (fun t _ => t.swap) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · intro t ht
      obtain ⟨⟨mem,ne⟩,ord⟩ := mem_filter.mp ht |>.imp_left mem_filter.mp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨disk_sym mem,ne.symm⟩,Nat.not_lt_of_le ord.le⟩
    · intro t ht
      obtain ⟨⟨mem,ne⟩,ord⟩ := mem_filter.mp ht |>.imp_left mem_filter.mp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨disk_sym mem,ne.symm⟩,lt_of_le_of_ne (Nat.le_of_not_gt ord) ne.symm⟩
  rw [←same,left] at split
  change D.sqrt+S.card=_
  omega

/-- Fix the smaller positive coordinate a. Each row contributes exactly the
integers b from a+1 through the square root of D−a². -/
theorem wedge_rows (D : ℕ) :
    (wedge D).card = ∑ a ∈ Icc 1 (D/2).sqrt, ((D-a*a).sqrt-a) := by
  have maps : (wedge D).toSet.MapsTo Prod.fst (Icc 1 (D/2).sqrt) := by
    intro t ht
    obtain ⟨mem,lt⟩ := mem_filter.mp ht
    obtain ⟨within,cap⟩ := mem_filter.mp mem
    have pos := (mem_Icc.mp (mem_product.mp within).1).1
    have bigger := Nat.mul_self_le_mul_self lt.le
    exact mem_Icc.mpr ⟨pos,Nat.le_sqrt.mpr (by omega)⟩
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro a ha
  obtain ⟨ap,sm⟩ := mem_Icc.mp ha
  have aSq := Nat.le_sqrt.mp sm
  have ah := Nat.le_sqrt.mpr (by omega : a*a≤D)
  have eq : (wedge D).filter (fun t => t.1=a) =
      (Ioc a (D-a*a).sqrt).image (fun b => (a,b)) := by
    ext ⟨x,y⟩
    simp only [wedge,positiveDisk,mem_filter,mem_product,mem_Icc,mem_image,mem_Ioc,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨⟨hx,hy⟩,cap⟩,lt⟩,rfl⟩
      exact ⟨y,⟨lt,Nat.le_sqrt.mpr (by omega)⟩,rfl,rfl⟩
    · rintro ⟨b,⟨lt,top⟩,rfl,rfl⟩
      have sqr := Nat.le_sqrt.mp top
      have bh := Nat.le_sqrt.mpr (by omega : b*b≤D)
      exact ⟨⟨⟨⟨⟨ap,ah⟩,⟨by omega,bh⟩⟩,by omega⟩,lt⟩,rfl⟩
  rw [eq,card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),Nat.card_Ioc]

private theorem character_quarter (jacobi : JacobiTwoSquares) (D : ℕ) :
    characterPrefix D = (quarter D:ℤ) := by
  induction D with
  | zero => decide +kernel
  | succ d ih =>
    rw [characterPrefix,sum_Icc_succ_top (by omega : 1≤d+1),←characterPrefix,ih,jacobi _ (by omega),Nat.add_sub_cancel]
    ring

/-- After the integer square roots, the full residue modulo four depends
only on the parity of the number of strict positive wedges. -/
theorem wedge_reading (jacobi : JacobiTwoSquares) (D : ℕ) :
    (sigmaPrefix D : ℤ) ≡ D.sqrt+3*((D/2).sqrt:ℤ)+2*((D/4).sqrt:ℤ)+2*((wedge D).card:ℤ) [ZMOD 4] := by
  have h := sigma_four D
  rw [character_quarter jacobi,quarter_wedge] at h
  push_cast at h
  convert h using 1
  ring

/-- The same formula in the units used by the proper-divisor readout.
The added triangular and linear terms depend only on the public cutoff. -/
theorem proper_wedge_reading (jacobi : JacobiTwoSquares) {D : ℕ} (pos : 0<D) :
    ((prefixValue D + D*(D+1)/2 + D:ℕ):ℤ) ≡
      D.sqrt+3*((D/2).sqrt:ℤ)+2*((D/4).sqrt:ℤ)+2*((wedge D).card:ℤ)+1 [ZMOD 4] := by
  rw [←proper_correction pos,Nat.cast_add,Nat.cast_one]
  exact (wedge_reading jacobi D).add_right 1

/-- At a product of distinct odd primes, the adjacent reading modulo four
is already determined by the product. -/
theorem adjacent_four {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p<q) (odd : (p*q)%2=1) :
    prefixValue (p*q) ≡ prefixValue (p*q-1)+(p*q+1) [MOD 4] := by
  rw [PrimeFactors.DivisorPrefixParity.factor_jump hp hq ord]
  exact (show p+q ≡ p*q+1 [MOD 4] from SumIntervalExclusion.sum_congruence odd).add_left _

/-- A single bit beyond the product-determined sum modulo four decides
two-square representability on the semiprime class N = 1 modulo four. -/
theorem adjacent_eight {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p<q)
    (po : p≠2) (qo : q≠2) (one : (p*q)%4=1) :
    (prefixValue (p*q) ≡ prefixValue (p*q-1)+(p*q+1) [MOD 8]) ↔
      ∃ x y : ℕ, p*q=x^2+y^2 := by
  rw [DivisorPrefixParity.adjacent_eight hp hq ord po qo one]
  refine ⟨Nat.eq_sq_add_sq_of_isSquare_mod_neg_one,?_⟩
  intro rep
  obtain ⟨a,b,eq,root⟩ := Nat.eq_sq_add_sq_iff_eq_sq_mul.mp rep
  have sf := (Nat.squarefree_mul ((Nat.coprime_primes hp hq).mpr ord.ne)).mpr ⟨(hp : Irreducible p).squarefree,(hq : Irreducible q).squarefree⟩
  have unit := Nat.isUnit_iff.mp (sf a ⟨b,by simpa only [pow_two] using eq⟩)
  subst a
  simp only [one_pow,one_mul] at eq
  exact eq.symm ▸ root

private theorem mem_wedge {D a b : ℕ} :
    (a,b)∈wedge D ↔ 0<a ∧ a<b ∧ a^2+b^2≤D := by
  simp only [wedge,positiveDisk,mem_filter,mem_product,mem_Icc,pow_two]
  constructor
  · rintro ⟨⟨⟨⟨pos,_⟩,_⟩,cap⟩,lt⟩; exact ⟨pos,lt,cap⟩
  · rintro ⟨pos,lt,cap⟩
    exact ⟨⟨⟨⟨pos,Nat.le_sqrt.mpr (by omega)⟩,⟨by omega,Nat.le_sqrt.mpr (by omega)⟩⟩,cap⟩,lt⟩

private theorem wedge_jump {n : ℕ} (pos : 0<n) :
    (wedge (n-1)).card < (wedge n).card ↔ ∃ a b : ℕ, 0<a ∧ a<b ∧ a^2+b^2=n := by
  have sub : wedge (n-1) ⊆ wedge n := by
    rintro ⟨a,b⟩ h
    obtain ⟨ap,lt,top⟩ := mem_wedge.mp h
    exact mem_wedge.mpr ⟨ap,lt,by omega⟩
  constructor
  · intro grows
    obtain ⟨⟨a,b⟩,hn,old⟩ := exists_mem_not_mem_of_card_lt_card grows
    obtain ⟨ap,lt,cap⟩ := mem_wedge.mp hn
    exact ⟨a,b,ap,lt,by by_contra ne; exact old (mem_wedge.mpr ⟨ap,lt,by omega⟩)⟩
  · rintro ⟨a,b,ap,lt,eq⟩
    apply card_lt_card
    exact ssubset_iff_of_subset sub |>.mpr ⟨(a,b),mem_wedge.mpr ⟨ap,lt,eq.le⟩,
      fun h => by have cap := (mem_wedge.mp h).2.2; omega⟩

/-- At odd semiprimes in the 1 mod 4 class, growth of the strict wedge count
detects exactly the informative mod-eight jump. This uses only the two-square
representability theorem, without the counting identity. -/
theorem adjacent_wedge {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p<q)
    (po : p≠2) (qo : q≠2) (one : (p*q)%4=1) :
    (prefixValue (p*q) ≡ prefixValue (p*q-1)+(p*q+1) [MOD 8]) ↔
      (wedge (p*q-1)).card < (wedge (p*q)).card := by
  rw [adjacent_eight hp hq ord po qo one,wedge_jump (Nat.mul_pos hp.pos hq.pos)]
  constructor
  · rintro ⟨x,y,rep⟩
    have big : 1<p*q := hp.one_lt.trans_le (Nat.le_mul_of_pos_right p hq.pos)
    have sf := (Nat.squarefree_mul ((Nat.coprime_primes hp hq).mpr ord.ne)).mpr
      ⟨(hp : Irreducible p).squarefree,(hq : Irreducible q).squarefree⟩
    have nsq (a : ℕ) (h : p*q=a^2) : False := by
      have ua := Nat.isUnit_iff.mp (sf a (by rw [h,pow_two]))
      simp only [ua,one_pow] at h
      omega
    have xp : 0<x := by by_contra! hx; exact nsq y (by simpa [Nat.eq_zero_of_le_zero hx] using rep)
    have yp : 0<y := by by_contra! hy; exact nsq x (by simpa [Nat.eq_zero_of_le_zero hy] using rep)
    rcases lt_trichotomy x y with lt|eq|lt
    · exact ⟨x,y,xp,lt,rep.symm⟩
    · rw [eq] at rep
      omega
    · exact ⟨y,x,yp,lt,by simpa only [add_comm] using rep.symm⟩
  · rintro ⟨a,b,_,_,rep⟩
    exact ⟨a,b,rep.symm⟩

/-- Ordered and signed representations of n as four squares. The interval
bounds on every coordinate follow from its square being at most n. -/
noncomputable def fourShell (n : ℕ) : ℕ :=
  let I := Icc (-(n.sqrt:ℤ)) n.sqrt
  (((I ×ˢ I) ×ˢ (I ×ˢ I)).filter fun t =>
    t.1.1^2+t.1.2^2+t.2.1^2+t.2.2^2=(n:ℤ)).card

/-- Jacobi's four-square formula in divisor normalization. -/
def JacobiFourSquares : Prop := ∀ n : ℕ, 0<n →
  fourShell n = 8 * ∑ d ∈ n.divisors.filter (fun d => ¬4∣d), d

/-- Number of nonzero points of the integer four-ball with squared norm at
most D, counting order and signs. -/
noncomputable def fourBall (D : ℕ) : ℕ := ∑ n ∈ Icc 1 D, fourShell n

/-- The signed four-ball count modulo 64 determines the full prefix modulo
eight, with only two square-root corrections. This leaves the four-ball
count itself to be supplied. -/
theorem four_ball_reading (jacobi : JacobiFourSquares) (D : ℕ) :
    sigmaPrefix D ≡ (fourBall D%64)/8 + 4*((D/4).sqrt+(D/8).sqrt) [MOD 8] := by
  let A := ∑ n ∈ Icc 1 D, ∑ d ∈ n.divisors.filter (fun d => ¬4∣d), d
  have allFour : fourBall D=8*A := by
    rw [fourBall,mul_sum]
    exact sum_congr rfl (fun n hn => jacobi n (mem_Icc.mp hn).1)
  have total : sigmaPrefix D = A+4*sigmaPrefix (D/4) := by
    rw [←multiple_prefix 4 D (by decide)]
    change _ = (∑ n ∈ Icc 1 D, _) + ∑ n ∈ Icc 1 D, _
    rw [←sum_add_distrib,sigmaPrefix]
    apply sum_congr rfl
    intro n _
    rw [sigma_one_apply,←multiple_weight 4 n (by decide),←sum_filter,add_comm]
    exact (n.divisors.sum_filter_add_sum_filter_not (fun d => 4∣d) (fun d => d)).symm
  have par := sigma_parity (D/4)
  rw [Nat.div_div_eq_div_mul] at par
  change sigmaPrefix (D/4)%2=((D/4).sqrt+(D/8).sqrt)%2 at par
  rw [total,allFour]
  change _%8=_%8
  omega

/-- These neighboring cutoffs have the same three cheap square-root terms.
One new strict wedge, (2,3), changes the second bit of the full prefix. -/
theorem small_controls :
    (12:ℕ).sqrt= (13:ℕ).sqrt ∧ (12/2:ℕ).sqrt=(13/2:ℕ).sqrt ∧ (12/4:ℕ).sqrt=(13/4:ℕ).sqrt ∧
    (wedge 12).card=2 ∧ (wedge 13).card=3 ∧ sigmaPrefix 12%4=3 ∧ sigmaPrefix 13%4=1 := by
  rw [wedge_rows,wedge_rows]
  decide +kernel

/-- The four-ball residue 24 accounts for three units modulo eight at cutoff
four, and the half-parity correction adds the other four units. -/
theorem four_control : fourBall 4=88 ∧ sigmaPrefix 4%8=7 := by decide +kernel

end PrimeFactors.DivisorPrefixModFour
