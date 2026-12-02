import PrimeFactors.OddPrimePrefixRecovery

/-! # Mean separation at a fixed public product from Lehmer's parity counts -/

namespace PrimeFactors.OddPrefixLehmerPopulation

open Finset OddPrefixShiftKernel
open scoped Classical

abbrev U (d : ℕ) := (ZMod d)ˣ

/-- A normalized row at site j, parametrized by its first ending x. -/
noncomputable def row {d : ℕ} (r j x : U d) : Bit := column x j.val + column (r/x) j.val

/-- Number of ordered unit pairs with a prescribed product and different
least-residue parities, the generalized D. H. Lehmer count. -/
noncomputable def lehmer {d : ℕ} [NeZero d] (r : U d) :=
  ((univ : Finset (U d)).filter fun x => row r 1 x=1).card

/-- Twice the signed error from half the unit count. -/
noncomputable def bias {d : ℕ} [NeZero d] (r : U d) : ℤ :=
  2*(lehmer r:ℤ)-(Fintype.card (U d):ℤ)

noncomputable def energy (d : ℕ) [NeZero d] : ℤ := ∑ r : U d, (bias r)^2

/-- Ordered-with-replacement count of row disagreements, summed over sites. -/
noncomputable def separations {d : ℕ} [NeZero d] (r : U d) (sites : Finset (U d)) : ℕ :=
  ∑ j ∈ sites, ∑ x : U d, ((univ : Finset (U d)).filter fun y => row r j x ≠ row r j y).card

/-- Identification with the canonical-residue parity in Lehmer's count. -/
theorem opposite_iff {d : ℕ} (r x : U d) :
    row r 1 x=1 ↔ Odd (x.val.val+(r/x).val.val) := by
  change ((1*x.val).val:Bit)+((1*(r/x).val).val:Bit)=1 ↔ _
  rw [one_mul,one_mul,←Nat.cast_add,←Nat.cast_one (R:=Bit),ZMod.natCast_eq_natCast_iff,Nat.odd_iff]
  rfl

private theorem scale {d : ℕ} (r j x : U d) : row r j x=row (j^2*r) 1 (j*x) := by
  have eq : j^2*r/(j*x) = j*(r/x) := by simp [pow_two,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
  simp [row,column,eq]

/-- At every individual unit site, the number of one readings is the
Lehmer count for the scaled product. -/
theorem site_ones {d : ℕ} [NeZero d] (r j : U d) :
    ((univ : Finset (U d)).filter fun x => row r j x=1).card = lehmer (j^2*r) := by
  apply Finset.card_bijective (fun x => j*x) (Equiv.mulLeft j).bijective
  intro x
  simp only [lehmer,mem_filter,mem_univ,true_and,←scale]

private theorem bit_options (b : Bit) : b=0 ∨ b=1 := by fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem disagree {α : Type*} [Fintype α] (f : α→Bit) :
    let n:=((univ : Finset α).filter fun x => f x=1).card
    (∑ x : α, ((univ : Finset α).filter fun y => f x≠f y).card) =
      2*n*(Fintype.card α-n) := by
  classical
  let W := (univ : Finset α).filter fun x => f x=1
  let Z := (univ : Finset α).filter fun x => f x≠1
  have cards : W.card+Z.card=Fintype.card α := by
    simpa only [W,Z,card_univ] using filter_card_add_filter_neg_card_eq_card (s:=(univ : Finset α)) (fun x => f x=1)
  have part (x : α) : ((univ : Finset α).filter fun y => f x≠f y).card =
      if f x=1 then Z.card else W.card := by
    by_cases v : f x=1
    · simp [v,Z,ne_comm]
    · rw [if_neg v]
      congr 1
      ext y
      have ax := (bit_options (f x)).resolve_right v
      rcases bit_options (f y) with hy|hy <;> simp [W,ax,hy]
  simp only [part,sum_ite, sum_const, nsmul_eq_mul]
  change W.card*Z.card + Z.card*W.card = 2*W.card*(Fintype.card α-W.card)
  rw [show Fintype.card α-W.card=Z.card by omega]; ring

/-- Exact, nonasymptotic population identity. Dividing by twice the
square of the unit count gives the deficit in mean Hamming distance
from half the number of measured sites. -/
theorem moment {d : ℕ} [NeZero d] (r : U d) (sites : Finset (U d)) :
    2*(separations r sites:ℤ) + (∑ j ∈ sites, bias (j^2*r)^2) =
      (sites.card:ℤ)*(Fintype.card (U d):ℤ)^2 := by
  have each (j : U d) :
      2*((∑ x : U d, ((univ : Finset (U d)).filter fun y => row r j x ≠ row r j y).card : ℕ):ℤ)
        + bias (j^2*r)^2 = (Fintype.card (U d):ℤ)^2 := by
    have le : lehmer (j^2*r) ≤ Fintype.card (U d) := by unfold lehmer; exact card_filter_le .. |>.trans_eq card_univ
    rw [disagree,site_ones,bias]
    push_cast [le]; ring
  unfold separations
  push_cast
  rw [mul_sum,←sum_add_distrib]
  calc
    _ = ∑ _j ∈ sites, (Fintype.card (U d):ℤ)^2 := sum_congr rfl fun j _ => by simpa using each j
    _ = _ := by simp

/-- Unnormalized shortfall of the mean from half the number of sites. -/
noncomputable def shortfall {d : ℕ} [NeZero d] (r : U d) (sites : Finset (U d)) : ℤ :=
  (sites.card:ℤ)*(Fintype.card (U d):ℤ)^2-2*(separations r sites:ℤ)

theorem shortfall_eq {d : ℕ} [NeZero d] (r : U d) (sites : Finset (U d)) :
    shortfall r sites = ∑ j ∈ sites, (bias (j^2*r))^2 := by
  dsimp [shortfall]; linarith only [moment r sites]

private theorem half_injection {d : ℕ} [Fact d.Prime] (r : U d) (sites : Finset (U d))
    (half : ∀ j ∈ sites, j.val.val ≤ d/2) : Set.InjOn (fun j : U d => j^2*r) sites := by
  intro j hj k hk eq
  have sq : j^2=k^2 := mul_right_cancel eq
  rcases Units.sq_eq_sq_iff_eq_or_eq_neg.mp sq with yes|neg
  · exact yes
  · have jh := half j hj
    have kh := half k hk
    haveI : NeZero k.val := ⟨k.ne_zero⟩
    rw [neg,Units.val_neg,ZMod.val_neg_of_ne_zero] at jh
    by_cases small : d=2
    · subst d; exact Subsingleton.elim _ _
    · have odd := (Fact.out : d.Prime).odd_of_ne_two small
      have := Nat.odd_iff.mp odd
      omega

/-- All half-grid squares are distinct. Their energy is bounded by the
complete Lehmer mean square, independently of the product and chosen sites. -/
theorem shortfall_bounds {d : ℕ} [Fact d.Prime] (r : U d) (sites : Finset (U d))
    (half : ∀ j ∈ sites, j.val.val ≤ d/2) :
    0 ≤ shortfall r sites ∧ shortfall r sites ≤ energy d := by
  let S:=sites.image (fun j : U d=>j^2*r)
  rw [shortfall_eq,←sum_image (f:=fun a : U d=>bias a^2) (half_injection r sites half)]
  exact ⟨sum_nonneg fun _ _=>sq_nonneg _,sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _=>sq_nonneg _)⟩

/-- Averaging over all public unit products removes the dependence on
the selected site positions. -/
theorem all_products {d : ℕ} [NeZero d] (sites : Finset (U d)) :
    (∑ r : U d, shortfall r sites) = sites.card * energy d := by
  simp only [shortfall_eq]
  rw [sum_comm]
  have each (j : U d) : (∑ r : U d, bias (j^2*r)^2) = energy d :=
    Equiv.sum_comp (Equiv.mulLeft (j^2)) (fun s:U d => bias s^2)
  simp [each]

private theorem row_neg {d : ℕ} [Fact d.Prime] (odd : Odd d) (r x : U d) :
    row (-r) 1 x = row r 1 x + 1 := by
  let u:=r/x
  haveI : NeZero u.val := ⟨u.ne_zero⟩
  have q : (-r)/x = -u := by simp only [u,div_eq_mul_inv,neg_mul]
  have dc : (d:Bit)=1 := (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.odd_iff.mp odd)
  change column x 1+column ((-r)/x) 1 = column x 1+column u 1+1
  simp only [q,column,one_mul,Units.val_neg,ZMod.val_neg_of_ne_zero,Nat.cast_sub (le_of_lt u.val.val_lt),
    dc,CharTwo.sub_eq_add]
  abel

theorem bias_neg {d : ℕ} [Fact d.Prime] (odd : Odd d) (r : U d) : bias (-r) = -bias r := by
  have flip : ((univ : Finset (U d)).filter fun x => row (-r) 1 x=1) =
      (univ.filter fun x => row r 1 x≠1) := by
    ext x; rcases bit_options (row r 1 x) with h|h <;> simp [row_neg odd,h,CharTwo.add_self_eq_zero]
  have both : lehmer r + lehmer (-r) = Fintype.card (U d) := by
    unfold lehmer; rw [flip,filter_card_add_filter_neg_card_eq_card,card_univ]
  unfold bias; omega

private theorem paired {d : ℕ} [Fact d.Prime] (three : d%4=3) (r : U d) (sites : Finset (U d))
    (half : ∀ j ∈ sites, j.val.val ≤ d/2) :
    ∃ V : Finset (U d), V.card=2*sites.card ∧ (∑ s ∈ V, bias s^2)=2*shortfall r sites := by
  have odd := (Fact.out : d.Prime).odd_of_ne_two (by omega)
  let S:=sites.image (fun j : U d=>j^2*r)
  let T:=S.image Neg.neg
  have dis : Disjoint S T := by
    apply disjoint_left.mpr
    intro x hx ht
    obtain ⟨j,hj,hx⟩:=mem_image.mp hx
    obtain ⟨y,hy,hyx⟩:=mem_image.mp ht
    obtain ⟨k,hk,hky⟩:=mem_image.mp hy
    have h : j^2*r= -(k^2)*r := by rw [hx,neg_mul,hky,hyx]
    have eq : j.val^2 = -k.val^2 := by
      simpa only [Units.val_pow_eq_pow_val,Units.val_neg] using congrArg Units.val (mul_right_cancel h)
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' k.ne_zero eq three
  have mass : (∑ s ∈ S, bias s^2) = shortfall r sites := by
    rw [shortfall_eq]
    exact sum_image (half_injection r sites half)
  have twin : (∑ s ∈ T, bias s^2) = shortfall r sites := by
    change (∑ s ∈ S.image Neg.neg, bias s^2) = _
    rw [sum_image (fun _ _ _ _ eq=>neg_injective eq)]
    simpa only [bias_neg odd,neg_sq] using mass
  have sz : S.card=sites.card := card_image_of_injOn (half_injection r sites half)
  have tz : T.card=S.card := card_image_of_injective _ neg_injective
  exact ⟨S∪T,by rw [card_union_of_disjoint dis,tz,sz,two_mul],
    by rw [sum_union dis,mass,twin,two_mul]⟩

/-- For primes three modulo four, negating the image gives an equally
large, disjoint energy contribution. -/
theorem shortfall_three {d : ℕ} [Fact d.Prime] (three : d%4=3) (r : U d) (sites : Finset (U d))
    (half : ∀ j ∈ sites, j.val.val ≤ d/2) : 2*shortfall r sites ≤ energy d := by
  obtain ⟨V,_,eq⟩:=paired three r sites half
  rw [←eq]; exact sum_le_sum_of_subset_of_nonneg (subset_univ V) (fun _ _ _=>sq_nonneg _)

/-- The first K positive sites, represented as units modulo a prime. -/
noncomputable def window (d K : ℕ) [Fact d.Prime] : Finset (U d) :=
  univ.filter (fun j => j.val.val ≤ K)

theorem window_card {d K : ℕ} [Fact d.Prime] (kd : K<d) : (window d K).card=K := by
  calc (window d K).card = (Icc 1 K).card := by
         apply card_bij (fun j _=>j.val.val)
         · intro j hj
           exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero ((ZMod.val_eq_zero _).not.mpr j.ne_zero),(mem_filter.mp hj).2⟩
         · intro x _ y _ eq; exact Units.ext (ZMod.val_injective _ eq)
         · intro i hi
           obtain ⟨ip,ik⟩:=mem_Icc.mp hi
           have val : (i:ZMod d).val=i := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (ik.trans_lt kd)]
           have nz : (i:ZMod d) ≠0 := by intro h; rw [h,ZMod.val_zero] at val; omega
           exact ⟨Units.mk0 (i:ZMod d) nz,mem_filter.mpr ⟨mem_univ _,by simpa only [Units.val_mk0,val] using ik⟩,val⟩
       _ = K := by simp

/-- Equality in the half-energy bound holds for every public product over
the complete first half when the prime is three modulo four. -/
theorem full_half_three {d : ℕ} [prime : Fact d.Prime] (three : d%4=3) (r : U d) :
    2*shortfall r (window d (d/2)) = energy d := by
  obtain ⟨V,sz,val⟩:=paired three r (window d (d/2)) (fun _ hj=>(mem_filter.mp hj).2)
  have cap := prime.out.one_lt
  rw [window_card (by omega)] at sz
  have full : V=univ := by
    apply eq_of_subset_of_card_le (subset_univ V)
    rw [card_univ,ZMod.card_units_eq_totient,Nat.totient_prime prime.out,sz]; omega
  rw [←val,full]; rfl

/-- A direct transfer of any explicit upper bound on the doubled-error
mean square. The published asymptotic provides such bounds for sufficiently
large primes. No external premise is needed in the exact identities. -/
theorem interval_transfer {d K : ℕ} [prime : Fact d.Prime] (r : U d) (half : K≤d/2)
    {B : ℤ} (estimate : energy d≤B) :
    (K:ℤ)*(d-1:ℤ)^2-B ≤ 2*(separations r (window d K):ℤ) ∧
      2*(separations r (window d K):ℤ) ≤ (K:ℤ)*(d-1:ℤ)^2 := by
  have dp:=prime.out.pos
  have bounds:=shortfall_bounds r (window d K) (fun j hj=>(mem_filter.mp hj).2.trans half)
  rw [shortfall,window_card (by omega),ZMod.card_units_eq_totient,Nat.totient_prime prime.out,
    Nat.cast_sub (by omega : 1≤d),Nat.cast_one] at bounds
  omega

end PrimeFactors.OddPrefixLehmerPopulation
