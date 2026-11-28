import PrimeFactors.FixedRatioThirdPrime
import PrimeFactors.PersistentLocalSurvivors
import PrimeFactors.FixedRatioSquareOccurrences

/-! Counts of candidate sums passing every joint small-prime-power pair test. -/
namespace PrimeFactors.FixedRatioPersistentRanks
open Finset PersistentLocalSurvivors
open scoped Classical
set_option exponentiation.threshold 8192
set_option maxRecDepth 4096

def survives (C N z : ℕ) : Prop :=
  ∀ m : ℕ, 0<m → (∀ l : ℕ, l.Prime → l∣m → l≤C) → FixedRatioThirdPrime.PairAt m N z

theorem combine {C N z : ℕ} (powers : ∀ l∈smallPrimes C, ∀ e : ℕ, FixedRatioThirdPrime.PairAt (l^e) N z) : survives C N z := by
  intro m
  induction m using Nat.recOnPrimeCoprime with
  | h0 => omega
  | hp l e hp =>
    intro _ supp
    cases e with
    | zero => rw [pow_zero]; exact ⟨0,0,Subsingleton.elim _ _,Subsingleton.elim _ _⟩
    | succ e => exact powers l (mem_filter.mpr ⟨mem_range.mpr (by have := supp l hp (dvd_pow_self l (Nat.succ_ne_zero _)); omega),hp⟩) _
  | h a b ha hb cop ih jh =>
    intro _ supp
    apply (FixedRatioThirdPrime.pair_crt cop).mpr
    exact ⟨ih (by omega) (fun l hp h => supp l hp (h.trans (dvd_mul_right a b))),
      jh (by omega) (fun l hp h => supp l hp (h.trans (dvd_mul_left b a)))⟩

private theorem from_square {m N z : ℕ} (unit : (24:ℕ).Coprime m)
    (sq : IsSquare (((z:ℤ)^2-24*(N:ℤ):ℤ):ZMod m)) : FixedRatioThirdPrime.PairAt m N z := by
  have u24 := (ZMod.isUnit_iff_coprime 24 m).mpr unit
  have u6 := (ZMod.isUnit_iff_coprime 6 m).mpr (unit.of_dvd_left (by decide : 6∣24))
  have u4 := (ZMod.isUnit_iff_coprime 4 m).mpr (unit.of_dvd_left (by decide : 4∣24))
  have u2 := (ZMod.isUnit_iff_coprime 2 m).mpr (unit.of_dvd_left (by decide : 2∣24))
  obtain ⟨s,hs⟩ := sq
  push_cast at hs
  obtain ⟨a,ha⟩ := u6.exists_right_inv
  obtain ⟨b,hb⟩ := u4.exists_right_inv
  let x : ZMod m := a*(z+s)
  let y : ZMod m := b*(z-s)
  have xa : 6*x=z+s := by dsimp [x]; rw [←mul_assoc,show (6:ZMod m)*a=1 from ha,one_mul]
  have yb : 4*y=z-s := by dsimp [y]; rw [←mul_assoc,show (4:ZMod m)*b=1 from hb,one_mul]
  refine ⟨x,y,u24.mul_left_cancel ?_,u2.mul_left_cancel ?_⟩
  · calc
      (24:ZMod m)*(x*y) = (6*x)*(4*y) := by ring
      _ = 24*(N:ZMod m) := by rw [xa,yb]; linear_combination hs
  · push_cast
    change (2:ZMod m)*(3*x+2*y)=2*(z:ZMod m)
    linear_combination xa+yb

def minCount (l : ℕ) := if l∣6 then l-1 else (l-3)/2

private theorem lanes {l N : ℕ} (prime : l.Prime) (input : ¬l∣N) :
    ∃ A : Finset (ZMod l), minCount l≤A.card ∧ ∀ z : ℕ, (z:ZMod l)∈A → ∀ e : ℕ, FixedRatioThirdPrime.PairAt (l^e) N z := by
  classical
  letI : Fact l.Prime := ⟨prime⟩
  by_cases wt : l∣6
  · refine ⟨univ.erase 0,?_,?_⟩
    · simp [minCount,wt,card_erase_of_mem,ZMod.card]
    · intro z zm e
      have nz : ¬l∣z := fun d => (mem_erase.mp zm).1 ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr d)
      letI : NeZero (l^e) := ⟨(pow_pos prime.pos e).ne'⟩
      unfold FixedRatioThirdPrime.PairAt
      push_cast
      apply (QuotientStripWeightPrimes.exact_image (u:=3) (v:=2) (by decide)
        (fun p hp dvd => ((Nat.prime_dvd_prime_iff_eq hp prime).mp (hp.dvd_of_dvd_pow dvd)) ▸ wt)
        ((ZMod.isUnit_iff_coprime ..).mpr ((prime.coprime_iff_not_dvd.mpr input).symm.pow_right e))).mpr
      exact (ZMod.isUnit_iff_coprime ..).mpr ((prime.coprime_iff_not_dvd.mpr nz).symm.pow_right e)
  · have odd : l≠2 := fun h => wt (h ▸ (by decide))
    have nd : ¬l∣24 := fun h => wt (prime.dvd_of_dvd_pow (n:=3) (h.trans (by decide : 24∣6^3)))
    have nunit := (ZMod.natCast_zmod_eq_zero_iff_dvd (24*N) l).not.mpr
      (fun d => (prime.dvd_mul.mp d).elim nd input)
    refine ⟨regularLanes l ((24*N:ℕ):ZMod l),?_,?_⟩
    · simpa [minCount,wt] using regular_lane_count odd _ nunit
    · intro z zm e
      have h := regular_lane_lifts odd (24*N:ℕ) z (by exact_mod_cast nunit) (by exact_mod_cast zm) e
      apply from_square ((prime.coprime_iff_not_dvd.mpr nd).symm.pow_right e)
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using h

noncomputable def modulus (C : ℕ) := ∏ l∈smallPrimes C,l
noncomputable def perPeriod (C : ℕ) := ∏ l∈smallPrimes C,minCount l

/-- Any interval contains this many different labels consistent with a local factor
pair at every positive modulus whose prime divisors are at most C. -/
theorem interval (C start W N : ℕ) (unit : ∀ l∈smallPrimes C, ¬l∣N) :
    W/modulus C*perPeriod C≤Nat.card {j : Fin W // survives C N (start+j.val)} := by
  let I := {l // l∈smallPrimes C}
  have prime (i : I) : i.val.Prime := (mem_filter.mp i.property).2
  choose A count keep using (fun i : I => lanes (prime i) (unit _ i.property))
  have cop : Pairwise (fun i j : I => i.val.Coprime j.val) := by
    intro i j ne
    exact (Nat.coprime_primes (prime i) (prime j)).mpr (fun eq => ne (Subtype.ext eq))
  have full := full_period_product (fun i : I => i.val) (fun i => (prime i).pos) cop A start W
  rw [show (∏ i : I,i.val)=modulus C from (prod_subtype (smallPrimes C) (fun _ => Iff.rfl) id).symm] at full
  rw [show perPeriod C=(∏ i : I,minCount i.val) from prod_subtype (smallPrimes C) (fun _ => Iff.rfl) minCount]
  apply (Nat.mul_le_mul_left _ (prod_le_prod' (fun i _ => count i))).trans (full.trans ?_)
  apply Nat.card_le_card_of_injective
    (fun j => ⟨j.val,combine (fun l hm e => keep ⟨l,hm⟩ _ (j.property ⟨l,hm⟩) e)⟩)
  intro i j eq
  exact Subtype.ext (Subtype.mk.inj eq)

open QuotientStripFixedRationalPrimeBand FixedRatioRankPopulation
attribute [local irreducible] hits MixedPrefixSample.eligible MixedPrefixSample.primes MixedPrefixSample.sample FixedRatioBandRanks.position

def Wrong (w C p q : ℕ) :=
  let r := (FixedRatioBandRanks.position p q w).toNat
  {j : Fin (r-1) // survives C (p*q) (3*p+2*q+1-r+j.val)}

noncomputable def expensive (w C B : ℕ) := (hits w).filter fun t => B≤Nat.card (Wrong w C t.1 t.2)

theorem before_hit {p q w L T C : ℕ} (cut : C≤10^6-1) (member : (p,q)∈slice w L T) :
    L/modulus C*perPeriod C ≤ Nat.card (Wrong w C p q) := by
  obtain ⟨hm,lo,_⟩ := mem_slice.mp member
  obtain ⟨pp,qp,pq,_⟩ := hit_spec hm
  have big := (FixedRatioScreenedRank.data hm).1
  let r := (FixedRatioBandRanks.position p q w).toNat
  have nunit (l : ℕ) (mem : l∈smallPrimes C) : ¬l∣p*q := by
    obtain ⟨bound,lp⟩ := mem_filter.mp mem
    have small := mem_range.mp bound
    intro dvd
    rcases lp.dvd_mul.mp dvd with l1|l2
    · have same := (Nat.prime_dvd_prime_iff_eq lp pp).mp l1; omega
    · have same := (Nat.prime_dvd_prime_iff_eq lp qp).mp l2; omega
  exact (Nat.mul_le_mul_right _ (Nat.div_le_div_right (show L≤r-1 by dsimp [r]; omega))).trans
    (interval C (3*p+2*q+1-r) (r-1) (p*q) nunit)

/-- Every offset counted before the genuine label gives an integer
discriminant that fails the square test. -/
theorem nonsquare {p q w C : ℕ} (hm : (p,q)∈hits w) (width : w=5 ∨ w=15)
    (off : Wrong w C p q) :
    let z := 3*p+2*q+1-(FixedRatioBandRanks.position p q w).toNat+off.val.val
    ¬IsSquare ((z:ℤ)^2-24*(p*q:ℕ)) := by
  let a := 3*p+2*q
  let r := (FixedRatioBandRanks.position p q w).toNat
  have idx : off.val.val<r-1 := off.val.isLt
  let t := a+1-r+off.val.val
  change ¬IsSquare ((t:ℤ)^2-24*(p*q:ℕ))
  obtain ⟨pp,qp,pq,large,_⟩ := hit_spec hm
  have big := (FixedRatioScreenedRank.data hm).1
  have rk : 1≤r ∧ r≤1843200 := FixedRatioScreenedRank.raw_bounds (by omega) (by omega) hm
  have fit : r≤a := by dsimp [a]; omega
  have before : t<a := by dsimp [t]; omega
  have trueSum := mem_Icc.mp (true_label (by omega : w≤15) hm)
  have label : (t:ℤ)∈labels (p*q) w := by
    let lower := QuotientStripTraceWidth.lowerTrace (Real.sqrt ((p*q:ℕ):ℝ)) (3/2-radius w) (3/2+radius w) 3 2
    have pos : FixedRatioBandRanks.position p q w=(a:ℤ)-lower+1 := by unfold FixedRatioBandRanks.position; rfl
    have co : (r:ℤ)=(a:ℤ)-lower+1 := by dsimp only [r] at rk ⊢; omega
    have sub : ((a+1-r:ℕ):ℤ)=(a:ℤ)+1-r := by rw [Nat.cast_sub (by omega : r≤a+1)]; push_cast; rfl
    have tr : (t:ℤ)=(a:ℤ)+1-r+off.val.val := by dsimp only [t]; rw [Nat.cast_add,sub]
    apply mem_Icc.mpr
    constructor
    · change lower≤(t:ℤ)
      omega
    · exact (show (t:ℤ)≤(a:ℤ) by exact_mod_cast before.le).trans trueSum.2
  obtain ⟨pm,qm,_,_,_⟩ := MixedPrefixSample.mem_ordered.mp
    (mem_filter.mp (by simpa only [MixedPrefixSample.eligible,MixedPrefixSample.sample] using (mem_hits.mp hm).1)).1
  rw [MixedPrefixSample.primes,mem_filter,mem_Ico] at pm qm
  intro sq
  have eq := FixedRatioSquareOccurrences.unique_square pp qp pq (by omega)
    ((by decide +kernel : 25≤2^2047).trans large)
    (show 1<3/2-radius w by rcases width with rfl|rfl <;> norm_num [radius])
    (show 3/2-radius w≤3/2+radius w by rcases width with rfl|rfl <;> norm_num [radius])
    (show 3/2+radius w<9/4 by rcases width with rfl|rfl <;> norm_num [radius]) label sq
  exact (ne_of_lt (show (t:ℤ)<(a:ℤ) by exact_mod_cast before)) eq

theorem transfer {w L T C B : ℕ} (cap : C≤10^6-1) (cost : B≤L/modulus C*perPeriod C) :
    slice w L T⊆expensive w C B := by
  rintro ⟨p,q⟩ hm
  exact mem_filter.mpr ⟨(mem_slice.mp hm).1,cost.trans (before_hit cap hm)⟩

theorem counts (E : MeanSquarePrimePartners.SelbergEstimate) (A : FixedRatioBandPopulationShare.RangeTable)
    {w : ℕ} (width : w=5 ∨ w=15) :
    2^1517<(expensive w 11 352).card ∧ 2^1518<(expensive 15 11 3616).card ∧
    2^1517<(expensive w 13 80).card ∧ 2^1518<(expensive 15 13 1360).card := by
  obtain ⟨_,_,middle,late⟩ := rank_counts_strong E A width
  exact ⟨middle.trans_le (card_le_card (transfer (by decide) (by decide +kernel))),
    late.trans_le (card_le_card (transfer (by decide) (by decide +kernel))),
    middle.trans_le (card_le_card (transfer (by decide) (by decide +kernel))),
    late.trans_le (card_le_card (transfer (by decide) (by decide +kernel)))⟩

end PrimeFactors.FixedRatioPersistentRanks
