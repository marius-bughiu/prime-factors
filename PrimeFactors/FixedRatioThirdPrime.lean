import PrimeFactors.FixedRatioScreenedRank
import PrimeFactors.QuotientStripPrimeWheel

/-!
# Tests remaining after an additional prime in the fixed 3:2 trace row

At a product coprime to six, a trace label passes every 2- and 3-power factor-pair
test exactly when it is coprime to six. An additional prime l ≥ 5 admits at least
(l−1)/2 trace residues. The Chinese remainder theorem combines the two unit residues
modulo six with each allowed residue modulo l. Counting complete periods gives a
lower bound on the labels remaining through the true sum in ascending order.

The interval bound is elementary. The population theorem transfers the existing
middle and late rank counts under the finite Selberg and Chebyshev theta estimates.
Its prime selector may vary with the product and is fixed throughout that row.
-/

namespace PrimeFactors.FixedRatioThirdPrime
open Finset QuotientStripPrimeWheel FixedRatioScreenedRank
open scoped Classical
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

/-- A factor pair realizes both the product and the weighted sum modulo m. -/
def PairAt (m N : ℕ) (z : ℤ) : Prop :=
  ∃ x y : ZMod m, x*y=N ∧ 3*x+2*y=z

/-- All products of a modulus supported on 2,3 and one copy of the additional prime. -/
def compatible (N l : ℕ) (z : ℤ) : Prop :=
  ∀ m : ℕ, 0<m → (∀ p : ℕ, p.Prime → p∣m → p∣6) → PairAt (m*l) N z

private theorem cop_smooth {l m : ℕ} (hp : l.Prime) (big : 5≤l)
    (smooth : ∀ p : ℕ, p.Prime → p∣m → p∣6) : m.Coprime l := by
  have six : ¬l∣6 := by
    rw [show 6=2*3 by decide]
    intro h
    rcases hp.dvd_mul.mp h with h|h
    · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
    · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  exact (hp.coprime_iff_not_dvd.mpr (fun h => six (smooth _ hp h))).symm

/-- Factor-pair consistency at two coprime moduli is equivalent to consistency at their product. -/
theorem pair_crt {m l N : ℕ} {z : ℤ} (cop : m.Coprime l) :
    PairAt (m*l) N z ↔ PairAt m N z ∧ PairAt l N z := by
  let e := ZMod.chineseRemainder cop
  constructor
  · rintro ⟨x,y,hp,hs⟩
    have prod := congrArg e hp
    have sum := congrArg e hs
    simp only [map_mul,map_natCast,map_add,map_ofNat,map_intCast] at prod sum
    exact ⟨⟨(e x).1,(e y).1,congrArg Prod.fst prod,congrArg Prod.fst sum⟩,
      ⟨(e x).2,(e y).2,congrArg Prod.snd prod,congrArg Prod.snd sum⟩⟩
  · rintro ⟨⟨x,y,hp,hs⟩,⟨u,v,hq,ht⟩⟩
    refine ⟨e.symm (x,u),e.symm (y,v),e.injective ?_,e.injective ?_⟩
    · simp only [map_mul,map_natCast,e.apply_symm_apply]
      exact Prod.ext hp hq
    · simp only [map_add,map_mul,map_ofNat,map_intCast,e.apply_symm_apply]
      exact Prod.ext hs ht

/-- For a product coprime to six, the extra prime adds exactly its own factor-pair condition. -/
theorem compatible_iff {l N z : ℕ} (prime : l.Prime) (big : 5≤l) (np : N.Coprime 6) :
    compatible N l z ↔ z.Coprime 6 ∧ PairAt l N z := by
  have id_supp (p : ℕ) (_ : p.Prime) (d : p∣6) := d
  have six : Nat.Coprime 6 l := cop_smooth prime big id_supp
  constructor
  · intro all
    have combined := (pair_crt six).mp (all 6 (by decide) id_supp)
    refine ⟨(passes_iff np).mp ?_,combined.2⟩
    intro m mp supp
    have left := ((pair_crt (cop_smooth prime big supp)).mp (all m mp supp)).1
    simpa only [PairAt,Int.cast_natCast] using left
  · rintro ⟨cop,primePass⟩ m mp supp
    apply (pair_crt (cop_smooth prime big supp)).mpr
    refine ⟨?_,primePass⟩
    simpa only [PairAt,Int.cast_natCast] using ((passes_iff np).mpr cop m mp supp)

private noncomputable def six : Finset (ZMod 6) := {1,5}

private theorem six_iff (z : ℕ) : (z:ZMod 6)∈six ↔ z.Coprime 6 := by
  rw [unit_iff]
  simp only [six,mem_insert,mem_singleton]
  have h1 : (z:ZMod 6)=1 ↔ z%6=1 := by
    rw [← (ZMod.val_injective 6).eq_iff,ZMod.val_natCast]; rfl
  have h5 : (z:ZMod 6)=5 ↔ z%6=5 := by
    rw [← (ZMod.val_injective 6).eq_iff,ZMod.val_natCast]; rfl
  rw [h1,h5]

private theorem local_count {l N : ℕ} (prime : l.Prime) (big : 5≤l) :
    letI : Fact l.Prime := ⟨prime⟩
    (l-1)/2≤(menu l N 3 2).card := by
  letI : Fact l.Prime := ⟨prime⟩
  have t : ¬l∣3 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  by_cases unit : ¬l∣N
  · exact menu_size unit (Or.inl t)
  have n0 : (N:ZMod l)=0 := (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr (not_not.mp unit)
  have t0 : (3:ZMod l)≠0 := by
    exact mt ((ZMod.natCast_zmod_eq_zero_iff_dvd 3 l).mp) t
  have all : menu l N 3 2=univ := by
    apply eq_univ_of_forall
    intro r
    refine mem_filter.mpr ⟨mem_univ _,r/3,0,by simp [n0],?_⟩
    simpa using mul_div_cancel₀ r t0
  rw [all,card_univ,ZMod.card]
  omega

/-- Labels in a closed interval that pass all the joint factor-pair tests. -/
noncomputable def kept (N l : ℕ) (lo hi : ℤ) := (Icc lo hi).filter (compatible N l)

/-- Every complete 6l-period contains at least l-1 distinct retained labels.
This applies at every choice of precision for the 2- and 3-power tests. -/
theorem full_periods {N l : ℕ} (prime : l.Prime) (big : 5≤l) (np : N.Coprime 6)
    {lo hi : ℤ} (lp : 0≤lo) :
    (Icc lo hi).card/(6*l)*(l-1)≤(kept N l lo hi).card := by
  letI : Fact l.Prime := ⟨prime⟩
  have cop : Nat.Coprime 6 l := cop_smooth prime big (fun _ _ d => d)
  let e := ZMod.chineseRemainder cop
  let good := (six ×ˢ menu l N 3 2).map e.symm.toEquiv.toEmbedding
  have card : good.card = 2*(menu l N 3 2).card := by
    rw [show good.card=(six ×ˢ menu l N 3 2).card by exact card_map ..,card_product]
    exact congrArg (· * (menu l N 3 2).card) (by decide : six.card=2)
  have sub : (Icc lo hi).filter (fun z : ℤ => (z:ZMod (6*l))∈good)⊆kept N l lo hi := by
    intro z zm
    obtain ⟨bounds,witness⟩ := mem_filter.mp zm
    have nonneg := lp.trans (mem_Icc.mp bounds).1
    let k := z.toNat
    have kz : (k:ℤ)=z := Int.toNat_of_nonneg nonneg
    obtain ⟨r,rm,same⟩ := mem_map.mp witness
    change e.symm r = (z:ZMod (6*l)) at same
    have both : r=((k:ZMod 6),(k:ZMod l)) := by
      apply_fun e at same
      simpa only [e.apply_symm_apply,←kz,map_intCast,Int.cast_natCast,map_natCast] using same
    rw [both] at rm
    obtain ⟨unit,odd⟩ := mem_product.mp rm
    obtain ⟨x,y,prod,sum⟩ := (mem_filter.mp odd).2
    refine mem_filter.mpr ⟨bounds,kz ▸ (compatible_iff prime big np).mpr ⟨(six_iff _).mp unit,?_⟩⟩
    exact ⟨x,y,prod,by simpa only [Int.cast_natCast,Nat.cast_ofNat] using sum⟩
  have blocks := interval_menu lo hi good
  rw [card] at blocks
  have pop := local_count (N:=N) prime big
  obtain ⟨n,oe⟩ := prime.odd_of_ne_two (by omega)
  have pair : l-1≤2*(menu l N 3 2).card := by omega
  exact (Nat.mul_le_mul_left _ pair).trans (blocks.trans (card_le_card sub))

private theorem large_cut {R T l : ℕ} (lp : 31≤l) (lt : l≤1021)
    (capacity : 6*31*T+6*30*1021 ≤ 30*R) : T≤(R/(6*l))*(l-1) := by
  let k := R/(6*l)
  have d : 0<6*l := by omega
  have part := Nat.mod_add_div R (6*l)
  have tail := Nat.mod_lt R d
  change R%(6*l) + 6*l*k = R at part
  have mass := Nat.mul_le_mul_left k (show 30*l≤31*(l-1) by omega)
  change T ≤ k*(l-1)
  nlinarith only [part,tail,capacity,lt,mass]

private theorem finite_cut {l : ℕ} (lp : 5≤l) (lt : l≤1021) :
    6824≤(51201/(6*l))*(l-1) ∧ 69904≤(524289/(6*l))*(l-1) := by
  by_cases large : 31≤l
  · exact ⟨large_cut large lt (by decide),large_cut large lt (by decide)⟩
  · have upper : l≤30 := by omega
    clear lt large
    interval_cases l <;> decide

open QuotientStripFixedRationalPrimeBand FixedRatioRankPopulation
attribute [local irreducible] hits FixedRatioRankPopulation.slice MixedPrefixSample.eligible MixedPrefixSample.primes

/-- The selected prime may vary with the public product. Testing order remains ascending. -/
noncomputable def work (choose : ℕ→ℕ) (p q w : ℕ) :=
  let z := 3*p+2*q
  let r := (FixedRatioBandRanks.position p q w).toNat
  (kept (p*q) (choose (p*q)) ((z+1-r:ℕ):ℤ) z).card

/-- Directly covered prime pairs with at least T surviving labels through the true sum, inclusive. -/
noncomputable def event (choose : ℕ→ℕ) (w T : ℕ) :=
  (hits w).filter fun t => T≤work choose t.1 t.2 w

private theorem transfer {choose : ℕ→ℕ} {w L H T : ℕ} (cap : H≤10^6)
    (prime : ∀ N, (choose N).Prime) (size : ∀ N, 5≤choose N ∧ choose N≤1021)
    (tests : ∀ l, 5≤l → l≤1021 → T≤((L+1)/(6*l))*(l-1)) :
    slice w L H⊆event choose w T := by
  rintro ⟨p,q⟩ h
  obtain ⟨hit,low,high⟩ := mem_slice.mp h
  obtain ⟨large,np,_⟩ := FixedRatioScreenedRank.data hit
  let l := choose (p*q)
  let r := (FixedRatioBandRanks.position p q w).toNat
  let z := 3*p+2*q
  have lr : L+1≤r := by dsimp [r]; omega
  have rz : r≤z := by dsimp [r,z]; omega
  have count : (Icc ((z+1-r:ℕ):ℤ) (z:ℤ)).card=r := by
    rw [Int.card_Icc]
    omega
  obtain ⟨bound,top⟩ := size (p*q)
  have cost := full_periods (prime (p*q)) bound np (hi:=(z:ℤ)) (Int.natCast_nonneg (z+1-r))
  rw [count] at cost
  exact mem_filter.mpr ⟨hit,((tests l bound top).trans (Nat.mul_le_mul_right _ (Nat.div_le_div_right lr))).trans cost⟩

/-- On the middle and late populations, the bounds hold for every choice of extra
prime from 5 through 1021. The counts of prime pairs use the two stated estimates. -/
theorem population (E : MeanSquarePrimePartners.SelbergEstimate) (A : FixedRatioBandPopulationShare.RangeTable)
    (choose : ℕ→ℕ) (prime : ∀ N, (choose N).Prime) (size : ∀ N, 5≤choose N ∧ choose N≤1021)
    {w : ℕ} (width : w=5 ∨ w=15) :
    2^1517<(event choose w 6824).card ∧ 2^1518<(event choose 15 69904).card := by
  obtain ⟨_,_,middle,late⟩ := rank_counts_strong E A width
  exact ⟨middle.trans_le (card_le_card (transfer (by decide) prime size
    (fun l lp lt => (finite_cut lp lt).1))),
    late.trans_le (card_le_card (transfer (by decide) prime size
    (fun l lp lt => (finite_cut lp lt).2)))⟩

end PrimeFactors.FixedRatioThirdPrime
