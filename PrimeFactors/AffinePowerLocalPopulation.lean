import PrimeFactors.AffineExponentLanes
import PrimeFactors.LocalFermatCollisionPopulation

/-! A finite population budget for public power exponents whose local
divisibility conditions leave one residue class for the partner prime. -/

namespace PrimeFactors.AffinePowerLocalPopulation

open Finset MixedPrefixSample AffineExponentLanes RationalFermatPassPopulation
open private prime_props eligible_props from PrimeFactors.SingleBasePopulation
open private largeDivisors divisor_budget cells from PrimeFactors.RationalFermatPassPopulation
open private lane lane_mem lane_card from PrimeFactors.CommonPredecessorTail
open scoped Classical

set_option exponentiation.threshold 8192

private noncomputable def partners (E : ℕ → ℕ) (d : ℕ) := primes.filter fun q =>
  ∃ p∈primes, d∣p-1 ∧ d∣E (p*q)

private theorem interval {p : ℕ} (h : p∈primes) : X≤p ∧ p<2*X :=
  mem_Ico.mp (mem_filter.mp h).1

attribute [local irreducible] primes eligible X

private theorem partner_count {E : ℕ → ℕ} (single : OneLane E) {d : ℕ} (dp : 0<d) (du : d≤2*X) :
    (partners E d).card ≤ 2*((2*X)/d) := by
  have maps (q : ℕ) (hq : q∈partners E d) : q/d ∈ range ((2*X)/d+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (interval (mem_filter.mp hq).1).2.le))
  have inj : Set.InjOn (·/d) (partners E d) := by
    rintro q hq q' hq' eq
    obtain ⟨qm,p,pm,d1,e1⟩ := mem_filter.mp hq
    obtain ⟨qm',p',pm',d2,e2⟩ := mem_filter.mp hq'
    have same := single dp (interval pm).1 (interval qm).1 (interval pm').1 (interval qm').1 d1 d2 e1 e2
    have x := Nat.mod_add_div q d
    change q%d=q'%d at same
    change q/d=q'/d at eq
    rw [same,eq,Nat.mod_add_div] at x
    exact x.symm
  have count := card_le_card_of_injOn (·/d) maps inj
  rw [card_range] at count
  have pos := Nat.div_pos du dp
  omega

/-- The factor 2 accounts for rounding an interval into quotient blocks. -/
def PartnerBound (E w : ℕ → ℕ) : Prop := ∀ {d : ℕ}, 0<d → d≤2*X →
  (partners E d).card ≤ 2*(w d*((2*X)/d))

/-- A list of modular partner residues suffices, even if some listed residues
are never reached by an actual pair of primes. -/
theorem of_residues {E w : ℕ → ℕ} (allowed : ℕ → Finset ℕ)
    (cover : ∀ {p q d}, p∈primes → q∈primes → 0<d → d∣p-1 → d∣E (p*q) → q%d∈allowed d)
    (budget : ∀ {d}, 0<d → (allowed d).card ≤ w d) : PartnerBound E w := by
  intro d dp du
  let f (q : ℕ) := (q/d,q%d)
  have maps (q : ℕ) (hq : q∈partners E d) :
      f q∈range ((2*X)/d+1) ×ˢ allowed d := by
    obtain ⟨qm,p,pm,h1,h2⟩ := mem_filter.mp hq
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (interval qm).2.le)),
      cover pm qm dp h1 h2⟩
  have inj : Function.Injective f := by
    intro x y h
    have e1 : x/d=y/d := congrArg Prod.fst h
    have e2 : x%d=y%d := congrArg Prod.snd h
    have eq := Nat.mod_add_div x d
    rwa [e1,e2,Nat.mod_add_div,eq_comm] at eq
  have h := card_le_card_of_injOn f maps inj.injOn
  rw [card_product,card_range] at h
  have divpos := Nat.div_pos du dp
  exact h.trans ((Nat.mul_le_mul (show 2*X/d+1≤2*(2*X/d) by omega) (budget dp)).trans_eq (by ring))

private noncomputable abbrev orderedPairs := primes ×ˢ primes
private theorem ordered_mem {z : ℕ×ℕ} : z∈orderedPairs ↔ z.1∈primes ∧ z.2∈primes :=
  Finset.mem_product

private def period (E : ℕ → ℕ) (z : ℕ×ℕ) := (z.1-1).gcd (E (z.1*z.2))
private noncomputable def tail (E : ℕ → ℕ) (T : ℕ) := orderedPairs.filter fun z => T < period E z
private noncomputable def leftHits (E : ℕ → ℕ) (a b : ℕ) := orderedPairs.filter fun z =>
  a^(E (z.1*z.2)) ≡ b^(E (z.1*z.2)) [MOD z.1]

private theorem tail_mem {E : ℕ → ℕ} {T : ℕ} {z : ℕ×ℕ} (h : z∈tail E T) :
    z∈orderedPairs ∧ T<period E z := mem_filter.mp h

attribute [local irreducible] tail
private theorem weighted_tail {E w : ℕ → ℕ} (bound : PartnerBound E w) (T : ℕ) :
    (tail E T).card ≤ 2*∑ i∈range (2*X), w (T+i+1)*((2*X)/(T+i+1))^2 := by
  let U := 2*X
  let box (d : ℕ) := if d≤U then lane Nat.succ U d ×ˢ partners E d else ∅
  have sub : tail E T ⊆ (range U).biUnion fun i => box (T+i+1) := by
    intro z hz
    have both := (tail_mem hz).1
    have lg := (tail_mem hz).2
    have pm : z.1∈primes := (ordered_mem.mp both).1
    have qm : z.2∈primes := (ordered_mem.mp both).2
    have pp : z.1.Prime := (prime_props pm).2.2
    have pu : z.1-1≤2*X := (prime_props pm).2.1
    let d := period E z
    have xp := Nat.sub_pos_of_lt pp.one_lt
    have du : d≤U := (Nat.gcd_le_left _ xp).trans pu
    have dp : 0<d := Nat.gcd_pos_of_pos_left _ xp
    let i := d-(T+1)
    have hi : T+i+1=d := by change T<d at lg; dsimp [i]; omega
    refine mem_biUnion.mpr ⟨i,mem_range.mpr (by dsimp [i]; omega),?_⟩
    simp only [hi,box,if_pos du]
    refine mem_product.mpr ⟨?_,mem_filter.mpr ⟨qm,z.1,pm,Nat.gcd_dvd_left ..,Nat.gcd_dvd_right ..⟩⟩
    simpa only [show (z.1-1).succ=z.1 by omega] using lane_mem Nat.succ xp pu dp
      (Nat.gcd_dvd_left (z.1-1) (E (z.1*z.2)))
  have box_bound {d : ℕ} (dp : 0<d) : (box d).card≤2*(w d*(U/d)^2) := by
    by_cases du : d≤U
    · simp only [box,if_pos du,card_product]
      exact (Nat.mul_le_mul (lane_card ..) (bound dp du)).trans_eq (by ring)
    · simp [box,du]
  rw [mul_sum]
  exact (card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_sum (fun i _ => box_bound (d:=T+i+1) (by omega))))

private theorem small_count {E w : ℕ → ℕ} (lanes : PartnerBound E w) {a b B T t : ℕ} (tpow : 0<t)
    (bp : 0<b) (ba : b<a) (cap : a≤2^B) (small : 2^B≤X) (tu : T≤2*X) :
    (leftHits (fun n => t*E n) a b \ tail E T).card ≤ (∑ d∈Icc 1 T, w d)*(2*((B*t)*(2*X)/1023)) := by
  let D (d : ℕ) := largeDivisors ((a^t)^d-(b^t)^d)
  have ba' := Nat.pow_lt_pow_left ba tpow.ne'
  have cap' : a^t≤2^(B*t) := (Nat.pow_le_pow_left cap t).trans_eq (pow_mul ..).symm
  let box (d : ℕ) := D d ×ˢ partners E d
  have sub : leftHits (fun n => t*E n) a b \ tail E T ⊆ (Icc 1 T).biUnion box := by
    intro z hz
    obtain ⟨hit,out⟩ := mem_sdiff.mp hz
    obtain ⟨both,test⟩ := mem_filter.mp hit
    have pm : z.1∈primes := (ordered_mem.mp both).1
    have qm : z.2∈primes := (ordered_mem.mp both).2
    obtain ⟨pl,_,pp⟩ := prime_props pm
    let d := period E z
    have dp : 0<d := Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt pp.one_lt)
    have bound : d≤T := le_of_not_gt fun h => out (by unfold tail; exact mem_filter.mpr ⟨both,h⟩)
    have cop {v : ℕ} (pos : 0<v) (lim : v≤a) : v.Coprime z.1 :=
      (pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos (by omega))).symm
    have test' : (a^t)^(E (z.1*z.2)) ≡ (b^t)^(E (z.1*z.2)) [MOD z.1] := by
      simpa only [←pow_mul] using test
    have dvd := LocalFermatCollisionPopulation.reduced_divisor pp ((cop (bp.trans ba) le_rfl).pow_left t)
      ((cop bp ba.le).pow_left t) ba'.le test'
    have pos := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left ba' dp.ne')
    exact mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨dp,bound⟩,mem_product.mpr
      ⟨mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,dvd,pos.ne'⟩,by omega⟩,
       mem_filter.mpr ⟨qm,z.1,pm,Nat.gcd_dvd_left ..,Nat.gcd_dvd_right ..⟩⟩⟩
  have box_bound (d : ℕ) (hd : d∈Icc 1 T) : (box d).card≤w d*(2*((B*t)*(2*X)/1023)) := by
    obtain ⟨dp,dt⟩ := mem_Icc.mp hd
    have budget := divisor_budget (pow_pos bp t) ba' cap' dp
    have one : (D d).card*((2*X)/d) ≤ (B*t)*(2*X)/1023 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0<1023)).mpr
      calc
        _ = ((D d).card*1023)*((2*X)/d) := by ring
        _ ≤ ((B*t)*d)*((2*X)/d) := Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le (by decide)).mp budget)
        _ = (B*t)*(d*((2*X)/d)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le ..)
    rw [show (box d).card = (D d).card*(partners E d).card by simp only [box,card_product]]
    exact (Nat.mul_le_mul_left _ (lanes dp (dt.trans tu))).trans
      (by
        calc
          _ = (w d*2)*((D d).card*((2*X)/d)) := by ring
          _ ≤ (w d*2)*((B*t)*(2*X)/1023) := Nat.mul_le_mul_left _ one
          _ = _ := by ring)
  calc
    _ ≤ _ := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ d ∈ Icc 1 T, w d*(2*((B*t)*(2*X)/1023)) := sum_le_sum box_bound
    _ = _ := (sum_mul ..).symm

noncomputable def hitProducts (E : ℕ → ℕ) (B : ℕ) := eligible.filter fun z =>
  ∃ a b : ℕ, 0<b ∧ b<a ∧ a≤2^B ∧
    (a^(E (z.1*z.2)) ≡ b^(E (z.1*z.2)) [MOD z.1] ∨ a^(E (z.1*z.2)) ≡ b^(E (z.1*z.2)) [MOD z.2])

/-- Every ratio shares the large-period tail and the two orientations cover
both primes in a sorted eligible product. -/
theorem weighted_budget (E w : ℕ → ℕ) (lanes : PartnerBound E w) {B T t : ℕ}
    (tpow : 0<t) (small : 2^B≤X) (tu : T≤2*X) :
    (hitProducts (fun n => t*E n) B).card ≤ 2*((2^B)^2*
      ((∑ d∈Icc 1 T, w d)*(2*((B*t)*(2*X)/1023))) +
      2*∑ i∈range (2*X), w (T+i+1)*((2*X)/(T+i+1))^2) := by
  let L := (ratioMenu B).biUnion fun z => leftHits (fun n => t*E n) z.1 z.2
  have sub : hitProducts (fun n => t*E n) B ⊆ L ∪ L.image Prod.swap := by
    intro z hz
    obtain ⟨el,a,b,bp,ba,cap,hit⟩ := mem_filter.mp hz
    obtain ⟨pm,qm,_⟩ := eligible_props el
    have label : (a,b)∈ratioMenu B := mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨bp.trans ba,cap⟩,mem_Icc.mpr ⟨bp,ba.le.trans cap⟩⟩,ba⟩
    rcases hit with left|right
    · exact mem_union_left _ (mem_biUnion.mpr ⟨(a,b),label,mem_filter.mpr ⟨mem_product.mpr ⟨pm,qm⟩,left⟩⟩)
    · rw [Nat.mul_comm z.1 z.2] at right
      exact mem_union_right _ (mem_image.mpr ⟨z.swap,mem_biUnion.mpr
        ⟨(a,b),label,mem_filter.mpr ⟨mem_product.mpr ⟨qm,pm⟩,right⟩⟩,rfl⟩)
  have both : (hitProducts (fun n => t*E n) B).card ≤ 2*L.card := by
    exact (card_le_card sub).trans ((card_union_le ..).trans (by have := card_image_le (s:=L) (f:=Prod.swap); omega))
  have one : L.card ≤ (2^B)^2*((∑ d∈Icc 1 T, w d)*(2*((B*t)*(2*X)/1023))) + (tail E T).card := by
    apply (menu_with_common_tail (ratioMenu B) (fun z => leftHits (fun n => t*E n) z.1 z.2) _ _ ?_).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (cells B)) _)
    intro z hz
    obtain ⟨pair,ba⟩ := mem_filter.mp hz
    obtain ⟨a,b⟩ := mem_product.mp pair
    exact small_count lanes tpow (mem_Icc.mp b).1 ba (mem_Icc.mp a).2 small tu
  exact both.trans (Nat.mul_le_mul_left 2 (one.trans (Nat.add_le_add_left (weighted_tail lanes T) _)))

/-- A head count and a floor-square tail suffice for any modular lane weights. -/
theorem weighted_cutoff_budget (E w : ℕ → ℕ) (lanes : PartnerBound E w) {B T t H D : ℕ}
    (tpow : 0<t) (small : 2^B≤X) (tu : T≤2*X)
    (head : (∑ d∈Icc 1 T, w d) ≤ H*T)
    (tail : T*(∑ i∈range (2*X), w (T+i+1)*((2*X)/(T+i+1))^2) ≤ D*(2*X)^2) :
    T*(hitProducts (fun n => t*E n) B).card ≤
      2*((2^B)^2*H*T^2*(2*((B*t)*(2*X)/1023)) + 2*D*(2*X)^2) := by
  have budget := Nat.mul_le_mul_left T (weighted_budget E w lanes tpow small tu)
  have first := Nat.mul_le_mul_right ((2^B)^2*T*(2*((B*t)*(2*X)/1023))) head
  exact budget.trans (by nlinarith only [first,tail])

/-- For a single partner residue the sum of the floor-square tail telescopes. -/
theorem scaled_two_sided_budget (E : ℕ → ℕ) (lanes : OneLane E) {B T t : ℕ}
    (tpow : 0<t) (small : 2^B≤X) (tp : 0<T) (tu : T≤2*X) :
    T*(hitProducts (fun n => t*E n) B).card ≤
      2*((2^B)^2*T^2*(2*((B*t)*(2*X)/1023)) + 2*(2*X)^2) := by
  have w : PartnerBound E (fun _ => 1) := fun dp du => by simpa using partner_count lanes dp du
  have h := weighted_budget E _ w tpow small tu
  simp only [one_mul,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_one] at h
  have tail := CommonPredecessorTail.floor_square_tail tp (2*X)
  exact (Nat.mul_le_mul_left T h).trans (by nlinarith only [tail])

theorem two_sided_budget (E : ℕ → ℕ) (lanes : OneLane E) {B T : ℕ}
    (small : 2^B≤X) (tp : 0<T) (tu : T≤2*X) :
    T*(hitProducts E B).card ≤
      2*((2^B)^2*T^2*(2*(B*(2*X)/1023)) + 2*(2*X)^2) := by
  simpa only [one_mul,mul_one] using scaled_two_sided_budget E lanes (t:=1) (by decide) small tp tu

end PrimeFactors.AffinePowerLocalPopulation
