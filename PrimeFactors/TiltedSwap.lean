import PrimeFactors.TiltedPivotBudget
import PrimeFactors.TiltedClipping

/-! Drop 17 and 41 from the earlier squarefree modulus and add 311.
Fewer starting rows must cover longer intervals. -/
namespace PrimeFactors.TiltedSwap
open TiltedPrimes TiltedStripping TiltedBSGS
open TiltedPrefix (validAt chargeAt Block previous)
open TiltedPivotBudget (profiles checkCellsFor)
open private PrimeFactors.TiltedDeterministic.list_length from PrimeFactors.TiltedDeterministic
set_option exponentiation.threshold 4096
set_option maxRecDepth 10000

noncomputable def selected : List ℕ := [
  311,307,293,283,281,277,271,269,263,257,251,241,239,233,
  229,227,223,211,199,197,193,191,181,179,173,167,163,157,
  151,149,139,137,131,127,113,109,107,103,101,97,89,83,
  79,73,71,67,61,59,53,47,43,37,31,29,23,19]
noncomputable def atoms : List ℕ := selected ++ [13,11,7,5]
noncomputable def stride : List ℕ := [2,2,2,3] ++ atoms ++ atoms
noncomputable def factors (h : ℕ) := stride ++ h.primeFactorsList

abbrev base : ℕ := 2^394
abbrev modulus : ℕ := 46660439970123896342058497614909673093385270425846333280364422433287621354321077451349232267917244318433161221248649505435
abbrev radius : ℕ := 2957842540501138739434863268048271414110903396459027678291982
abbrev height : ℕ := 10481391298326190106364601163112269453154324565756491171678281452083573098291995612945533846951804410843949248044268762702608
abbrev period : ℕ := 9322765228795983285126572950031902715961092992177089566506378108548975295568646843426420033549898964721910333915814087
abbrev duration : ℕ := 2248560
abbrev limit : ℕ := 2^413
abbrev units : ℕ := 14761387695323507828799955923141059437240540689522075559453265321596592378514736239459467754154418503680000000000000000000
abbrev outputs : ℕ := 7380693847661753914399977961570529718620270344761037779726632660798296189257368119729733877077209251840576460752303423488

set_option maxHeartbeats 800000 in
theorem shape :
    atoms.prod = modulus ∧ atoms.Nodup ∧ atoms.length = 60 ∧
    (∀ p ∈ atoms, Nat.Prime p ∧ p ≠ 2) ∧
    (atoms.map (fun p => p-1)).prod = units ∧
    (atoms.map (fun p => p-1)).sum = 8770 ∧
    modulus * (17*41) = TiltedNested.modulus * 311 ∧
    stride.prod = 24*modulus^2 ∧ stride.length = 124 := by
  decide +kernel

/-- Pairwise coprimality is checked independently of the size of the product. -/
theorem list_units (L : List ℕ) (pr : ∀ p ∈ L, Nat.Prime p ∧ p ≠ 2)
    (distinct : L.Nodup) :
    L.Pairwise Nat.Coprime ∧ L.prod.totient = (L.map (fun p => p-1)).prod := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp distinct
    have pp := (pr p (by simp)).1
    have sub : ∀ q ∈ L, Nat.Prime q ∧ q ≠ 2 := fun q h => pr q (List.mem_cons_of_mem _ h)
    obtain ⟨co,phi⟩ := ih sub nd
    have all : ∀ q ∈ L, p.Coprime q := by
      intro q h
      exact (Nat.coprime_primes pp (sub q h).1).mpr (by rintro rfl; contradiction)
    refine ⟨List.pairwise_cons.mpr ⟨all,co⟩,?_⟩
    rw [List.prod_cons,Nat.totient_mul (Nat.coprime_list_prod_right_iff.mpr all),
      Nat.totient_prime pp, phi, List.map_cons,List.prod_cons]

noncomputable def original := TiltedPivotBudget.selected ++ [17,13,11,7,5]

set_option maxHeartbeats 800000 in
/-- Every input has fewer than 48.44% as many starting lanes after
the swap. We compare even the new all-ties allowance against the
old no-tie count, so no relation between the two tie tests is needed. -/
theorem starting {N : (ZMod modulus)ˣ} {old : (ZMod TiltedNested.modulus)ˣ}
    {A : ℕ} (target : (A:ZMod modulus) = N) (earlier : (A:ZMod TiltedNested.modulus) = old) :
    (TiltedOrbits.kept atoms N).card ≤ outputs ∧
    10000*outputs < 4844*(TiltedOrbits.kept original old).card := by
  obtain ⟨prod,nd,len,pr,unitCount,_⟩ := shape
  obtain ⟨co,phi⟩ := list_units atoms pr nd
  rw [prod,unitCount] at phi
  have count := TiltedOrbits.count_cases co prod pr target
  rw [phi,len] at count
  have cap : 2*outputs = units+2^60 := by decide +kernel
  have oldData : original.prod = TiltedNested.modulus ∧ original.Nodup ∧
      (∀ r ∈ original, Nat.Prime r ∧ r ≠ 2) ∧
      20000*outputs < 4844*(original.map (fun p => p-1)).prod := by decide +kernel
  obtain ⟨oldProd,oldNd,oldPr,ineq⟩ := oldData
  obtain ⟨oldCo,oldPhi⟩ := list_units original oldPr oldNd
  rw [oldProd] at oldPhi
  have oldCount := TiltedOrbits.count oldCo oldProd earlier
  rw [oldPhi] at oldCount
  constructor <;> omega

theorem geometry :
    16*(radius-1)^2 < 3*modulus ∧ 3*modulus ≤ 16*radius^2 ∧
    6*modulus < radius*(32*radius+2) ∧ 4*radius < 12*modulus ∧
    24*radius < modulus ∧ 65*(6*modulus)^2 < 2^820 ∧
    103*radius*2^1024 < 50*(24*modulus^2)*(2*height-1) ∧
    (2*height+2*period-3)/period = duration ∧
    2*height+period-2 ≤ duration*period ∧ duration*period < limit := by
  decide +kernel

theorem factors_spec {h : ℕ} (pos : 0 < h) (small : h ≤ limit) :
    (factors h).prod = 24*modulus^2*h ∧ (∀ r ∈ factors h, Nat.Prime r) ∧
    (factors h).length ≤ 537 ∧ h.sqrt < 2^207 := by
  obtain ⟨_,_,_,pr,_,_,_,prod,len⟩ := shape
  have pm : ∀ r ∈ h.primeFactorsList, Nat.Prime r :=
    fun _ hr => Nat.prime_of_mem_primeFactorsList hr
  have sz := PrimeFactors.TiltedDeterministic.list_length _ pm
  rw [Nat.prod_primeFactorsList pos.ne'] at sz
  have short : h.primeFactorsList.length ≤ 413 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (sz.trans small)
  unfold factors
  refine ⟨?_,?_,?_,Nat.sqrt_lt.mpr (small.trans_lt (by decide +kernel))⟩
  · rw [List.prod_append,prod,Nat.prod_primeFactorsList pos.ne']
  · intro r hr
    simp only [stride,List.mem_append] at hr
    have low : ∀ u ∈ ([2,2,2,3] : List ℕ), Nat.Prime u := by decide
    rcases hr with ((h|h)|h)|h
    · exact low _ h
    · exact (pr _ h).1
    · exact (pr _ h).1
    · exact pm _ h
  · rw [List.length_append,len]
    omega

theorem selection :
    limit = (2^207)*(2^206) ∧ limit = 2*(2^412) ∧
    bases.card*(2^207+2^206) < 2^217 ∧ bases.card*537 = 241650 ∧
    bases.card*2^207 < 2^216 := by
  rw [bases_card]
  decide +kernel

theorem returns {G : Type*} [Group G] (v : G) :
    (∃ j k, Hit v (2^207) (2^206) (2^412) j k) ↔
      ∃ h : ℕ, 0 < h ∧ h ≤ limit ∧ v^h = 1 := by
  rw [hit_iff (by decide +kernel) (selection.2.1.symm.trans selection.1).le,← selection.2.1]

theorem alternatives {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (width : 2^1023 ≤ p) (bp : p ≤ 2^1024) (bq : q ≤ 2^1024)
    (u : ℕ → (ZMod (p*q))ˣ) (lift : ∀ a ∈ bases, (u a : ZMod (p*q)) = (a : ZMod (p*q))) :
    let L := 24*modulus^2
    (∃ a ∈ bases, ¬∃ j k, Hit (u a ^ L) (2^207) (2^206) (2^412) j k) ∨
    (∃ a ∈ bases, ∃ h g : ℕ, 0 < h ∧ h ≤ limit ∧ (u a ^ L)^h = 1 ∧
      scan (u a) (L*h) (factors h) = .inl g ∧ 1 < g ∧ g < p*q ∧ g ∣ p*q) ∨
    ∃ h d : ℕ → ℕ, (∀ a ∈ bases, 0 < h a ∧ h a ≤ limit ∧ (u a ^ L)^(h a) = 1 ∧
      scan (u a) (L*h a) (factors (h a)) = .inr (d a)) ∧
      p+q ∈ sums (p*q) (bases.lcm d) (2^1025) ∧
      (sums (p*q) (bases.lcm d) (2^1025)).card ≤ 2^397 := by
  exact TiltedUnordered.alternativesAt (L := 24*modulus^2) (lim := limit) factors
    (fun _ pos small => ⟨(factors_spec pos small).1, (factors_spec pos small).2.1⟩)
    returns hp hq ne width bp bq u lift

noncomputable def plan : List Block :=
  -- BEGIN GROUPS
  [(3, 332061, 3142669799474, 1),
   (4, 1271214, 595937987193, 2),
   (5, 4517516, 53733968453, 14),
   (6, 13137954, 4272350557, 86),
   (7, 32153087, 284687657, 521),
   (8, 67581061, 17038838, 3051),
   (9, 123896907, 866284, 18281),
   (10, 200545050, 39616, 107075),
   (11, 289424178, 1689, 562140),
   (56, 3236736971, 99, 2248560)]
  -- END GROUPS

theorem cells :
    selected.prod = period ∧ period < base-1 ∧
    profiles 1 selected = (period,period) ∧
    checkCellsFor base period (profiles base selected).2 0 plan = true := by
  decide +kernel

theorem price :
    validAt duration 0 0 plan = true ∧
    chargeAt duration 0 plan * 2^360 = 19570379164891439492978735779670685826264558752782191919906379670239954258427281082532537483363082622082040121205859549184 ∧
    144*(chargeAt duration 0 plan * 2^360) < 10*previous ∧
    1000*chargeAt duration 0 plan <
      853*chargeAt TiltedSliceMass.duration 0 TiltedPivotBudget.plan := by
  decide +kernel

theorem toy :
    800000011*805000019 = 644000024055000209 ∧
    800000011 % 2431 = 1669 ∧
    93*800000011+15*805000019 = 59951993940+24*2431^2*187 := by
  decide +kernel

end PrimeFactors.TiltedSwap
