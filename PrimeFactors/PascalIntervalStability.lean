import PrimeFactors.PascalIntervalHistogram
import PrimeFactors.PascalIntervalMinimum
import PrimeFactors.PascalMenuPrimeCandidates
import PrimeFactors.PascalReadingSurvivors

/-! Deterministic discrepancy of Pascal candidate interval scores. -/
namespace PrimeFactors.PascalIntervalStability
open Finset PascalIntervalHistogram
open PascalFiveClassChooser (prime Local Vec)
open scoped Classical
set_option maxRecDepth 4096

private theorem floor_spread (lo hi m r s : ℕ) :
    |floors lo hi m r-floors lo hi m s|≤1 := by
  let a := ((hi:ℚ)-r)/m
  let b := ((lo:ℚ)-r)/m
  let c := ((hi:ℚ)-s)/m
  let d := ((lo:ℚ)-s)/m
  have e : a-b=c-d := by dsimp [a,b,c,d]; ring
  have bound : |(⌊a⌋-⌊b⌋)-(⌊c⌋-⌊d⌋)|≤1 := by
    have low : (-2:ℚ)<((⌊a⌋:ℤ):ℚ)-⌊b⌋-(⌊c⌋-⌊d⌋) := by
      linarith only [e,Int.lt_floor_add_one a,Int.floor_le b,Int.floor_le c,Int.lt_floor_add_one d]
    have hi : ((⌊a⌋:ℤ):ℚ)-⌊b⌋-(⌊c⌋-⌊d⌋)<2 := by
      linarith only [e,Int.floor_le a,Int.lt_floor_add_one b,Int.lt_floor_add_one c,Int.floor_le d]
    have l : (-2:ℤ)<(⌊a⌋-⌊b⌋)-(⌊c⌋-⌊d⌋) := by exact_mod_cast low
    have h : (⌊a⌋-⌊b⌋)-(⌊c⌋-⌊d⌋)<(2:ℤ) := by exact_mod_cast hi
    rw [abs_le]; omega
  change |max (⌊a⌋-⌊b⌋) 0-max (⌊c⌋-⌊d⌋) 0|≤1
  rw [abs_le] at bound ⊢
  omega

private theorem sieve_spread (lo hi m r s d : ℕ) (ps : List ℕ)
    (cop : m.Coprime d) (clean : ∀p∈ps,m.Coprime p) :
    |sieve (term lo hi m r) d ps-sieve (term lo hi m s) d ps|≤(2:ℤ)^ps.length := by
  induction ps generalizing d with
  | nil =>
    simp only [sieve,List.length_nil,pow_zero,term,cop.gcd_eq_one,Nat.modEq_one,dif_pos]
    exact floor_spread ..
  | cons p ps ih =>
    have cp := clean p (by simp)
    have tail (z) (hz : z∈ps) := clean z (List.mem_cons_of_mem _ hz)
    have lc := (cop.mul_right cp).of_dvd_right (Nat.lcm_dvd_mul d p)
    have a := ih d cop tail
    have b := ih (d.lcm p) lc tail
    simp only [sieve,List.length_cons,pow_succ]
    rw [abs_le] at a b ⊢
    constructor <;> linarith only [a.1,a.2,b.1,b.2]

private noncomputable def others (i : Fin 5) : List ℕ := ((List.finRange 5).erase i).map prime

private theorem misc : ∀i : Fin 5, (others i).length=4 ∧
    (prime i).Coprime 2 ∧ (∀j : Fin 5,prime j∈others i ↔ i≠j) ∧
    ∀z∈others i, (prime i*2).Coprime z ∧ 0<z := by decide +kernel

/-- All odd integers in the common interval that are coprime to the five-prime wheel. -/
noncomputable def candidates (lo hi : ℕ) : Finset ℕ :=
  (Ioc lo hi).filter fun z => z ≡ 1 [MOD 2] ∧ ∀j : Fin 5,¬prime j∣z

noncomputable def bucket (lo hi : ℕ) (i : Fin 5) (u : Local i) : ℕ :=
  ((candidates lo hi).filter fun z : ℕ => (z:ZMod (prime i))=u.val).card

private noncomputable def oddClass (i : Fin 5) (u : Local i) : ℕ :=
  Nat.chineseRemainder (misc i).2.1 u.val.val 1

private theorem bucket_eq (lo hi : ℕ) (i : Fin 5) (u : Local i) :
    (bucket lo hi i u:ℤ)=sieve (term lo hi (prime i*2) (oddClass i u)) 1 (others i) := by
  obtain ⟨_,two,other,clean⟩ := misc i
  have crt := (Nat.chineseRemainder two u.val.val 1).property
  change oddClass i u ≡ u.val.val [MOD prime i] ∧ oddClass i u ≡ 1 [MOD 2] at crt
  rw [histogram _ _ _ _ (Nat.mul_pos (Fact.out : (prime i).Prime).pos (by decide)) _
    (fun z hz => (clean z hz).2)]
  unfold bucket
  apply congrArg (fun S : Finset ℕ => (S.card:ℤ))
  ext z
  simp only [candidates,mem_filter]
  constructor
  · rintro ⟨⟨range,odd,unit⟩,res⟩
    have red : z ≡ u.val.val [MOD prime i] :=
      (ZMod.natCast_eq_natCast_iff ..).mp (res.trans (ZMod.natCast_zmod_val _).symm)
    refine ⟨range,(Nat.modEq_and_modEq_iff_modEq_mul two).mp ⟨red.trans crt.1.symm,odd.trans crt.2.symm⟩,?_⟩
    intro p hp
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    exact unit j
  · rintro ⟨range,cls,exclude⟩
    obtain ⟨red,odd⟩ := (Nat.modEq_and_modEq_iff_modEq_mul two).mpr cls
    have eq := ((ZMod.natCast_eq_natCast_iff ..).mpr (red.trans crt.1)).trans (ZMod.natCast_zmod_val _)
    refine ⟨⟨range,odd.trans crt.2,?_⟩,eq⟩
    intro j
    by_cases same : i=j
    · subst j
      exact fun dvd => u.ne_zero (eq.symm.trans ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr dvd))
    · exact exclude _ ((other j).mpr same)

/-- Each of the sixteen inclusion-exclusion leaves changes by at most one when
the unit residue changes. This holds for arbitrary interval endpoints. -/
theorem bucket_spread (lo hi : ℕ) (i : Fin 5) (u v : Local i) :
    |(bucket lo hi i u:ℤ)-bucket lo hi i v|≤16 := by
  rw [bucket_eq,bucket_eq]
  have h := sieve_spread lo hi (prime i*2) (oddClass i u) (oddClass i v) 1 (others i)
    (Nat.coprime_one_right _) (fun z hz => ((misc i).2.2.2 z hz).1)
  simpa only [(misc i).1] using h

/-- Partition the common input interval by its unit residue at any one menu prime. -/
theorem bucket_total (lo hi : ℕ) (i : Fin 5) :
    ∑u : Local i,bucket lo hi i u=(candidates lo hi).card := by
  let unit (z : ℕ) : Local i := if h : (z:ZMod (prime i))=0 then 1 else Units.mk0 _ h
  have nz {z} (h : z∈candidates lo hi) : (z:ZMod (prime i))≠0 :=
    fun e => (mem_filter.mp h).2.2 i ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp e)
  have sameFiber (u : Local i) : (candidates lo hi).filter (fun z => unit z=u)=
      (candidates lo hi).filter fun z : ℕ => (z:ZMod (prime i))=u.val := by
    apply filter_congr
    intro z hz
    simp only [unit,dif_neg (nz hz)]
    exact ⟨congrArg Units.val,fun h => Units.ext h⟩
  have all := card_eq_sum_card_fiberwise (s:=candidates lo hi) (t:=(univ : Finset (Local i)))
    (f:=unit) (fun _ _ => mem_univ _)
  simpa only [sameFiber,bucket] using all.symm

private theorem spread_to_mean {α : Type*} [Fintype α] [Nonempty α] (w : α→ℝ) (D : ℝ)
    (spread : ∀x y,|w x-w y|≤D) (x : α) :
    |w x-(∑y,w y)/Fintype.card α|≤D := by
  have pos : 0<(Fintype.card α:ℝ) := by exact_mod_cast Fintype.card_pos
  have estimate := (abs_sum_le_sum_abs (fun y => w x-w y) univ).trans
    (sum_le_sum (g:=fun _ => D) fun y _ => spread x y)
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at estimate
  rw [show w x-(∑y,w y)/Fintype.card α=
    ((Fintype.card α:ℝ)*w x-∑y,w y)/Fintype.card α by field_simp; ring,abs_div,abs_of_pos pos]
  exact (div_le_iff₀ pos).mpr (by linarith only [estimate])

/-- For any reading map, bound the probability of equal labels on two draws with
replacement using only a uniform discrepancy for the input multiplicities and a
bound on the number of inputs with one label. -/
private theorem collision_bound {α : Type*} [Fintype α] [Nonempty α]
    (w : α→ℝ) (F : α→Finset α) (T D b : ℝ) (positive : 0<T)
    (wn : ∀x,0≤w x) (total : ∑x,w x=T) (dn : 0≤D)
    (close : ∀x,|w x-T/Fintype.card α|≤D) (cap : ∀x,((F x).card:ℝ)≤b) :
    |(∑x,w x*(∑y∈F x,w y))/T^2-
      (∑x,((F x).card:ℝ))/(Fintype.card α:ℝ)^2|≤2*D*b/T := by
  let m := T/Fintype.card α
  have pn : (0:ℝ)<Fintype.card α := by exact_mod_cast Fintype.card_pos
  have mp : 0≤m := div_nonneg positive.le pn.le
  have norm : (Fintype.card α:ℝ)*m=T := mul_div_cancel₀ _ pn.ne'
  have bucketBound (x) : |(∑y∈F x,w y)-((F x).card:ℝ)*m|≤D*b := by
    have e := (abs_sum_le_sum_abs (fun y => w y-m) (F x)).trans
      (sum_le_sum (g:=fun _ => D) fun y _ => close y)
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at e
    exact e.trans (by nlinarith only [mul_le_mul_of_nonneg_right (cap x) dn])
  have per (x) : |w x*(∑y∈F x,w y)-m^2*((F x).card:ℝ)|≤(w x+m)*(D*b) := by
    have eq : w x*(∑y∈F x,w y)-m^2*((F x).card:ℝ)=
        w x*((∑y∈F x,w y)-(F x).card*m)+(w x-m)*m*(F x).card := by ring
    rw [eq]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (wn x),abs_mul,abs_mul,abs_of_nonneg mp,
      abs_of_nonneg (Nat.cast_nonneg (F x).card : (0:ℝ)≤(F x).card)]
    have first := mul_le_mul_of_nonneg_left (bucketBound x) (wn x)
    have second := mul_le_mul (close x) (cap x) (Nat.cast_nonneg _) dn
    nlinarith only [first,mul_le_mul_of_nonneg_left second mp]
  have sum := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum (fun x _ => per x))
  simp only [sum_sub_distrib,←mul_sum,←sum_mul,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    norm,total] at sum
  have eq : (∑x,w x*(∑y∈F x,w y))/T^2-(∑x,((F x).card:ℝ))/(Fintype.card α:ℝ)^2=
      ((∑x,w x*(∑y∈F x,w y))-m^2*∑x,((F x).card:ℝ))/T^2 := by
    dsimp only [m]
    rw [sub_div,div_pow]
    congr 1
    field_simp [pn.ne',positive.ne']; ring
  rw [eq,abs_div,abs_of_nonneg (sq_nonneg T)]
  apply (div_le_iff₀ (sq_pos_of_pos positive)).mpr
  exact sum.trans_eq (by field_simp; ring)

open private PrimeFactors.PascalMenuPrimeCandidates.localMatches
  PrimeFactors.PascalMenuPrimeCandidates.local_size from PrimeFactors.PascalMenuPrimeCandidates
open private PrimeFactors.PascalReadingValueSet.fiber_at from PrimeFactors.PascalReadingValueSet

private noncomputable abbrev fiber (i : Fin 5) (a x : Local i) :=
  PrimeFactors.PascalMenuPrimeCandidates.localMatches i a x

/-- Two independent uniform candidates in the interval give the same reading. -/
noncomputable def intervalScore (lo hi : ℕ) (i : Fin 5) (a : Local i) : ℝ :=
  (∑x : Local i, (bucket lo hi i x:ℝ)*(∑y∈fiber i a x,(bucket lo hi i y:ℝ)))/
    ((candidates lo hi).card:ℝ)^2

/-- The analogous two-draw probability in the full unit field. -/
noncomputable def uniformScore (i : Fin 5) (a : Local i) : ℝ :=
  (PascalReadingSurvivors.mass (a:ZMod (prime i)):ℝ)/(prime i-1:ℕ)^2

/-- All five interval selection objectives have deterministic error at most 96/T,
uniformly in the public product and in the two endpoints. -/
theorem score_error (lo hi : ℕ) (i : Fin 5) (a : Local i)
    (pos : 0<(candidates lo hi).card) :
    |intervalScore lo hi i a-uniformScore i a|≤96/(candidates lo hi).card := by
  let T : ℝ := (candidates lo hi).card
  let w := fun x : Local i => (bucket lo hi i x:ℝ)
  have total : ∑x,w x=T := by dsimp only [w,T]; exact_mod_cast bucket_total lo hi i
  have close (x) : |w x-T/Fintype.card (Local i)|≤16 := by
    rw [←total]
    apply spread_to_mean
    intro x y
    dsimp only [w]
    have spread := bucket_spread lo hi i x y
    have realBound := abs_le.mp spread
    rw [abs_le]
    exact ⟨by exact_mod_cast realBound.1,by exact_mod_cast realBound.2⟩
  have cap (x : Local i) : ((fiber i a x).card:ℝ)≤3 := by
    dsimp only [fiber]
    rw [PrimeFactors.PascalMenuPrimeCandidates.local_size,
      PrimeFactors.PascalReadingValueSet.fiber_at a x.ne_zero]
    have h := (card_insert_le (x:ZMod (prime i)) (PascalReadingCurve.companions (a:ZMod (prime i)) x)).trans
        (Nat.add_le_add_right (PascalReadingCurve.companion_bound (a:ZMod (prime i)) x) 1)
    exact_mod_cast h
  have sum : (∑ x : Local i,((fiber i a x).card:ℝ))=(PascalReadingSurvivors.mass (a:ZMod (prime i)):ℝ) := by
    simp only [fiber,PrimeFactors.PascalMenuPrimeCandidates.local_size]
    exact_mod_cast PascalReadingSurvivors.input_mass a
  have card : Fintype.card (Local i)=prime i-1 := by rw [ZMod.card_units_eq_totient,Nat.totient_prime Fact.out]
  have e := collision_bound w (fiber i a) T 16 3 (by dsimp only [T]; exact_mod_cast pos) (fun _ => Nat.cast_nonneg _) total
    (by norm_num) close cap
  rw [sum,card] at e
  simpa only [intervalScore,uniformScore,T,w,show (2:ℝ)*16*3=96 by norm_num] using e

private theorem even_mass (i : Fin 5) (a : Local i) :
    2∣PascalReadingSurvivors.mass (a:ZMod (prime i)) := by
  let F := ZMod (prime i)
  let n (c : F) := (PascalReadingValueSet.inputs (a:F) c).card
  have total : ∑c,n c=prime i-1 := by
    have parts := card_eq_sum_card_fiberwise (s:=(PascalReadingValueSet.domain:Finset F)) (t:=univ)
      (f:=PascalReadingCurve.reading (a:F)) (fun _ _ => mem_univ _)
    change (PascalReadingValueSet.domain:Finset F).card=∑c,n c at parts
    rw [←parts,PascalReadingValueSet.domain,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  have even : ∀j : Fin 5,2∣prime j-1 := by decide +kernel
  have parity : (∑c,(n c)^2:ℕ) ≡ ∑c,n c [MOD 2] := by
    apply Nat.modEq_iff_dvd.mpr
    push_cast
    rw [←sum_sub_distrib]
    apply dvd_sum
    intro x _
    have z := (by decide : ∀b : ZMod 2,b^2=b) (n x)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by push_cast; linear_combination -z)
  change 2∣∑c,(n c)^2
  exact Nat.modEq_zero_iff_dvd.mp (parity.trans (total ▸ Nat.modEq_zero_iff_dvd.mpr (even i)))

private theorem rational_gap {a b d e : ℕ} (dp : 0<d) (ep : 0<e)
    (lt : (a:ℝ)/d<b/e) : 1/((d.lcm e:ℕ):ℝ)≤b/e-a/d := by
  let L := d.lcm e
  have lp : 0<L := Nat.lcm_pos dp ep
  have val (n k : ℕ) (nz : 0<k) (div : k∣L) :
      (L:ℝ)*(n/k)=((L/k*n:ℕ):ℝ) := by
    have eq : ((L/k:ℕ):ℝ)*k=L := by exact_mod_cast Nat.div_mul_cancel div
    rw [←eq]; push_cast only [Nat.cast_mul]
    field_simp [Nat.cast_ne_zero.mpr nz.ne']
  have eqA := val a d dp (Nat.dvd_lcm_left ..)
  have eqB := val b e ep (Nat.dvd_lcm_right ..)
  have cmp := mul_lt_mul_of_pos_left lt (Nat.cast_pos.mpr lp : 0<(L:ℝ))
  rw [eqA,eqB] at cmp
  have gap := Nat.succ_le_of_lt (by exact_mod_cast cmp : L/d*a<L/e*b)
  apply (div_le_iff₀ (by exact_mod_cast lp)).mpr
  change _≤(_-_)*(L:ℝ)
  rw [mul_comm,mul_sub,eqA,eqB]
  have castGap : ((L/d*a:ℕ):ℝ)+1≤((L/e*b:ℕ):ℝ) := by exact_mod_cast gap
  linarith only [castGap]

private noncomputable def denom (i : Fin 5) := (prime i-1)^2/2

private theorem score_form (i : Fin 5) (a : Local i) :
    ∃n : ℕ,uniformScore i a=(n:ℝ)/denom i := by
  obtain ⟨n,hn⟩ := even_mass i a
  have twice : ∀j : Fin 5,2*denom j=(prime j-1)^2 := by decide +kernel
  refine ⟨n,?_⟩
  have den : (2:ℝ)*denom i=((prime i-1:ℕ):ℝ)^2 := by exact_mod_cast twice i
  rw [uniformScore,hn,←den,Nat.cast_mul]
  simp only [Nat.cast_ofNat,mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)]

/-- Different uniform scores for this specific menu are separated by at least
1/88200. The integer numerator is always even. -/
theorem score_gap {i j : Fin 5} (a : Local i) (b : Local j)
    (better : uniformScore i a<uniformScore j b) :
    1/88200≤uniformScore j b-uniformScore i a := by
  obtain ⟨n,hn⟩ := score_form i a
  obtain ⟨m,hm⟩ := score_form j b
  rw [hn,hm] at better ⊢
  have pos : ∀k : Fin 5,0<denom k := by decide +kernel
  have lim : ∀k t : Fin 5,(denom k).lcm (denom t)≤88200 := by decide +kernel
  exact (one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.lcm_pos (pos i) (pos j)))
    (by exact_mod_cast lim i j)).trans (rational_gap (pos i) (pos j) better)

/-- Every strict ordering of uniform scores is preserved once the interval contains
more than 16,934,400 odd candidates coprime to the wheel. -/
theorem strict_order {lo hi : ℕ} {i j : Fin 5} (a : Local i) (b : Local j)
    (large : 16934400<(candidates lo hi).card) (better : uniformScore i a<uniformScore j b) :
    intervalScore lo hi i a < intervalScore lo hi j b := by
  have lo' : (16934400:ℝ)<(candidates lo hi).card := by exact_mod_cast large
  have small : 96/((candidates lo hi).card:ℝ)<1/176400 :=
    (div_lt_iff₀ (by linarith)).mpr (by linarith only [lo'])
  have l := (abs_le.mp (score_error lo hi i a (by omega))).2
  have r := (abs_le.mp (score_error lo hi j b (by omega))).1
  linarith only [l,r,small,score_gap a b better]

/-- Every interval minimizer on a large population is a uniform minimizer. Two
tied uniform choices differ by at most 192/T in their exact interval scores. -/
theorem minimize {lo hi : ℕ} (a : Vec) {i : Fin 5} (large : 16934400<(candidates lo hi).card)
    (best : ∀j,intervalScore lo hi i (a i) ≤ intervalScore lo hi j (a j)) :
    (∀j,uniformScore i (a i)≤uniformScore j (a j)) ∧
    ∀j,uniformScore i (a i)=uniformScore j (a j) →
      |intervalScore lo hi i (a i)-intervalScore lo hi j (a j)|≤192/(candidates lo hi).card := by
  constructor
  · intro j
    exact le_of_not_gt (fun lower => (not_lt_of_ge (best j)) (strict_order _ _ large lower))
  · intro j tie
    have l := abs_le.mp (score_error lo hi i (a i) (by omega))
    have r := abs_le.mp (score_error lo hi j (a j) (by omega))
    rw [show (192:ℝ)/(candidates lo hi).card=2*(96/(candidates lo hi).card) by ring,abs_le]
    constructor <;> linarith only [l.1,l.2,r.1,r.2,tie]

private theorem unit_card (i : Fin 5) : Fintype.card (Local i)=prime i-1 := by
  rw [ZMod.card_units_eq_totient,Nat.totient_prime Fact.out]

private theorem mass_bounds (i : Fin 5) (a : Local i) :
    prime i-1≤PascalReadingSurvivors.mass (a:ZMod (prime i)) ∧
    PascalReadingSurvivors.mass (a:ZMod (prime i))≤3*(prime i-1) := by
  rw [←PascalReadingSurvivors.input_mass,←unit_card]
  let g (x : Local i) := (PascalReadingValueSet.inputs (a:ZMod (prime i))
    (PascalReadingCurve.reading (a:ZMod (prime i)) x)).card
  have bound (x : Local i) : 1≤g x ∧ g x≤3 := by
    dsimp [g]
    rw [PrimeFactors.PascalReadingValueSet.fiber_at a x.ne_zero]
    exact ⟨card_pos.mpr ⟨_,mem_insert_self ..⟩,
      (card_insert_le ..).trans (Nat.add_le_add_right (PascalReadingCurve.companion_bound ..) 1)⟩
  have bot := sum_le_sum (s:=univ) (fun x _ => (bound x).1)
  have top := sum_le_sum (s:=univ) (fun x _ => (bound x).2)
  constructor
  · simpa only [g,sum_const,card_univ,nsmul_eq_mul,mul_one] using bot
  · rw [mul_comm 3]
    simpa only [g,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] using top

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

private theorem collision19 : ∀ a : ZMod 19,a≠0 → ∃x y : ZMod 19,
    x≠0 ∧ y≠0 ∧ x≠y ∧ x*y*(3-x-y)=a := by
  decide +kernel

private theorem at19 (a : Local 1) : 18<PascalReadingSurvivors.mass (a:ZMod (prime 1)) := by
  obtain ⟨x,y,xu,yu,ne,pay⟩ := collision19 (a:ZMod (prime 1)) a.ne_zero
  have h : PascalReadingCurve.reading (a:ZMod (prime 1)) x=PascalReadingCurve.reading (a:ZMod (prime 1)) y := by
    apply (PascalReadingCurve.collision _ _ _ xu yu).mpr
    right
    unfold PascalReadingCurve.partner
    field_simp [xu]
    linear_combination -pay
  let X : Local 1 := Units.mk0 x xu
  let Y : Local 1 := Units.mk0 y yu
  have each (z : Local 1) : z∈fiber 1 a z := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have two : 1<(fiber 1 a X).card := one_lt_card.mpr ⟨X,each X,Y,mem_filter.mpr ⟨mem_univ _,h.symm⟩,
    fun eq => ne (congrArg Units.val eq)⟩
  have sum := sum_lt_sum (s:=univ) (f:=fun _ : Local 1 => 1) (g:=fun z => (fiber 1 a z).card) (fun z _ => card_pos.mpr ⟨z,each z⟩)
    ⟨X,mem_univ _,two⟩
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,unit_card,fiber,
    PrimeFactors.PascalMenuPrimeCandidates.local_size,PascalReadingSurvivors.input_mass] at sum
  exact sum

private theorem distinct_numerators {i j : Fin 5} (ne : i≠j) {n m : ℕ}
    (l : prime i-1≤2*n) (r : prime j-1≤2*m)
    (u : 2*n≤3*(prime i-1)) (v : 2*m≤3*(prime j-1))
    (s : i=1 → 18<2*n) (t : j=1 → 18<2*m) :
    n*denom j≠m*denom i := by
  fin_cases i <;> fin_cases j <;> norm_num [denom,prime,Fin.isValue] at * <;> omega

/-- On these five primes distinct columns always have distinct uniform scores,
even allowing the parameters to vary independently. -/
theorem no_ties {i j : Fin 5} (ne : i≠j) (a : Local i) (b : Local j) :
    uniformScore i a≠uniformScore j b := by
  obtain ⟨n,hn⟩ := even_mass i a
  obtain ⟨m,hm⟩ := even_mass j b
  have la := mass_bounds i a
  have lb := mass_bounds j b
  rw [hn] at la
  rw [hm] at lb
  have notEq := distinct_numerators ne la.1 lb.1 la.2 lb.2
    (fun h => by subst i; simpa only [←hn] using at19 a)
    (fun h => by subst j; simpa only [←hm] using at19 b)
  have twice : ∀i : Fin 5,2*denom i=(prime i-1)^2 := by decide +kernel
  have pos : ∀i : Fin 5,0<prime i-1 := by decide +kernel
  intro h
  rw [uniformScore,uniformScore,hn,hm] at h
  have eq := (div_eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr (pos i).ne'))
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (pos j).ne'))).mp h
  have nat : (2*n)*(prime j-1)^2=(2*m)*(prime i-1)^2 := by exact_mod_cast eq
  rw [←twice,←twice] at nat
  exact notEq (by nlinarith only [nat])

/-- Restricting eligible integers by a predicate gives a subset of the shared
population used to score every candidate prime. -/
theorem subset_candidates (lo hi : ℕ) (accept : ℕ → Prop) :
    PascalIntervalMinimum.candidates lo hi accept ⊆ candidates lo hi := by
  intro z hz
  simp only [PascalIntervalMinimum.candidates,mem_filter] at hz
  obtain ⟨range,odd,clean,_⟩ := hz
  refine mem_filter.mpr ⟨range,Nat.odd_iff.mp odd,?_⟩
  have div : ∀j : Fin 5,prime j∣PascalFiveClassChooser.M := by decide +kernel
  intro j
  exact (Fact.out : (prime j).Prime).coprime_iff_not_dvd.mp (clean.symm.of_dvd_left (div j))

/-- Every input of the full target width has more than 2^1015 candidates in the
common interval, already witnessed by one residue class. -/
theorem balanced_count {N : ℕ} (size : 2^2047≤N) : 2^1015<(candidates N.sqrt (2*N-1).sqrt).card :=
  (PascalIntervalMinimum.single_class size (0 : Fin 5) 1 (fun _ => True) (by simp)).trans_le
    (card_le_card (subset_candidates _ _ _))

/-- The uniform winner is the unique winner in the actual balanced interval.
Neither the true factors nor an observed Pascal coefficient enter the selection. -/
theorem full_width {N : ℕ} (size : 2^2047≤N) (a : Vec) {i : Fin 5}
    (best : ∀j,uniformScore i (a i)≤uniformScore j (a j)) {j : Fin 5} (ne : i≠j) :
    intervalScore N.sqrt (2*N-1).sqrt i (a i) < intervalScore N.sqrt (2*N-1).sqrt j (a j) :=
  strict_order _ _ ((by decide +kernel : 16934400≤2^1015).trans_lt (balanced_count size))
    ((best j).lt_of_ne (no_ties ne _ _))

end PrimeFactors.PascalIntervalStability
