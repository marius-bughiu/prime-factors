import PrimeFactors.OddPrefixFirstWrap
import PrimeFactors.OddPrefixIsolatedMultipleCount

/-! # Isolated higher multiples in a first-third prefix -/

namespace PrimeFactors.OddPrefixIsolatedWrap

open OddPrefixFirstWrap OddPrefixShiftKernel OddPrefixTernarySeparation
open private PrimeFactors.OddPrefixFirstWrap.jumps
  PrimeFactors.OddPrefixFirstWrap.test
  PrimeFactors.OddPrefixFirstWrap.site_bounds
  PrimeFactors.OddPrefixFirstWrap.highest_mem
  PrimeFactors.OddPrefixFirstWrap.small_mag
  PrimeFactors.OddPrefixFirstWrap.member_le
  PrimeFactors.OddPrefixFirstWrap.subset
  PrimeFactors.OddPrefixFirstWrap.nodup
  PrimeFactors.OddPrefixFirstWrap.raw_iff
  PrimeFactors.OddPrefixFirstWrap.empty_identifies from PrimeFactors.OddPrefixFirstWrap

/-- Two crossings in the same unit-length interval make the determinant
of their slope/height vectors strictly smaller than the product of slopes
divided by the grid width. -/
theorem crossing_near {d M n k h t : ℕ} (dpos : 0 < d) (mp : 0 < M) (np : 0 < n)
    (low : t*M < k*d) (high : k*d ≤ (t+1)*M)
    (lo : t*n < h*d) (hi : h*d ≤ (t+1)*n) :
    ((k*n : ℤ) - (h*M : ℕ)).natAbs*d < M*n := by
  have a : t*M*n < k*d*n := Nat.mul_lt_mul_of_pos_right low np
  have b : k*d*n ≤ (t+1)*M*n := Nat.mul_le_mul_right n high
  have c : t*n*M < h*d*M := Nat.mul_lt_mul_of_pos_right lo mp
  have e : h*d*M ≤ (t+1)*n*M := Nat.mul_le_mul_right M hi
  zify at a b c e
  have ab : |((k:ℤ)*n - h*M)*d| < M*n := by
    apply abs_lt.mpr
    constructor <;> nlinarith only [a,b,c,e]
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d:ℤ))] at ab
  exact_mod_cast (show ((((k*n : ℤ)-(h*M : ℕ)).natAbs : ℤ)*d) < M*n by
    simpa only [Int.natCast_natAbs,Nat.cast_mul] using ab)

private theorem flat {d M n k t : ℕ} (dp : 0 < d) (mp : 0 < M) (np : 0 < n)
    (lo : t*M < k*d) (hi : k*d ≤ (t+1)*M)
    (far : ∀ h : ℕ, ¬ ((k*n : ℤ) - (h*M : ℕ)).natAbs*d < M*n) :
    (t+1)*n/d = t*n/d := by
  apply Nat.le_antisymm _ (Nat.div_le_div_right (Nat.mul_le_mul_right n (Nat.le_succ t)))
  by_contra! h
  let v := t*n/d+1
  have lh : t*n < v*d := by simpa only [v,Nat.mul_comm d] using Nat.lt_mul_div_succ (t*n) dp
  have uh : v*d ≤ (t+1)*n := (Nat.le_div_iff_mul_le dp).mp h
  exact far v (crossing_near dp mp np lo hi lh uh)

private theorem same_jumps {d t : ℕ} (xs : List ℕ)
    (flat : ∀ n ∈ xs, (t+1)*n/d=t*n/d) : PrimeFactors.OddPrefixFirstWrap.jumps d (t+1) xs = PrimeFactors.OddPrefixFirstWrap.jumps d t xs := by
  induction xs with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.forall_mem_cons] at flat
    change (((t+1)*n/d:ℕ):Bit)+PrimeFactors.OddPrefixFirstWrap.jumps d (t+1) ns=((t*n/d:ℕ):Bit)+PrimeFactors.OddPrefixFirstWrap.jumps d t ns
    rw [flat.1,ih flat.2]

private theorem inside_third {d M k : ℕ} (md : 2*M < d) (kp : 0 < k) (cap : 3*k ≤ M) :
    let t := (k*d-1)/M
    0 < t ∧ t+1 ≤ ThirdGridFlatProfiles.cutoff d := by
  let t := (k*d-1)/M
  have mp : 0<M := by omega
  have dp : 0<d := by omega
  have kd := Nat.mul_pos kp dp
  have low : t*M < k*d := (Nat.div_mul_le_self (k*d-1) M).trans_lt (by omega)
  constructor
  · apply Nat.div_pos _ mp
    have := Nat.mul_le_mul_right d (show 1 ≤ k from kp)
    omega
  · have le := Nat.mul_le_mul_right d cap
    have lt := Nat.mul_lt_mul_of_pos_left low (by decide : 0 < 3)
    have z : (3*t)*M < d*M := by nlinarith only [le,lt]
    have := Nat.lt_of_mul_lt_mul_right z
    dsimp [ThirdGridFlatProfiles.cutoff]; omega

/-- At the higher multiple k, one of the two neighboring sites must
separate the supplied rows whenever every competing slope avoids the
determinant interval. Both sites belong to the positive ceiling third. -/
theorem adjacent {d : ℕ} [prime : Fact d.Prime] (odd : Odd d) (sp : 3 < d)
    {a b c e : U d} (one : Agrees a b c e 1) (two : Agrees a b c e 2)
    {M k : ℕ} (hm : M ∈ slopes a b c e) (kp : 0 < k) (cap : 3*k ≤ M)
    (far : ∀ n ∈ (slopes a b c e).erase M, ∀ h : ℕ,
      ¬ ((k*n : ℤ) - (h*M : ℕ)).natAbs*d < M*n) :
    let t := (k*d-1)/M
    0 < t ∧ t+1 ≤ ThirdGridFlatProfiles.cutoff d ∧
      (¬ Agrees a b c e t ∨ ¬ Agrees a b c e (t+1)) := by
  classical
  let t := (k*d-1)/M
  let xs := slopes a b c e
  have md := PrimeFactors.OddPrefixFirstWrap.small_mag odd hm
  obtain ⟨mp,md⟩ := md
  have dp := prime.out.pos
  have kd := Nat.mul_pos kp dp
  have low : t*M < k*d := (Nat.div_mul_le_self (k*d-1) M).trans_lt (by omega)
  have high : k*d ≤ (t+1)*M := (PrimeFactors.OddPrefixFirstWrap.site_bounds kd mp).1
  obtain ⟨tp,third⟩ := inside_third md kp cap
  change 0<t at tp
  change t+1 ≤ ThirdGridFlatProfiles.cutoff d at third
  have small : t+1 < d := third.trans_lt (by dsimp [ThirdGridFlatProfiles.cutoff]; omega)
  have pred : k-1+1=k := by omega
  have first : t*M/d=k-1 := by
    apply Nat.div_eq_of_lt_le _ (by rwa [pred])
    have splitting : (k-1)*d+d=k*d := by simpa only [Nat.succ_mul] using congrArg (· * d) pred
    nlinarith only [high,md,splitting]
  have next : (t+1)*M/d=k := by
    apply Nat.div_eq_of_lt_le high
    nlinarith only [low,md]
  have rest : PrimeFactors.OddPrefixFirstWrap.jumps d (t+1) (xs.erase M)=PrimeFactors.OddPrefixFirstWrap.jumps d t (xs.erase M) :=
    same_jumps _ fun n hn => flat dp mp (PrimeFactors.OddPrefixFirstWrap.small_mag odd (List.mem_of_mem_erase hn)).1 low high (far n hn)
  have term (j : ℕ) : PrimeFactors.OddPrefixFirstWrap.jumps d j xs = ((j*M/d:ℕ):Bit)+PrimeFactors.OddPrefixFirstWrap.jumps d j (xs.erase M) :=
    ((List.perm_cons_erase hm).map (fun n=>((j*n/d:ℕ):Bit))).sum_eq
  refine ⟨tp,third,?_⟩
  by_contra! both
  change Agrees a b c e t ∧ Agrees a b c e (t+1) at both
  have z0 := (PrimeFactors.OddPrefixFirstWrap.test odd (by omega) one two tp (by omega)).mp both.1
  have z1 := (PrimeFactors.OddPrefixFirstWrap.test odd (by omega) one two (Nat.succ_pos t) small).mp both.2
  change PrimeFactors.OddPrefixFirstWrap.jumps d t xs=0 at z0
  change PrimeFactors.OddPrefixFirstWrap.jumps d (t+1) xs=0 at z1
  rw [term t,first] at z0
  rw [term (t+1),next,rest,←pred,Nat.cast_add,Nat.cast_one] at z1
  have impossible : (1:Bit)=0 := by linear_combination z1-z0
  exact one_ne_zero impossible

private theorem support_size (xs : List ℕ) : (support xs).length ≤ xs.length := by
  rw [← List.toFinset_card_of_nodup (PrimeFactors.OddPrefixFirstWrap.nodup xs)]
  apply le_trans (Finset.card_le_card (t := xs.toFinset) _) (List.toFinset_card_le xs)
  intro x hx
  exact List.mem_toFinset.mpr (PrimeFactors.OddPrefixFirstWrap.subset xs (List.mem_toFinset.mp hx))

private theorem rest_data {d : ℕ} [Fact d.Prime] (odd : Odd d) (a b c e : U d)
    (ne : slopes a b c e ≠ []) :
    let xs := slopes a b c e
    let M := highest xs
    (xs.erase M).length ≤ 3 ∧ ∀ n ∈ xs.erase M, 0 < n ∧ n < M := by
  let xs := slopes a b c e
  let M := highest xs
  have hm : M∈xs := PrimeFactors.OddPrefixFirstWrap.highest_mem ne
  have nd : xs.Nodup := PrimeFactors.OddPrefixFirstWrap.nodup _
  have bound : xs.length ≤ 4 := support_size (entries _ _ _ _ _)
  change (xs.erase M).length ≤ 3 ∧ _
  refine ⟨by rw [List.length_erase_of_mem hm]; omega,?_⟩
  intro n hn
  obtain ⟨different,mem⟩ := nd.mem_erase_iff.mp hn
  exact ⟨(PrimeFactors.OddPrefixFirstWrap.small_mag odd mem).1,
    lt_of_le_of_ne (PrimeFactors.OddPrefixFirstWrap.member_le mem) different⟩

/-- The ceiling-third word identifies two product-matched rows whenever
all uncancelled folded magnitudes are at most one 1024th of the width. -/
theorem identify {d : ℕ} [prime : Fact d.Prime] (odd : Odd d) (sp : 3 < d)
    {a b c e : U d} (prod : a*b = c*e) (width : 1024*highest (slopes a b c e) ≤ d)
    (read : ∀ j : ℕ, 0 < j → j ≤ ThirdGridFlatProfiles.cutoff d → Agrees a b c e j) :
    Equivalent a b c e := by
  let xs := slopes a b c e
  let M := highest xs
  change 1024*M ≤ d at width
  by_cases sm : M ≤ 1024
  · have box : M^2 ≤ d := by
      calc M^2 = M*M := sq M
           _ ≤ 1024*M := Nat.mul_le_mul_right M sm
           _ ≤ d := width
    exact PrimeFactors.OddPrefixFirstWrap.identify odd sp prod box read
  have twoSites : 2 ≤ ThirdGridFlatProfiles.cutoff d := by dsimp [ThirdGridFlatProfiles.cutoff]; omega
  have one := read 1 (by decide) (by omega)
  have two := read 2 (by decide) twoSites
  have nonempty : xs ≠ [] := by intro nil; simp [M,nil,highest] at sm
  have hm : M∈xs := PrimeFactors.OddPrefixFirstWrap.highest_mem nonempty
  obtain ⟨len,bounds⟩ := rest_data odd a b c e nonempty
  obtain ⟨k,kp,kcap,far⟩ := OddPrefixIsolatedMultipleCount.exists_isolated_multiple
    (by omega : 1024 ≤ M) width (xs.erase M) len bounds
  obtain ⟨tp,third,diff⟩ := adjacent odd sp one two hm kp kcap far
  rcases diff with before | after
  · exact (before (read _ tp (by omega))).elim
  · exact (after (read _ (Nat.succ_pos _) third)).elim

/-- Check the two sites around the proposed multiple k, using only
arithmetic on the known candidates. -/
def candidate (d a b c e M k : ℕ) : Option ℕ :=
  let t := (k*d-1)/M
  if raw d a b t ≠ raw d c e t then some t
  else if raw d a b (t+1) ≠ raw d c e (t+1) then some (t+1)
  else none

/-- Even a trial generated by a non-isolated multiple is sound whenever
the routine returns a site. -/
theorem candidate_spec {d : ℕ} [NeZero d] {a b c e : U d} {M k w : ℕ}
    (md : 2*M<d) (kp : 0<k) (cap : 3*k≤M)
    (pick : candidate d a.val.val b.val.val c.val.val e.val.val M k = some w) :
    0<w ∧ w≤ThirdGridFlatProfiles.cutoff d ∧ ¬ Agrees a b c e w := by
  let t := (k*d-1)/M
  obtain ⟨tp,third⟩ := inside_third md kp cap
  change 0<t at tp
  change t+1≤ThirdGridFlatProfiles.cutoff d at third
  dsimp only [candidate] at pick
  split at pick
  · rename_i h
    obtain rfl := Option.some.inj pick
    exact ⟨tp,by omega,fun read => h ((PrimeFactors.OddPrefixFirstWrap.raw_iff _ _ _ _ _).mpr read)⟩
  · split at pick
    · rename_i h
      obtain rfl := Option.some.inj pick
      exact ⟨Nat.succ_pos _,third,fun read => h ((PrimeFactors.OddPrefixFirstWrap.raw_iff _ _ _ _ _).mpr read)⟩
    · contradiction

private theorem candidate_hit {d : ℕ} [NeZero d] {a b c e : U d} {M k : ℕ}
    (diff : let t := (k*d-1)/M; ¬Agrees a b c e t ∨ ¬Agrees a b c e (t+1)) :
    (candidate d a.val.val b.val.val c.val.val e.val.val M k).isSome := by
  simp only [candidate]
  split
  · rfl
  · rename_i h
    split
    · rfl
    · rename_i h'
      exact (diff.elim
        (fun H => H ((PrimeFactors.OddPrefixFirstWrap.raw_iff a b c e _).mp (not_not.mp h)))
        (fun H => H ((PrimeFactors.OddPrefixFirstWrap.raw_iff a b c e _).mp (not_not.mp h')))).elim

private theorem around_good {d M i : ℕ} [Fact d.Prime] (odd : Odd d) (sp : 3<d)
    {a b c e : U d} (one : Agrees a b c e 1) (two : Agrees a b c e 2)
    (hm : M∈slopes a b c e) (hi : i∈OddPrefixIsolatedMultipleCount.good d M ((slopes a b c e).erase M)) :
    let t := ((6*i+1)*d-1)/M
    0<t ∧ t+1≤ThirdGridFlatProfiles.cutoff d ∧ (¬Agrees a b c e t ∨ ¬Agrees a b c e (t+1)) := by
  classical
  obtain ⟨mem,far⟩ := Finset.mem_filter.mp hi
  have cap := Finset.mem_range.mp mem
  exact adjacent odd sp one two hm (by omega : 0 < 6*i+1) (by omega : 3*(6*i+1) ≤ M) far

/-- In the large-magnitude case, at least 16/55 of the finite index
menu give a separating candidate site. One draw uses two local predictions
for each row, before requesting a single actual reading at a returned site. -/
theorem candidate_fraction {d : ℕ} [prime : Fact d.Prime] (odd : Odd d) (sp : 3 < d)
    {a b c e : U d} (one : Agrees a b c e 1) (two : Agrees a b c e 2)
    (big : 1024 ≤ highest (slopes a b c e)) (width : 1024*highest (slopes a b c e) ≤ d) :
    let M := highest (slopes a b c e)
    let menu := Finset.range (5*(M/90))
    16*menu.card ≤ 55*(menu.filter fun i =>
      (candidate d a.val.val b.val.val c.val.val e.val.val M (6*i+1)).isSome).card := by
  classical
  let xs := slopes a b c e
  let M := highest xs
  let menu := Finset.range (5*(M/90))
  let hit := menu.filter fun i => (candidate d a.val.val b.val.val c.val.val e.val.val M (6*i+1)).isSome
  change 1024 ≤ M at big
  change 1024*M ≤ d at width
  have nonempty : xs ≠ [] := by intro nil; simp [M,nil,highest] at big
  have hm : M∈xs := PrimeFactors.OddPrefixFirstWrap.highest_mem nonempty
  obtain ⟨len,bounds⟩ := rest_data odd a b c e nonempty
  have bound := OddPrefixIsolatedMultipleCount.count_isolated big width (xs.erase M) len bounds
  have subset : OddPrefixIsolatedMultipleCount.good d M (xs.erase M) ⊆ hit := by
    intro i hi
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hi).1,candidate_hit (around_good odd sp one two hm hi).2.2⟩
  have low := bound.trans (Finset.card_le_card subset)
  change 16*menu.card ≤ 55*hit.card
  rw [show menu.card=5*(M/90) from Finset.card_range _]
  omega

/-- The different neighboring pairs are disjoint, giving also a count
of distinct separating positions in the actual ceiling-third word. -/
theorem distinct_sites {d : ℕ} [prime : Fact d.Prime] (odd : Odd d) (sp : 3 < d)
    {a b c e : U d} (one : Agrees a b c e 1) (two : Agrees a b c e 2)
    (big : 1024 ≤ highest (slopes a b c e)) (width : 1024*highest (slopes a b c e) ≤ d) :
    let M := highest (slopes a b c e)
    2*(M/90)-6*(M/1024) ≤ ((Finset.Icc 1 (ThirdGridFlatProfiles.cutoff d)).filter fun j =>
      raw d a.val.val b.val.val j ≠ raw d c.val.val e.val.val j).card := by
  classical
  let xs := slopes a b c e
  let M := highest xs
  change 1024 ≤ M at big
  change 1024*M ≤ d at width
  have nonempty : xs ≠ [] := by intro nil; simp [M,nil,highest] at big
  have hm : M∈xs := PrimeFactors.OddPrefixFirstWrap.highest_mem nonempty
  obtain ⟨len,bounds⟩ := rest_data odd a b c e nonempty
  have bound := OddPrefixIsolatedMultipleCount.count_isolated big width (xs.erase M) len bounds
  apply bound.trans
  apply OddPrefixIsolatedMultipleCount.adjacent_count (by omega : 0<M) (by omega : M≤d)
  intro i hi
  obtain ⟨tp,third,diff⟩ := around_good odd sp one two hm hi
  rcases diff with before | after
  · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨tp,by omega⟩,
      (PrimeFactors.OddPrefixFirstWrap.raw_iff _ _ _ _ _).not.mpr before⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_pos _,third⟩,
      (PrimeFactors.OddPrefixFirstWrap.raw_iff _ _ _ _ _).not.mpr after⟩)

/-- An isolated higher crossing can help even when the first two largest
magnitudes cross simultaneously. At the second crossing the preceding
site, rather than the crossing site itself, gives the different bit. -/
theorem later_control :
    Nat.Prime 1068101 ∧ 1039*1%1068101=1038*1030%1068101 ∧
    1024*1039 ≤ 1068101 ∧ 1068101 < 1039^2 ∧
    choose 1068101 1039 1 1038 1030 = none ∧ site (2*1068101) 1039 = 2057 ∧
    raw 1068101 1039 1 2056 ≠ raw 1068101 1038 1030 2056 ∧
    raw 1068101 1039 1 2057 = raw 1068101 1038 1030 2057 := by
  constructor
  · norm_num
  · decide +kernel

end PrimeFactors.OddPrefixIsolatedWrap
