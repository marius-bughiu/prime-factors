import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.List.SplitBy
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! # Exact gap splitting in a zero sum of signed powers of two

Entries of a list are term occurrences. Equal exponents and repeated terms
are counted with multiplicity. Values can be positive or negative. -/
namespace PrimeFactors.SignedPowerClusters

variable {ι : Type*}

private theorem sum_bound (p : ι → ℕ) (v : ι → ℤ) (xs : List ι) (lo : ℕ)
    (signed : ∀ i∈xs, |v i|=(2:ℤ)^p i) (span : ∀ i∈xs, p i≤lo) :
    |(xs.map v).sum| ≤ (xs.length:ℤ)*2^lo := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have individual : |v i|≤(2:ℤ)^lo :=
      (signed i (by simp)).le.trans (pow_le_pow_right₀ (by decide) (span i (by simp)))
    have more := ih (fun z hz => signed z (by simp [hz])) (fun z hz => span z (by simp [hz]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (abs_add_le ..).trans (by linarith)

private theorem sum_divides (p : ι → ℕ) (v : ι → ℤ) (xs : List ι) (hi : ℕ)
    (signed : ∀ i∈xs, |v i|=(2:ℤ)^p i) (span : ∀ i∈xs, hi≤p i) :
    (2:ℤ)^hi∣(xs.map v).sum := by
  apply List.dvd_sum
  intro t ht
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp ht
  exact (dvd_abs ..).mp (by rw [signed i mem]; exact pow_dvd_pow _ (span i mem))

/-- If the lower terms cannot add up to one modulus of the upper terms,
the two signed sums must vanish separately. -/
theorem split (p : ι → ℕ) (v : ι → ℤ) (xs ys : List ι) {lo hi g : ℕ}
    (signed : ∀ i∈xs++ys, |v i|=(2:ℤ)^p i) (zero : ((xs++ys).map v).sum=0)
    (low : ∀ i∈xs, p i≤lo) (high : ∀ i∈ys, hi≤p i)
    (budget : xs.length≤2^g) (gap : lo+g<hi) :
    (xs.map v).sum=0 ∧ (ys.map v).sum=0 := by
  have bound := sum_bound p v xs lo (fun i h => signed i (List.mem_append_left _ h)) low
  have div := sum_divides p v ys hi (fun i h => signed i (List.mem_append_right _ h)) high
  simp at zero
  have len : (xs.length:ℤ) ≤ (2:ℤ)^g := by exact_mod_cast budget
  have scale := mul_le_mul_of_nonneg_right len (show 0≤(2:ℤ)^lo by positivity)
  have size : (2:ℤ)^g*2^lo < 2^hi := by
    rw [←pow_add,Nat.add_comm]
    exact pow_lt_pow_right₀ (by decide) gap
  have small : |(xs.map v).sum|<(2:ℤ)^hi := bound.trans_lt (scale.trans_lt size)
  have van : (xs.map v).sum=0 := by
    by_contra nz
    have d : (2:ℤ)^hi∣(xs.map v).sum := by
      convert dvd_neg.mpr div using 1; omega
    exact (not_lt_of_ge (Int.le_of_dvd (abs_pos.mpr nz) ((dvd_abs ..).mpr d))) small
  exact ⟨van,by omega⟩

def near (p : ι → ℕ) (g : ℕ) (a b : ι) : Bool := decide (p b≤p a+g)

/-- Split the sorted list at exactly the gaps greater than the budget g. -/
noncomputable def clusters (p : ι → ℕ) (g : ℕ) (xs : List ι) : List (List ι) :=
  xs.splitBy (near p g)

private theorem blocks_zero (p : ι → ℕ) (v : ι → ℤ) (g : ℕ) (bs : List (List ι))
    (ordered : bs.flatten.Pairwise (fun i j => p i≤p j))
    (signed : ∀ i∈bs.flatten, |v i|=(2:ℤ)^p i)
    (zero : (bs.flatten.map v).sum=0) (budget : bs.flatten.length≤2^g)
    (gaps : bs.Chain' fun a b => ∃ ha hb, near p g (a.getLast ha) (b.head hb)=false) :
    ∀ b∈bs, (b.map v).sum=0 := by
  induction bs with
  | nil => simp
  | cons b rest ih =>
    cases rest with
    | nil => simpa using zero
    | cons c tail =>
      obtain ⟨bn,cn,gap⟩ := (List.chain'_cons.mp gaps).1
      let ys := (c::tail).flatten
      change (b++ys).Pairwise _ at ordered
      obtain ⟨sb,sy,_⟩ := List.pairwise_append.mp ordered
      have low (i) (hi : i∈b) : p i≤p (b.getLast bn) := sb.rel_getLast_of_rel_getLast_getLast hi le_rfl
      have high (i) (hi : i∈ys) : p (c.head cn)≤p i := by
        cases c with
        | nil => exact (cn rfl).elim
        | cons z zs =>
          change p z≤p i
          exact sy.rel_head_of_rel_head_head hi le_rfl
      obtain ⟨bz,yz⟩ := split p v b ys (g:=g) signed zero low high
        (by change (b++ys).length≤_ at budget; simp only [List.length_append] at budget; omega)
        (by simpa [near] using gap)
      have next := ih sy (fun i hi => signed i (List.mem_append_right _ hi)) yz
        (by change ys.length≤_; change (b++ys).length≤_ at budget; simp only [List.length_append] at budget; omega)
        (List.chain'_cons.mp gaps).2
      simpa only [List.forall_mem_cons] using And.intro bz next

private theorem chain_bound (p : ι → ℕ) (g : ℕ) (a : ι) (xs : List ι)
    (edges : (a::xs).Chain' (fun x y => near p g x y)) :
    ∀ y∈a::xs, p y≤p a+xs.length*g := by
  induction xs generalizing a with
  | nil => simp
  | cons b xs ih =>
    obtain ⟨ab,tail⟩ := List.chain'_cons.mp edges
    have step : p b≤p a+g := of_decide_eq_true ab
    intro y member
    rcases List.mem_cons.mp member with rfl|beyond
    · omega
    · have h := ih b tail y beyond
      simp only [List.length_cons, Nat.add_mul,one_mul]
      omega

/-- All components vanish separately and any two exponents in one component
are within (component length − 1) times the gap threshold. -/
theorem partition (p : ι → ℕ) (v : ι → ℤ) (xs : List ι)
    (ordered : xs.Pairwise (fun i j => p i≤p j))
    (signed : ∀ i∈xs, |v i|=(2:ℤ)^p i) (zero : (xs.map v).sum=0) :
    let g := Nat.clog 2 xs.length
    (clusters p g xs).flatten=xs ∧ ∀ b∈clusters p g xs,
      (b.map v).sum=0 ∧ ∀ x∈b, ∀ y∈b, p y≤p x+(b.length-1)*g := by
  intro g
  let bs := clusters p g xs
  have flat : bs.flatten=xs := List.flatten_splitBy ..
  have sums := blocks_zero p v g bs (flat ▸ ordered) (flat ▸ signed) (flat ▸ zero)
    (flat ▸ Nat.le_pow_clog (by decide : 1<2) xs.length) (List.chain'_getLast_head_splitBy ..)
  refine ⟨flat,fun b hb => ⟨sums b hb,?_⟩⟩
  have edges := List.chain'_of_mem_splitBy hb
  have sort : b.Pairwise (fun x y=>p x≤p y) :=
    (flat ▸ ordered).sublist (List.sublist_flatten_of_mem (l:=b) (L:=bs) hb)
  intro x hx y hy
  cases b with
  | nil => simp at hx
  | cons a ys =>
    have h := chain_bound p g a ys edges y hy
    have low : p a≤p x := sort.rel_head_of_rel_head_head hx le_rfl
    simpa using h.trans (Nat.add_le_add_right low _)

open Finset

/-- A nonempty vanishing subfamily with no nonempty proper vanishing subfamily. -/
def MinimalZero (v : ι → ℤ) (s : Finset ι) : Prop :=
  s.Nonempty ∧ ∑ i∈s, v i=0 ∧ ∀ t ⊂ s, t.Nonempty → ∑ i∈t, v i≠0

private theorem geom_all (H : ℕ) : (∑ k∈range H, (2:ℤ)^k)=2^H-1 := by
  induction H with
  | zero => simp
  | succ H ih => rw [sum_range_succ,ih,pow_succ]; ring

/-- For one term, the combined weight charged over all cuts is strictly less
than a single power at H. The inequality is the finite geometric series. -/
private theorem geometric (u W H : ℕ) :
    (∑ r∈range W, if u+r<H then (2:ℤ)^(u+r) else 0) ≤ 2^H-1 := by
  let R := (range W).filter fun r => u+r<H
  have incl : R.image (fun r => u+r) ⊆ range H := by
    intro k hk
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (mem_filter.mp hr).2
  calc
    _ = ∑ r∈R, (2:ℤ)^(u+r) := by simp [R,sum_filter]
    _ = ∑ k∈R.image (fun r => u+r), (2:ℤ)^k := by
      rw [sum_image]; intro a _ b _ eq; omega
    _ ≤ ∑ k∈range H, (2:ℤ)^k := sum_le_sum_of_subset_of_nonneg incl (by intros; positivity)
    _ = 2^H-1 := geom_all H

private theorem cut_mass [DecidableEq ι] (p : ι → ℕ) (v : ι → ℤ) {s L : Finset ι}
    (signed : ∀ i∈s, |v i|=(2:ℤ)^p i) (minimal : MinimalZero v s)
    (proper : L ⊂ s) (nonempty : L.Nonempty) {hi : ℕ} (above : ∀ i∈s\L, hi≤p i) :
    (2:ℤ)^hi≤∑ i∈L, (2:ℤ)^p i := by
  have div : (2:ℤ)^hi ∣ ∑ i∈s\L, v i := by
    apply Finset.dvd_sum
    intro i mem
    apply (dvd_abs ..).mp
    rw [signed i (mem_sdiff.mp mem).1]
    exact pow_dvd_pow _ (above i mem)
  have add := (sum_sdiff (f:=v) proper.1).trans minimal.2.1
  have ld : (2:ℤ)^hi∣∑ i∈L, v i := by convert dvd_neg.mpr div using 1; omega
  have lower := Int.le_of_dvd (abs_pos.mpr (minimal.2.2 L proper nonempty)) ((dvd_abs ..).mpr ld)
  exact lower.trans ((abs_sum_le_sum_abs ..).trans_eq (sum_congr rfl fun i hi => signed i (proper.1 hi)))

/-- Across an empty exponent gap there are at least 2^(gap size) lower terms.
Thus consecutive occupied exponents in the same minimal block are close,
even though other blocks in the partition may be interleaved with it. -/
theorem minimal_gap (p : ι → ℕ) (v : ι → ℤ) {s : Finset ι}
    (signed : ∀ i∈s, |v i|=(2:ℤ)^p i) (minimal : MinimalZero v s)
    {x y : ι} (hx : x∈s) (hy : y∈s) (inc : p x<p y)
    (gap : ∀ i∈s, p i≤p x ∨ p y≤p i) :
    let low := s.filter (fun i => p i≤p x)
    2^(p y-p x)≤low.card ∧ p y-p x≤Nat.log 2 (s.card-1) := by
  classical
  intro low
  have sub : low ⊂ s := (filter_subset _ _).ssubset_of_ne (by
    intro eq
    have mem : y∈s.filter (fun i => p i≤p x) := eq.symm ▸ hy
    exact (not_le_of_gt inc) (mem_filter.mp mem).2)
  have weight := cut_mass p v signed minimal sub ⟨x,mem_filter.mpr ⟨hx,le_rfl⟩⟩
    (hi:=p y) (by intro i hi; obtain ⟨hs,outside⟩ := mem_sdiff.mp hi
                  exact (gap i hs).resolve_left (fun h => outside (mem_filter.mpr ⟨hs,h⟩)))
  have cap := sum_le_sum (s:=low) (fun i h => pow_le_pow_right₀ (a:=(2:ℤ)) (by decide)
    (show p i≤p x from (mem_filter.mp h).2))
  simp only [sum_const,nsmul_eq_mul] at cap
  have reduce : (2:ℤ)^(p y-p x)≤(low.card:ℤ) := by
    apply le_of_mul_le_mul_right (a:=(2:ℤ)^(p x)) _ (by positivity)
    rw [←pow_add,Nat.sub_add_cancel inc.le]
    exact weight.trans cap
  have count : 2^(p y-p x)≤low.card := by exact_mod_cast reduce
  refine ⟨count,Nat.le_log_of_pow_le (by decide) (count.trans ?_)⟩
  have := card_lt_card sub
  omega

/-- A minimal zero family has sharp exponent diameter at most its number of
terms minus two. Normalize the divisibility lower bound at each intermediate
cut to 2^H. Each term below H then pays strictly less than 2^H in total. -/
theorem sharp_diameter (p : ι → ℕ) (v : ι → ℤ) {s : Finset ι}
    (signed : ∀ i∈s, |v i|=(2:ℤ)^p i) (minimal : MinimalZero v s)
    {x y : ι} (hx : x∈s) (hy : y∈s) : p y-p x≤s.card-2 := by
  classical
  by_cases order : p y≤p x
  · omega
  let H := p y
  let W := H-p x
  have cuts (r : ℕ) (hr : r∈range W) :
      (2:ℤ)^H ≤ ∑ i∈s, if p i+r<H then (2:ℤ)^(p i+r) else 0 := by
    have rr : r<H-p x := mem_range.mp hr
    let L := s.filter fun i => p i+r<H
    have inL : x∈L := mem_filter.mpr ⟨hx,by omega⟩
    have outL : y∉L := by simp [L,H]
    have strict : L ⊂ s := (filter_subset _ _).ssubset_of_ne (by intro eq; apply outL; change y∈s.filter _; rw [eq]; exact hy)
    have weight := cut_mass p v signed minimal strict ⟨x,inL⟩ (hi:=H-r) (by
      intro i mem
      obtain ⟨hs,outside⟩ := mem_sdiff.mp mem
      have above : ¬p i+r<H := fun h=>outside (mem_filter.mpr ⟨hs,h⟩)
      omega)
    calc
      (2:ℤ)^H = 2^(H-r)*2^r := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
      _ ≤ (∑ i∈L, (2:ℤ)^p i)*2^r := mul_le_mul_of_nonneg_right weight (by positivity)
      _ = ∑ i∈L, (2:ℤ)^(p i+r) := by simp [sum_mul,pow_add]
      _ = _ := by simp [L,sum_filter]
  have budget := sum_le_sum cuts
  rw [sum_comm] at budget
  have noCharge : (∑ r∈range W, if p y+r<H then (2:ℤ)^(p y+r) else 0)=0 := by simp [H]
  rw [← sum_erase_add _ _ hy,noCharge,add_zero] at budget
  have upper := sum_le_sum (s:=s.erase y) (fun i _ => geometric (p i) W H)
  simp only [sum_const,card_range,nsmul_eq_mul] at budget upper
  have xy : x≠y := by rintro rfl; omega
  have cp : 0<((s.erase y).card:ℤ) := by exact_mod_cast card_pos.mpr ⟨x,mem_erase.mpr ⟨xy,hx⟩⟩
  have pay := mul_lt_mul_of_pos_left (show (2:ℤ)^H-1<2^H by omega) cp
  have less : (W:ℤ)<(s.erase y).card := lt_of_mul_lt_mul_right ((budget.trans upper).trans_lt pay) (by positivity)
  have size : W<(s.erase y).card := by exact_mod_cast less
  rw [card_erase_of_mem hy] at size
  change p y-p x≤_
  dsimp [W,H] at size
  omega

/-- Choose a minimal nonempty vanishing subfamily. Indices distinguish any
two occurrences with the same exponent and sign. -/
private theorem minimal_block (v : ι → ℤ) {s : Finset ι} (nonempty : s.Nonempty)
    (zero : ∑ i∈s, v i=0) : ∃ t⊆s, MinimalZero v t := by
  classical
  let choices := s.powerset.filter fun t=>t.Nonempty ∧ ∑ i∈t, v i=0
  have candidate : s∈choices := mem_filter.mpr ⟨mem_powerset.mpr (subset_refl _),nonempty,zero⟩
  obtain ⟨t,member,least⟩ := choices.exists_min_image Finset.card ⟨s,candidate⟩
  obtain ⟨ins,nt,zt⟩ := mem_filter.mp member
  refine ⟨t,mem_powerset.mp ins,nt,zt,?_⟩
  intro u proper nu zu
  have hc : u∈choices := mem_filter.mpr ⟨mem_powerset.mpr (proper.1.trans (mem_powerset.mp ins)),nu,zu⟩
  exact (not_lt_of_ge (least u hc)) (card_lt_card proper)

/-- A disjoint partition of the input occurrences into minimal zero-sum
blocks. Each term appears exactly once, including repeated signed powers. -/
theorem minimal_partition [DecidableEq ι] (v : ι → ℤ) (s : Finset ι)
    (zero : ∑ i∈s, v i=0) :
    ∃ B : Finset (Finset ι), B.biUnion id=s ∧ B.toSet.PairwiseDisjoint id ∧
      ∀ b∈B, MinimalZero v b := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with empty|ne
    · exact ⟨∅,by simp [empty],by simp,by simp⟩
    obtain ⟨t,sub,good⟩ := minimal_block v ne zero
    have proper : s\t ⊂ s := sdiff_subset.ssubset_of_ne (by
      intro eq
      obtain ⟨i,hi⟩ := good.1
      have inside : i∈s\t := eq.symm ▸ sub hi
      exact (mem_sdiff.mp inside).2 hi)
    have rest : ∑ i∈s\t, v i=0 := by
      have eq := sum_sdiff (f:=v) sub
      rw [good.2.1,add_zero,zero] at eq
      exact eq
    obtain ⟨B,cover,sep,all⟩ := ih (s\t) proper rest
    refine ⟨insert t B,?_,?_,?_⟩
    · rw [biUnion_insert,cover]
      simpa only [id_eq] using union_sdiff_of_subset sub
    · intro a ha b hb different
      have cross {u} (hu : u∈B) : Disjoint t u := by
        apply disjoint_left.mpr
        intro i it iu
        have irest : i∈s\t := cover ▸ mem_biUnion.mpr ⟨u,hu,iu⟩
        exact (mem_sdiff.mp irest).2 it
      rcases mem_insert.mp ha with rfl|aB <;> rcases mem_insert.mp hb with rfl|bB
      · exact (different rfl).elim
      · exact cross bB
      · exact (cross aB).symm
      · exact sep aB bB different
    · simpa only [forall_mem_insert] using And.intro good all

/-- Sharp alternative to the gap partition. Its blocks are zero-sum submultisets
of indexed occurrences, and their diameter is bounded by their own size minus two. -/
theorem sharp_partition [DecidableEq ι] (p : ι → ℕ) (v : ι → ℤ) (s : Finset ι)
    (signed : ∀ i∈s, |v i|=(2:ℤ)^p i) (zero : ∑ i∈s, v i=0) :
    ∃ B : Finset (Finset ι), B.biUnion id=s ∧ B.toSet.PairwiseDisjoint id ∧
      ∀ b∈B, b.Nonempty ∧ ∑ i∈b, v i=0 ∧ ∀ x∈b, ∀ y∈b, p y-p x≤b.card-2 := by
  obtain ⟨B,cover,ds,all⟩ := minimal_partition v s zero
  refine ⟨B,cover,ds,?_⟩
  intro b hb
  have m := all b hb
  exact ⟨m.1,m.2.1,fun x hx y hy => sharp_diameter p v
    (fun i hi=>signed i (cover ▸ mem_biUnion.mpr ⟨b,hb,hi⟩)) m hx hy⟩

end PrimeFactors.SignedPowerClusters
