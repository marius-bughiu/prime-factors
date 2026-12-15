import PrimeFactors.TiltedDeterministic

/-! A single shared table with shorter prefixes for more failed local tests.
A giant row uses its own chunk width, measured in whole CRT periods. -/
namespace PrimeFactors.TiltedNested
open Finset

/-- Each residue class is stored for the first `width` periods permitted by
its number of failed tests. -/
noncomputable def table (M : ℕ) (failed width : ℕ → ℕ) : Finset ℕ :=
  (range M).biUnion fun a =>
    (range (width (failed a))).image fun j => a + M*j

/-- A row with d degenerate coordinates sees at most d failed tests. Every
chunk starts at a multiple of M, so the failure count is unchanged. -/
theorem cover {M T x d : ℕ} {failed width chunks : ℕ → ℕ}
    (mpos : 0 < M) (span : x < T*M) (good : failed (x%M) ≤ d)
    (nested : Antitone width) (capacity : T ≤ chunks d * width d) :
    ∃ i < chunks d, ∃ y ∈ table M failed width, x = y + M*(i*width d) := by
  have div : x / M < chunks d * width d :=
    ((Nat.div_lt_iff_lt_mul mpos).mpr span).trans_le capacity
  have pos : 0 < width d := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at div; exact Nat.not_lt_zero _ div)
  let r := x / M % width d
  let i := x / M / width d
  have ir : i < chunks d := (Nat.div_lt_iff_lt_mul pos).mpr div
  have rr : r < width (failed (x%M)) := (Nat.mod_lt _ pos).trans_le (nested good)
  refine ⟨i,ir,x%M + M*r,mem_biUnion.mpr ⟨x%M,mem_range.mpr (Nat.mod_lt x mpos),
    mem_image.mpr ⟨r,mem_range.mpr rr,rfl⟩⟩,?_⟩
  have eq : r + i * width d = x / M := Nat.mod_add_div' _ _
  rw [add_assoc, ← mul_add, eq, Nat.mod_add_div]

/-- Shell counts suffice to price the shared table. -/
theorem table_count (M n : ℕ) (failed width : ℕ → ℕ)
    (cap : ∀ a < M, failed a ≤ n) :
    (table M failed width).card ≤
      ∑ j ∈ range (n+1), ((range M).filter fun a => failed a = j).card * width j := by
  have maps : Set.MapsTo failed (↑(range M)) (↑(range (n+1))) :=
    fun a ha => mem_range.mpr (Nat.lt_succ_of_le (cap a (mem_range.mp ha)))
  calc
    _ ≤ ∑ a ∈ range M, width (failed a) := by
      unfold table
      exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le.trans_eq (card_range _))
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to maps (fun a => width (failed a))]
      exact sum_congr rfl fun _ _ =>
        sum_const_nat (fun _ ha => congrArg width (mem_filter.mp ha).2)

/-- Charge the increase from i to i+1 chunks only to rows with more than
i degenerate coordinates. The tail bounds can overlap arbitrarily. -/
theorem giant_count {α : Type*} (rows : Finset α) (n : ℕ)
    (bad : α → ℕ) (chunks upper : ℕ → ℕ) (mono : Monotone chunks)
    (cap : ∀ x ∈ rows, bad x ≤ n)
    (tail : ∀ i < n, (rows.filter fun x => i < bad x).card ≤ upper i) :
    (∑ x ∈ rows, chunks (bad x)) ≤ rows.card * chunks 0 +
      ∑ i ∈ range n, upper i * (chunks (i+1) - chunks i) := by
  have price (x : α) (hx : x ∈ rows) : chunks (bad x) = chunks 0 +
      ∑ i ∈ range n, if i < bad x then chunks (i+1) - chunks i else 0 := by
    have eq : (range n).filter (fun i => i < bad x) = range (bad x) := by
      ext i
      rw [mem_filter,mem_range,mem_range]
      exact and_iff_right_of_imp (fun h => h.trans_le (cap x hx))
    rw [← sum_filter,eq,sum_range_tsub mono,Nat.add_sub_of_le (mono (Nat.zero_le _))]
  rw [sum_congr rfl price, sum_add_distrib, sum_const, nsmul_eq_mul,Nat.cast_id, sum_comm]
  apply Nat.add_le_add_left
  refine sum_le_sum fun i hi => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id]
  exact Nat.mul_le_mul_right _ (tail i (mem_range.mp hi))

/-- If all stored prefixes fit in T periods, order certification up to T*M
covers every positive difference between two stored exponents. -/
theorem table_lt {M T y : ℕ} {failed width : ℕ → ℕ}
    (cap : ∀ j, width j ≤ T) (hy : y ∈ table M failed width) : y < T*M := by
  obtain ⟨a,ha,hy⟩ := mem_biUnion.mp hy
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have lt := (mem_range.mp hj).trans_le (cap _)
  have bound := Nat.mul_le_mul_right M (Nat.succ_le_of_lt lt)
  rw [Nat.succ_mul, Nat.mul_comm j M, Nat.add_comm] at bound
  exact lt_of_lt_of_le (Nat.add_lt_add_right (mem_range.mp ha) _) bound

/-- Two powers from the table cannot agree after reduction to a group
whose first positive return exceeds the certified preflight bound. -/
theorem power_unique {G : Type*} [Group G] {v : G} {limit x y : ℕ}
    (clear : ∀ h : ℕ, 0 < h → h ≤ limit → v^h ≠ 1)
    (hx : x < limit) (hy : y < limit) (eq : v^x = v^y) : x = y := by
  have contradiction {i j : ℕ} (lt : i < j) (top : j < limit) (e : v^i = v^j) : False := by
    apply clear (j-i) (Nat.sub_pos_of_lt lt) ((Nat.sub_le _ _).trans top.le)
    apply mul_right_cancel (b:=v^i)
    rw [← pow_add,Nat.sub_add_cancel lt.le,one_mul,e]
  exact (lt_trichotomy x y).elim (fun h => (contradiction h hy eq).elim)
    (fun h => h.elim id fun h => (contradiction h hx eq.symm).elim)

open TiltedPrimes TiltedStripping TiltedBSGS
open private PrimeFactors.TiltedDeterministic.list_length from PrimeFactors.TiltedDeterministic

set_option exponentiation.threshold 4096
set_option maxRecDepth 10000

/-- Squarefree modulus 307# / 6. -/
abbrev modulus : ℕ :=
  104573397617930404342169687580681807543696249153745640824482322945342353967722800590322877462181090964462743958875590692245

abbrev height : ℕ :=
  1481196432792547286100130999475319579677459683744082423378881295099782335694798682594928499146803313498688700546180588646883

abbrev cutoff : ℕ :=
  113351703035475578764190936717346920295422924648887013512234356

private abbrev P : ℕ := 2^1024
private abbrev E : ℕ := 12*modulus*P/(cutoff+1)
private abbrev delta : ℕ := P - 707*P/1000

/-- The selected cutoff and integer height satisfy the same public width
inequality as the original tilted trace construction. -/
theorem price :
    (cutoff*delta+E)^2 < 4*cutoff*P*(24*modulus^2)*(2*height-1) := by
  decide +kernel

abbrev limit : ℕ := 5*2^408

/-- W=2H-1 signed positions and shifts below M fit after rounding up to
complete periods. This holds for every selected period at most m. -/
theorem padded {M T : ℕ} (mp : 0 < M) (small : M ≤ modulus)
    (ceil : T = (2*height+2*M-3)/M) :
    2*height+M-2 ≤ T*M ∧ T*M < limit := by
  have hi : 2*height+2*modulus-3 < limit := by decide +kernel
  have div := Nat.div_add_mod (2*height+2*M-3) M
  have rem := Nat.mod_lt (2*height+2*M-3) mp
  rw [← ceil,Nat.mul_comm M] at div
  omega

private def atoms : List ℕ := (List.range 308).filter fun r => decide (3 < r ∧ r.Prime)
private def stride : List ℕ := [2,2,2,3] ++ atoms ++ atoms

set_option maxHeartbeats 600000 in
private theorem stride_spec :
    stride.prod = 24*modulus^2 ∧ (∀ r ∈ stride, Nat.Prime r) ∧ stride.length = 126 := by
  refine ⟨by decide +kernel,?_,by decide +kernel⟩
  have pr : ∀ r ∈ atoms, Nat.Prime r := by
    intro r hr
    exact (of_decide_eq_true (List.mem_filter.mp hr).2).2
  intro r hr
  simp only [stride,List.mem_append] at hr
  rcases hr with (h|h)|h
  · have small : ∀ u ∈ ([2,2,2,3] : List ℕ), Nat.Prime u := by decide
    exact small r h
  · exact pr _ h
  · exact pr _ h

noncomputable def factors (h : ℕ) := stride ++ h.primeFactorsList

theorem factors_spec {h : ℕ} (pos : 0 < h) (small : h ≤ limit) :
    (factors h).prod = 24*modulus^2*h ∧ (∀ r ∈ factors h, Nat.Prime r) ∧
    (factors h).length ≤ 536 ∧ h.sqrt < 2^206 := by
  have pm : ∀ r ∈ h.primeFactorsList, Nat.Prime r :=
    fun _ hr => Nat.prime_of_mem_primeFactorsList hr
  have sz := PrimeFactors.TiltedDeterministic.list_length _ pm
  rw [Nat.prod_primeFactorsList pos.ne'] at sz
  have lt : h < 2^411 := lt_of_le_of_lt small (by decide +kernel)
  have short : h.primeFactorsList.length < 411 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (sz.trans_lt lt)
  unfold factors
  refine ⟨?_,?_,?_,Nat.sqrt_lt.mpr (lt.trans (by decide +kernel))⟩
  · rw [List.prod_append,stride_spec.1,Nat.prod_primeFactorsList pos.ne']
  · intro r hr
    exact (List.mem_append.mp hr).elim (stride_spec.2.1 r) (pm r)
  · rw [List.length_append,stride_spec.2.2]
    omega

/-- Exact rectangle for both whole-product returns and local certification.
After the first whole-product miss the same powers can be reused. -/
theorem selection :
    limit = (2^205)*(5*2^203) ∧ limit = 2*(5*2^407) ∧
    bases.card*(2^205+5*2^203) < 2^215 ∧ bases.card*536 = 241200 ∧
    bases.card*2^206 < 2^215 := by
  rw [bases_card]
  decide +kernel

theorem returns {G : Type*} [Group G] (v : G) :
    (∃ j k, Hit v (2^205) (5*2^203) (5*2^407) j k) ↔
      ∃ h : ℕ, 0 < h ∧ h ≤ limit ∧ v^h = 1 := by
  rw [hit_iff (by decide +kernel) (selection.2.1.symm.trans selection.1).le,← selection.2.1]

/-- The same 450 bases also support products of 87 distinct primes when
using the actual largest base. Only their number is needed. -/
theorem stronger_bound {p D : ℕ} (hp : p.Prime) (width : 2^1023 ≤ p) (pos : 0 < D)
    (b : ℕ → (ZMod p)ˣ) (lift : ∀ a ∈ bases, (b a : ZMod p) = (a : ZMod p))
    (killed : ∀ a ∈ bases, b a ^ D = 1) : 2^314 < D := by
  have product : (3181:ℕ)^87 < 2^1023 := by decide +kernel
  have count : 2^314 < bases.card.choose 87 := by
    rw [bases_card,Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  have cap : ∀ a ∈ bases, a ≤ 3181 := fun _ ha => Nat.le_of_lt_succ (mem_bases.mp ha).1
  have bound := wideModulus_order_obstruction (Q := 1) hp pos (product.trans_le width)
    bases (fun _ ha => bases_prime ha) cap b lift (fun a ha => by rw [pow_one,killed a ha])
  rw [Nat.gcd_one_right, one_mul] at bound
  exact count.trans_le bound

/-- If every base gives a return and all scans finish without a split,
the combined order gives at most 2^397 possible sums. -/
theorem joint {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (width : 2^1023 ≤ p) (bp : p ≤ 2^1024) (bq : q ≤ 2^1024)
    (u : ℕ → (ZMod (p*q))ˣ) (lift : ∀ a ∈ bases, (u a : ZMod (p*q)) = (a : ZMod (p*q)))
    (h d : ℕ → ℕ) (kept : ∀ a ∈ bases, 0 < h a ∧ h a ≤ limit ∧
      (u a ^ (24*modulus^2 : ℕ))^(h a) = 1 ∧
      scan (u a) (24*modulus^2*h a) (factors (h a)) = .inr (d a)) :
    let D := bases.lcm d
    2^314 < D ∧ p+q ∈ sums (p*q) D (2^1025) ∧ (sums (p*q) D (2^1025)).card ≤ 2^397 := by
  intro D
  have cert (a : ℕ) (ha : a ∈ bases) :
      d a ∣ p-1 ∧ d a ∣ q-1 ∧ orderOf (localUnit (u a) (dvd_mul_right p q)) = d a := by
    obtain ⟨pos,small,kill,scanEq⟩ := kept a ha
    rw [←pow_mul] at kill
    have facts := factors_spec pos small
    have spec := strip_or_split (h:=1) (L:=24*modulus^2*h a) hp hq (u a)
      (by rw [mul_one]; exact kill) (factors (h a)) facts.1 facts.2.1
    rw [pow_one,scanEq] at spec
    exact ⟨spec.2.2.2.2.1,spec.2.2.2.2.2.1,spec.2.2.1⟩
  have dp : D ∣ p-1 := Finset.lcm_dvd fun a ha => (cert a ha).1
  have dq : D ∣ q-1 := Finset.lcm_dvd fun a ha => (cert a ha).2.1
  have pos := Nat.pos_of_dvd_of_pos dp (Nat.sub_pos_of_lt hp.one_lt)
  have large : 2^314 < D := by
    apply stronger_bound hp width pos (fun a => localUnit (u a) (dvd_mul_right p q))
    · intro a ha
      change ZMod.castHom (dvd_mul_right p q) (ZMod p) (u a : ZMod (p*q)) = _
      rw [lift a ha,map_natCast]
    · intro a ha
      apply orderOf_dvd_iff_pow_eq_one.mp
      rw [(cert a ha).2.2]
      exact Finset.dvd_lcm ha
  have mem := (bounded_sums ne bp bq ((by decide +kernel : 2^310 ≤ 2^314).trans large.le)
    (square_modulus hp hq dp dq).2).1
  have cap : (2^1025-1)/D^2 ≤ (2^1025-1)/(2^314)^2 :=
    Nat.div_le_div_left (Nat.pow_le_pow_left large.le 2) (by decide +kernel)
  exact ⟨large,mem,(card_sums _ _ _).trans ((Nat.succ_le_succ cap).trans (by decide +kernel))⟩

end PrimeFactors.TiltedNested
