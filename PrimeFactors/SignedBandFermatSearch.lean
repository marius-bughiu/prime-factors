import PrimeFactors.SignedMaskEncoding
import PrimeFactors.Fermat
import Mathlib.Combinatorics.Colex

/-! Every move away from the sign partition subtracts the same unsigned
binary power from the positive and negative group magnitudes. Intersecting
the resulting submask values with two translated square sets gives a
product-only test and permits jumps over empty intervals. -/
namespace PrimeFactors.SignedBandFermatSearch
open Finset SignedBinaryWeight

/-- Magnitudes of the terms satisfying a predicate, added without signs. -/
noncomputable def magnitude (xs : List Digit) (choose : Digit→Bool) : ℕ :=
  ((xs.filter choose).map (fun d => 2^d.1)).sum

noncomputable def positive (xs : List Digit) := magnitude xs Prod.snd
noncomputable def negative (xs : List Digit) := magnitude xs (fun d => !d.2)
noncomputable def positions (xs : List Digit) := (xs.map Prod.fst).toFinset
noncomputable def binary (s : Finset ℕ) : ℕ := ∑ i∈s, 2^i

/-- Moving a digit of either sign decreases both oriented square candidates
by its absolute value. -/
theorem move_value (xs : List Digit) (keep : Digit→Bool) :
    let E := magnitude xs (fun d => keep d != d.2)
    value (xs.filter keep) = (positive xs:ℤ)-E ∧
    value (xs.filter (fun d => !keep d)) = (E:ℤ)-negative xs := by
  induction xs with
  | nil => simp [magnitude,positive,negative,value]
  | cons d xs ih =>
    cases a : d.2 <;> cases b : keep d <;>
      simp [magnitude,positive,negative,value,List.filter_cons,a,b,term,sign] at ih ⊢ <;> omega

private theorem magnitude_bits (xs : List Digit) (distinct : (xs.map Prod.fst).Nodup)
    (choose : Digit→Bool) : magnitude xs choose = binary (positions (xs.filter choose)) := by
  have nd := ((List.filter_sublist (p:=choose) (l:=xs)).map Prod.fst).nodup distinct
  simp only [magnitude,binary,positions,List.sum_toFinset _ nd,List.map_map,Function.comp_def]

/-- Every subset of occupied positions prescribes exactly which signs to change. -/
private theorem correction (xs : List Digit) (distinct : (xs.map Prod.fst).Nodup)
    (a : Finset ℕ) (sub : a⊆positions xs) :
    magnitude xs (fun d => (if d.1∈a then !d.2 else d.2) != d.2) = binary a := by
  rw [magnitude_bits xs distinct]
  congr 1
  ext i
  simp only [positions,List.mem_toFinset,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨d,⟨_,ch⟩,rfl⟩
    by_contra no
    simp [no] at ch
  · intro hi
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (sub hi))
    exact ⟨d,⟨hd,by cases v : d.2 <;> simp [hi,v]⟩,rfl⟩

/-- Exact ordinary-bit description of all complementary partitions with
prescribed positive midpoint and negative gap squares. -/
theorem attainable {xs : List Digit} (distinct : (xs.map Prod.fst).Nodup) (a g : ℕ) :
    (∃ keep : Digit→Bool, value (xs.filter keep)=(a:ℤ)^2 ∧
      value (xs.filter (fun d => !keep d))= -(g:ℤ)^2) ↔
    ∃ e : ℕ, e.bitIndices.toFinset⊆positions xs ∧
      e+a^2=positive xs ∧ e+g^2=negative xs := by
  constructor
  · rintro ⟨keep,h₁,h₂⟩
    let bad := fun d : Digit => keep d != d.2
    let e := magnitude xs bad
    have moves := move_value xs keep
    refine ⟨e,?_,?_,?_⟩
    · have eq : e.bitIndices.toFinset=positions (xs.filter bad) := by
        dsimp only [e]
        rw [magnitude_bits xs distinct,binary,toFinset_bitIndices_twoPowSum]
      rw [eq]
      intro i hi
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,(List.mem_filter.mp hd).1,rfl⟩)
    · exact_mod_cast (show (e:ℤ)+(a:ℤ)^2=positive xs by
        change magnitude xs (fun d => keep d != d.2)+(a:ℤ)^2=_; linarith [moves.1])
    · exact_mod_cast (show (e:ℤ)+(g:ℤ)^2=negative xs by
        change magnitude xs (fun d => keep d != d.2)+(g:ℤ)^2=_; linarith [moves.2])
  · rintro ⟨e,sub,ep,em⟩
    let A := e.bitIndices.toFinset
    let keep := fun d : Digit => if d.1∈A then !d.2 else d.2
    have m : magnitude xs (fun d => keep d != d.2)=e := by
      change magnitude xs (fun d => (if d.1∈A then !d.2 else d.2) != d.2) = e
      rw [correction xs distinct A sub]
      exact twoPowSum_toFinset_bitIndices e
    obtain ⟨p,q⟩ := move_value xs keep
    rw [m] at p q
    refine ⟨keep,?_,?_⟩
    · rw [←ep] at p; push_cast at p; linarith
    · rw [←em] at q; push_cast at q; linarith

theorem public_word (n a g : ℕ) :
    (∃ keep : Digit→Bool, value ((target n).filter keep)=(a:ℤ)^2 ∧
      value ((target n).filter (fun d => !keep d))= -(g:ℤ)^2) ↔
    ∃ e : ℕ, e.bitIndices.toFinset⊆positions (target n) ∧
      e+a^2=positive (target n) ∧ e+g^2=negative (target n) :=
  attainable (target_distinct n) a g

/-- The same criterion for the repository's public exponent mask, with the
second group automatically its complement. -/
theorem mask_iff (n a g : ℕ) :
    (∃ f : ℕ→Bool, SignedMaskEncoding.selected f n=(a:ℤ)^2 ∧
      SignedMaskEncoding.selected (fun i => !f i) n= -(g:ℤ)^2) ↔
    ∃ e : ℕ, e.bitIndices.toFinset⊆positions (target n) ∧
      e+a^2=positive (target n) ∧ e+g^2=negative (target n) := by
  rw [←public_word]
  constructor
  · rintro ⟨f,h⟩
    exact ⟨fun d => f d.1,h⟩
  · rintro ⟨keep,h₁,h₂⟩
    let f := fun i => decide (i∈positions ((target n).filter keep))
    have same (d : Digit) (hd : d∈target n) : f d.1=keep d := by
      have char : d.1∈positions ((target n).filter keep) ↔ keep d=true := by
        constructor
        · intro inside
          obtain ⟨u,hu,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp inside)
          have ud := List.inj_on_of_nodup_map (target_distinct n) (List.mem_filter.mp hu).1 hd eq
          exact ud ▸ (List.mem_filter.mp hu).2
        · intro on
          exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hd,on⟩,rfl⟩)
      simp [f,char]
    have left := List.filter_congr (l:=target n) same
    have right := List.filter_congr (l:=target n) (fun d hd => congrArg Bool.not (same d hd))
    exact ⟨f,by simpa only [SignedMaskEncoding.selected,left] using h₁,
      by simpa only [SignedMaskEncoding.selected,right] using h₂⟩

/-- Greedy predecessor among submasks whose positions are listed from
most significant to least significant. -/
noncomputable def greedy : List ℕ → ℕ → Finset ℕ
  | [], _ => ∅
  | i::xs, c => if 2^i≤c then insert i (greedy xs (c-2^i)) else greedy xs c

private theorem below {A : Finset ℕ} {i : ℕ} (h : ∀ j ∈ A, j < i) : binary A < 2^i := by
  have range_sum (k : ℕ) : (∑ j ∈ range k, (2:ℕ)^j)+1=2^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,pow_succ]; omega
  have le : binary A≤∑ j ∈ range i,(2:ℕ)^j :=
    sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr (h j hj)) (by simp)
  have := range_sum i
  omega

/-- One high-to-low pass gives the greatest eligible submask below the cap. -/
theorem greatest (xs : List ℕ) (desc : xs.Pairwise (·>·)) (c : ℕ) :
    greedy xs c⊆xs.toFinset ∧ binary (greedy xs c)≤c ∧
      ∀ A⊆xs.toFinset, binary A≤c → binary A≤binary (greedy xs c) := by
  induction xs generalizing c with
  | nil =>
    simp [greedy,binary]
  | cons i xs ih =>
    obtain ⟨lt,sorted⟩ := List.pairwise_cons.mp desc
    have no : i ∉ xs.toFinset := by
      intro hi
      exact (lt i (List.mem_toFinset.mp hi)).false
    rw [List.toFinset_cons,greedy]
    by_cases fit : 2^i≤c
    · rw [if_pos fit]
      obtain ⟨sub,cap,best⟩ := ih sorted (c-2^i)
      have fresh : i∉greedy xs (c-2^i) := fun hi => no (sub hi)
      have eq : binary (insert i (greedy xs (c-2^i))) = 2^i+binary (greedy xs (c-2^i)) :=
        sum_insert fresh
      refine ⟨insert_subset_insert _ sub,eq ▸ (by omega),?_⟩
      intro A HA hA
      rw [eq]
      by_cases has : i∈A
      · have tail : A.erase i ⊆ xs.toFinset := by
          intro j hj
          exact (mem_insert.mp (HA (mem_of_mem_erase hj))).resolve_left (ne_of_mem_erase hj)
        have eqA : 2^i+binary (A.erase i)=binary A := add_sum_erase _ _ has
        have := best _ tail (by omega)
        omega
      · have bound := below (A:=A) (i:=i) (fun j hj => lt j (List.mem_toFinset.mp
          ((mem_insert.mp (HA hj)).resolve_left (fun eq => has (eq ▸ hj)))))
        omega
    · rw [if_neg fit]
      obtain ⟨sub,cap,best⟩ := ih sorted c
      refine ⟨sub.trans (subset_insert ..),cap,?_⟩
      intro A HA hA
      apply best _ _ hA
      intro j hj
      rcases mem_insert.mp (HA hj) with rfl|ok
      · have one : 2^j≤binary A := single_le_sum (f:=fun a : ℕ => 2^a) (fun _ _ => Nat.zero_le _) hj
        omega
      · exact ok

/-- Largest e≤c with A−e square, or no such nonnegative e. -/
noncomputable def downSquare (A c : ℕ) : Option ℕ :=
  let v := ceilSqrt (A-c)
  if v^2≤A then some (A-v^2) else none

private theorem downward {A c v : ℕ} (hc : c≤A) (out : downSquare A c=some v) :
    v≤c ∧ ∃ z, v+z^2=A := by
  simp only [downSquare] at out
  split_ifs at out with ok
  · simp only [Option.some.injEq] at out
    have floor := ceilSqrt_le_iff.mp (le_refl (ceilSqrt (A-c)))
    exact ⟨by omega,ceilSqrt (A-c),by omega⟩

private theorem square_preserves {A c e z : ℕ} (le : e≤c) (sol : e+z^2=A) :
    ∃ v, downSquare A c=some v ∧ e≤v := by
  have base : A-c≤z^2 := by omega
  have sq := Nat.pow_le_pow_left (ceilSqrt_le_iff.mpr base) 2
  have ok : ceilSqrt (A-c)^2≤A := by omega
  exact ⟨A-ceilSqrt (A-c)^2,by simp [downSquare,ok],by omega⟩

/-- An entire search pass computes three successive predecessors. A
negative translated square remainder ends the intersection. -/
noncomputable def pass (xs : List ℕ) (P M c : ℕ) : Option ℕ :=
  (downSquare P (binary (greedy xs c))).bind (downSquare M)

/-- No possible correction is skipped by a pass. -/
theorem preserves {xs : List ℕ} (desc : xs.Pairwise (·>·)) {P M c e a g : ℕ}
    (sub : e.bitIndices.toFinset⊆xs.toFinset) (le : e≤c)
    (first : e+a^2=P) (second : e+g^2=M) :
    ∃ v, pass xs P M c=some v ∧ e≤v := by
  have base := (greatest xs desc c).2.2 _ sub (show binary e.bitIndices.toFinset≤c by
    simpa [binary] using le)
  rw [binary,twoPowSum_toFinset_bitIndices] at base
  obtain ⟨u,hu,eu⟩ := square_preserves base first
  obtain ⟨v,hv,ev⟩ := square_preserves eu second
  exact ⟨v,by simp [pass,hu,hv],ev⟩

/-- A fixed point satisfies the bit and both square conditions. Otherwise
a successful pass strictly lowers the cap, so iteration terminates. -/
theorem pass_spec {xs : List ℕ} (desc : xs.Pairwise (·>·)) {P M c v : ℕ}
    (cp : c≤P) (cm : c≤M) (out : pass xs P M c=some v) :
    v<c ∨ (v=c ∧ c.bitIndices.toFinset⊆xs.toFinset ∧
      (∃ a, c+a^2=P) ∧ (∃ g, c+g^2=M)) := by
  obtain ⟨sub,cap,_⟩ := greatest xs desc c
  unfold pass at out
  cases h : downSquare P (binary (greedy xs c)) with
  | none => simp [h] at out
  | some u =>
    simp only [h,Option.bind_some] at out
    obtain ⟨down,first⟩ := downward (cap.trans cp) h
    obtain ⟨lower,second⟩ := downward ((down.trans cap).trans cm) out
    by_cases vc : v=c
    · right
      have uc : u=c := by omega
      have hit : binary (greedy xs c)=c := by omega
      have bits : c.bitIndices.toFinset=greedy xs c := calc
        _ = (binary (greedy xs c)).bitIndices.toFinset := congrArg (fun n : ℕ => n.bitIndices.toFinset) hit.symm
        _ = _ := toFinset_bitIndices_twoPowSum _
      exact ⟨vc,bits ▸ sub,uc ▸ first,vc ▸ second⟩
    · left; omega

/-- The arithmetic promise at one ordinary correction value. -/
def Witness (xs : List ℕ) (P M e : ℕ) : Prop :=
  e.bitIndices.toFinset⊆xs.toFinset ∧ (∃ a, e+a^2=P) ∧ (∃ g, e+g^2=M)

/-- Stop at a certified fixed point, or when some predecessor is absent. -/
noncomputable def seek (xs : List ℕ) (P M c : ℕ) : Option ℕ :=
  match pass xs P M c with
  | none => none
  | some v => if _h : v<c then seek xs P M v else some v
termination_by c

/-- The terminating predecessor search returns the greatest witness below
the initial cap, and returns none exactly when there is no witness. -/
theorem outcome (xs : List ℕ) (desc : xs.Pairwise (·>·)) (P M c : ℕ) (cp : c≤P) (cm : c≤M) :
    match seek xs P M c with
    | none => ∀ e≤c, ¬Witness xs P M e
    | some v => v≤c ∧ Witness xs P M v ∧ ∀ e≤c, Witness xs P M e → e≤v := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    rw [seek]
    cases eq : pass xs P M c with
    | none =>
      intro e le witness
      obtain ⟨sub,⟨a,first⟩,g,second⟩ := witness
      obtain ⟨_,bad,_⟩ := preserves desc sub le first second
      rw [eq] at bad
      contradiction
    | some u =>
      have fence {e : ℕ} (le : e≤c) (w : Witness xs P M e) : e≤u := by
        obtain ⟨sub,⟨a,first⟩,g,second⟩ := w
        obtain ⟨v,hv,bound⟩ := preserves desc sub le first second
        rw [eq,Option.some.injEq] at hv
        subst v
        exact bound
      simp only
      split_ifs with smaller
      · have rest := ih u smaller (smaller.le.trans cp) (smaller.le.trans cm)
        cases found : seek xs P M u with
        | none =>
          simp only [found] at rest
          exact fun e le w => rest e (fence le w) w
        | some v =>
          simp only [found] at rest
          exact ⟨rest.1.trans smaller.le,rest.2.1,fun e le w => rest.2.2 e (fence le w) w⟩
      · rcases pass_spec desc cp cm eq with small|⟨rfl,w⟩
        · contradiction
        · exact ⟨le_rfl,w,fun _ le _ => le⟩

/-- Odd part of a square whose lowest occupied position is known. -/
private theorem strip_square {i k w : ℕ} (odd : Odd k) (eq : w^2=2^i*k) :
    ∃ r v : ℕ, i=r+r ∧ w=2^r*v ∧ v^2=k := by
  have kz := odd.pos.ne'
  have wz : w≠0 := by intro h; simp [h,kz] at eq
  obtain ⟨r,v,vo,wv⟩ := Nat.exists_eq_two_pow_mul_odd wz
  have E : 2^(r+r)*v^2=2^i*k := by simpa [wv,pow_add,mul_pow,pow_two,mul_mul_mul_comm] using eq
  have index := congrArg (fun n : ℕ => n.factorization 2) E
  have vf : (v^2).factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd (vo.pow.not_two_dvd_nat)
  have kf := Nat.factorization_eq_zero_of_not_dvd odd.not_two_dvd_nat
  simp only [Nat.factorization_mul (by positivity : (2:ℕ)^(r+r)≠0) (pow_ne_zero _ vo.pos.ne'),
    Nat.factorization_mul (by positivity : (2:ℕ)^i≠0) kz, Finsupp.add_apply,Nat.factorization_pow,
    Finsupp.smul_apply, Nat.prime_two.factorization_self, smul_eq_mul,mul_one,kf,vf,add_zero] at index
  simp only [Nat.factorization_eq_zero_of_not_dvd vo.not_two_dvd_nat, mul_zero, add_zero] at index
  refine ⟨r,v,index.symm,wv,?_⟩
  rw [index] at E
  exact Nat.eq_of_mul_eq_mul_left (by positivity) E

/-- A one-digit positive square lies at an even binary exponent. -/
theorem one_digit_square {i w : ℕ} (sq : w^2=2^i) : ∃ r : ℕ, i=r+r ∧ w=2^r := by
  obtain ⟨r,v,ir,wv,vs⟩ := strip_square (by decide : Odd (1:ℕ))
    (show w^2=2^i*1 by simpa using sq)
  have one : v=1 := by nlinarith
  exact ⟨r,ir,by simpa [one] using wv⟩

/-- Among odd numbers one away from 2^d, d≥2, the only square is
2^3+1=9. This also excludes the lower signed digit being negative. -/
private theorem odd_square {d v : ℕ} (large : 2≤d)
    (eq : v^2=2^d+1 ∨ v^2+1=2^d) : v=3 ∧ d=3 := by
  have four : 4∣(2:ℕ)^d := pow_dvd_pow 2 large
  obtain ⟨m,hm⟩ := four
  rcases eq with eq|eq
  · have vp : 1<v := by nlinarith [Nat.two_pow_pos d]
    have prod : (v-1)*(v+1)=2^d := by
      zify [show 1≤v by omega] at eq ⊢
      nlinarith
    have divL : v-1∣2^d := ⟨v+1,prod.symm⟩
    have divR : v+1∣2^d := ⟨v-1,(Nat.mul_comm ..).trans prod |>.symm⟩
    obtain ⟨a,_,ea⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp divL
    obtain ⟨b,_,eb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp divR
    have split {y e : ℕ} (h : y=2^e) : y=1 ∨ y=2 ∨ 4∣y := by
      rcases e with _|_|e
      · simp [h]
      · simp [h]
      · exact Or.inr (Or.inr (h ▸ pow_dvd_pow 2 (show 2≤e+2 by omega)))
    have dl := split ea
    have dr := split eb
    have val : v=3 := by omega
    refine ⟨val,Nat.pow_right_injective (by decide : 2≤2) ?_⟩
    rw [val] at eq
    change 2^d=(8:ℕ)
    omega
  · have red := (Nat.mod_modEq v 4).pow 2
    change (v%4)^2%4=v^2%4 at red
    have alt : v%4=0 ∨ v%4=1 ∨ v%4=2 ∨ v%4=3 := by omega
    rcases alt with a|a|a|a <;> rw [a] at red <;> norm_num at red <;> omega

/-- Complete classification for a positive square represented by two
separated signed powers. Its lower exponent is even and its upper one
is exactly three positions higher. The square root is three times the
power of two at half the lower exponent. -/
theorem two_digit_square {i d w : ℕ} (gap : 2≤d)
    (eq : w^2=2^(i+d)+2^i ∨ w^2+2^i=2^(i+d)) :
    ∃ r : ℕ, i=r+r ∧ d=3 ∧ w=3*2^r ∧ w^2=2^(i+d)+2^i := by
  have ev : Even ((2:ℕ)^d) := even_two.pow_of_ne_zero (by omega)
  rcases eq with plus|minus
  · have div : w^2=2^i*(2^d+1) := by simpa [pow_add,Nat.mul_add] using plus
    obtain ⟨r,v,ir,wv,vs⟩ := strip_square ev.add_one div
    obtain ⟨v3,d3⟩ := odd_square gap (Or.inl vs)
    exact ⟨r,ir,d3,by simp [wv,v3,Nat.mul_comm],plus⟩
  · have pos := Nat.two_pow_pos d
    have div : w^2=2^i*(2^d-1) := by
      rw [pow_add] at minus
      rw [Nat.mul_sub,Nat.mul_one]; omega
    have od : Odd (2^d-1:ℕ) := Nat.odd_iff.mpr (by have := Nat.even_iff.mp ev; omega)
    obtain ⟨_,v,_,_,vs⟩ := strip_square od div
    obtain ⟨v3,d3⟩ := odd_square gap (Or.inr (show v^2+1=2^d by omega))
    subst d v; norm_num at vs

end PrimeFactors.SignedBandFermatSearch
