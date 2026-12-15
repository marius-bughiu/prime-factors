import PrimeFactors.TiltedTrial

/-! Preflight for the tilted search. A table over the whole modulus finds a
common short return before the local gcd scan. If the table misses, no gcd
in that scan can equal the full modulus. -/
namespace PrimeFactors.TiltedBSGS

variable {G : Type*} [Group G] {v : G} {s t H j k : ℕ}

/-- Store the largest baby index for each power. The giant lookup also
checks the bound, since the last block may be only partly in range. -/
def Hit (v : G) (s t H j k : ℕ) : Prop :=
  1 ≤ j ∧ j ≤ t ∧ k < s ∧ v^(s*j) = v^k ∧
  0 < s*j-k ∧ s*j-k ≤ 2*H ∧ ∀ l < s, v^k = v^l → l ≤ k

private theorem cancel {m n : ℕ} (le : n ≤ m) (eq : v^m = v^n) : v^(m-n) = 1 := by
  have mul : v^(m-n)*v^n = 1*v^n := by rw [← pow_add, Nat.sub_add_cancel le, eq, one_mul]
  exact mul_right_cancel mul

/-- A returned difference is an actual positive exponent in budget. -/
theorem Hit.returns (hit : Hit v s t H j k) :
    0 < s*j-k ∧ s*j-k ≤ 2*H ∧ v^(s*j-k) = 1 := by
  obtain ⟨_,_,_,eq,pos,le,_⟩ := hit
  exact ⟨pos,le,cancel (by omega) eq⟩

private theorem block {h : ℕ} (sp : 0 < s) (hp : 0 < h) (le : h ≤ s*t) :
    ∃ j k, 1 ≤ j ∧ j ≤ t ∧ k < s ∧ s*j = h+k := by
  let a := (h-1)/s
  have at' : a < t := (Nat.div_lt_iff_lt_mul sp).mpr (by rw [Nat.mul_comm t s]; omega)
  have rem := Nat.mod_lt (h-1) sp
  have id : (h-1)%s + s*a = h-1 := Nat.mod_add_div _ _
  refine ⟨a+1,s*(a+1)-h,Nat.succ_pos a,at',?_,?_⟩ <;> rw [Nat.mul_add, Nat.mul_one] <;> omega

/-- The least positive return in the covered interval survives duplicate
removal. A larger baby index for its key would give a still smaller return
in the same block. No assumption on the order of v is needed. -/
theorem earliest (sp : 0 < s) (width : 2*H ≤ s*t)
    (someReturn : ∃ h : ℕ, 0 < h ∧ h ≤ 2*H ∧ v^h = 1) :
    ∃ j k, Hit v s t H j k ∧ ∀ h : ℕ, 0 < h → v^h = 1 → s*j-k ≤ h := by
  classical
  obtain ⟨h,hp,le,eq⟩ := someReturn
  have ex : ∃ n : ℕ, 0 < n ∧ v^n = 1 := ⟨h,hp,eq⟩
  let n := Nat.find ex
  have spec : 0 < n ∧ v^n = 1 := Nat.find_spec ex
  have least (m : ℕ) (pos : 0 < m) (kill : v^m = 1) : n ≤ m := Nat.find_min' ex ⟨pos,kill⟩
  have bound := (least h hp eq).trans le
  obtain ⟨j,k,jp,jt,ks,id⟩ := block sp spec.1 (bound.trans width)
  have gap : s*j-k = n := by omega
  have matchEq : v^(s*j) = v^k := by rw [id, pow_add, spec.2, one_mul]
  refine ⟨j,k,⟨jp,jt,ks,matchEq,gap.symm ▸ spec.1,gap.symm ▸ bound,?_⟩,by rw [gap]; exact least⟩
  intro l ls same
  have sj : s ≤ s*j := by simpa only [mul_one] using Nat.mul_le_mul_left s jp
  have lt := lt_of_lt_of_le ls sj
  have min := least (s*j-l) (by omega) (cancel lt.le (matchEq.trans same))
  omega

/-- Rectangular search. A hit exists exactly when some exponent in the
specified interval kills v. -/
theorem hit_iff (sp : 0 < s) (width : 2*H ≤ s*t) :
    (∃ j k, Hit v s t H j k) ↔ ∃ h : ℕ, 0 < h ∧ h ≤ 2*H ∧ v^h = 1 := by
  constructor
  · rintro ⟨j,k,hit⟩
    exact ⟨_,hit.returns⟩
  · intro ex
    obtain ⟨j,k,hit,_⟩ := earliest sp width ex
    exact ⟨j,k,hit⟩

/-- A square table needs only a public upper bound on twice the height. -/
theorem dichotomy (v : G) (sp : 0 < s) (width : 2*H ≤ s*s) :
    (∃ j k, Hit v s s H j k) ∨ ∀ h : ℕ, 0 < h → h ≤ 2*H → v^h ≠ 1 := by
  by_cases hit : ∃ j k, Hit v s s H j k
  · exact Or.inl hit
  exact Or.inr fun h hp le kill => hit ((hit_iff sp width).mpr ⟨h,hp,le,kill⟩)

open TiltedStripping TiltedTraceBand

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

/-- After a whole-product miss, every nonunit difference in the remaining
scan yields a proper gcd. Otherwise the exact premise of TiltedBatch.lookup
holds. The local scan still has 2H tests in the worst case. -/
theorem miss_preflight (u : (ZMod (p*q))ˣ) (L : ℕ) (sp : 0 < s) (width : 2*H ≤ s*t)
    (miss : ¬∃ j k, Hit (u^L) s t H j k) :
    (∀ h : ℕ, 0 < h → h ≤ 2*H → IsUnit ((((u^L)^h : (ZMod (p*q))ˣ):ZMod (p*q))-1)) ∨
    ∃ h : ℕ, 0 < h ∧ h ≤ 2*H ∧
      1 < probe (u^L) h ∧ probe (u^L) h < p*q ∧ probe (u^L) h ∣ p*q := by
  rcases TiltedTrial.preflight u L H with clear | ⟨h,hp,le,kill | split⟩
  · exact Or.inl clear
  · rw [pow_mul] at kill
    exact (miss ((hit_iff sp width).mpr ⟨h,hp,le,kill⟩)).elim
  · exact Or.inr ⟨h,hp,le,split⟩

/-- At the public height, the exact rectangle uses fewer total positions than
the square. These counts are table positions, excluding dictionary costs and
the subsequent local scan. -/
theorem positions :
    2*height = (2^203)*(11*2^200) ∧ 11*2^200 ≤ (2:ℕ)^204 ∧
    2*height ≤ (2^204)*(2^204) ∧ (2:ℕ)^203+11*2^200 = 38*2^199 := by
  decide +kernel

open Polynomial

variable {N : ℕ}

/-- The whole baby list defines a single monic product. Evaluation can
share work across the giants. No representation of a hidden prime enters. -/
noncomputable def babyProduct (v : (ZMod N)ˣ) (s : ℕ) : (ZMod N)[X] :=
  ∏ k ∈ Finset.range s, (X - C ((v^k : (ZMod N)ˣ) : ZMod N))

private theorem product_unit (v : (ZMod N)ˣ) (s j : ℕ) :
    IsUnit ((babyProduct v s).eval ((v^(s*j) : (ZMod N)ˣ) : ZMod N)) ↔
      ∀ k < s, IsUnit (((v^(s*j) : (ZMod N)ˣ) : ZMod N) - ((v^k : (ZMod N)ˣ) : ZMod N)) := by
  rw [babyProduct, eval_prod]
  simp only [eval_sub, eval_X, eval_C, IsUnit.prod_iff, Finset.mem_range]

/-- If every evaluation is a unit, the complete local preflight holds.
This direction allows the final block to extend beyond the interval. -/
theorem product_clear {v : (ZMod N)ˣ} (sp : 0 < s) (width : 2*H ≤ s*t)
    (clean : ∀ j, 1 ≤ j → j ≤ t →
      IsUnit ((babyProduct v s).eval ((v^(s*j) : (ZMod N)ˣ) : ZMod N))) :
    ∀ h : ℕ, 0 < h → h ≤ 2*H → IsUnit (((v^h : (ZMod N)ˣ) : ZMod N)-1) := by
  intro h hp le
  obtain ⟨j,k,jp,jt,ks,id⟩ := block sp hp (le.trans width)
  have diff := (product_unit v s j).mp (clean j jp jt) k ks
  rw [id, pow_add, Units.val_mul, ← sub_one_mul] at diff
  exact isUnit_of_mul_isUnit_left diff

/-- After a global miss, any flagged evaluation gives a proper divisor
by scanning only its s baby differences. The full rectangle must be in
budget here, so no spurious common return can hide in a padded tail. -/
theorem refine_product [NeZero N] {v : (ZMod N)ˣ} (sp : 0 < s) (width : 2*H = s*t)
    (miss : ¬∃ j k, Hit v s t H j k) (jp : 1 ≤ j) (jt : j ≤ t)
    (bad : ¬IsUnit ((babyProduct v s).eval ((v^(s*j) : (ZMod N)ˣ) : ZMod N))) :
    ∃ k < s, let g := (((v^(s*j) : (ZMod N)ˣ) : ZMod N) - ((v^k : (ZMod N)ˣ) : ZMod N)).val.gcd N
             1 < g ∧ g < N ∧ g ∣ N := by
  rw [product_unit] at bad
  push_neg at bad
  obtain ⟨k,ks,nu⟩ := bad
  refine ⟨k,ks,TiltedExceptions.nonunit_split _ ?_ nu⟩
  intro zero
  have eq : v^(s*j) = v^k := Units.ext (sub_eq_zero.mp zero)
  have sj : s ≤ s*j := by simpa only [mul_one] using Nat.mul_le_mul_left s jp
  have kj := lt_of_lt_of_le ks sj
  have upper := Nat.mul_le_mul_left s jt
  exact miss ((hit_iff sp width.le).mpr ⟨s*j-k,by omega,by omega,cancel kj.le eq⟩)

end PrimeFactors.TiltedBSGS
