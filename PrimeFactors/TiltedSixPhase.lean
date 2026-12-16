import PrimeFactors.TiltedSmoothing

/-! Local energy of the nonconstant sixth-root frequencies, in integer coordinates.
A pair (a,b) represents (a + b√(-3))/2. Its mass is four times its squared modulus. -/
namespace PrimeFactors.TiltedSixPhase
open Finset

def phase (j : ℕ) : ℤ × ℤ :=
  match j % 6 with
  | 0 => (2,0)
  | 1 => (1,1)
  | 2 => (-1,1)
  | 3 => (-2,0)
  | 4 => (-1,-1)
  | _ => (1,-1)

def mass (z : ℤ × ℤ) : ℤ := z.1^2 + 3*z.2^2

/-- The extra cost occurs only at the two primitive sixth roots. -/
def rate (t : ℕ) : ℤ := if t%6 = 1 ∨ t%6 = 5 then 6 else 4

private def partialSum (a h : ℕ) : ℕ → ℤ × ℤ
  | 0 => (0,0)
  | n+1 => partialSum a h n + phase (a+h*n)

private theorem eq_sum (a h n : ℕ) :
    partialSum a h n = ∑ i ∈ range n, phase (a+h*i) := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => rw [partialSum,ih,sum_range_succ]

set_option maxHeartbeats 1000000 in
private theorem small :
    ∀ a h : Fin 6, h.val ≠ 0 →
      partialSum a h 6 = 0 ∧
      ∀ n : Fin 6, mass (partialSum a h n) ≤ rate h*n.val ∧ mass (partialSum a h n) ≤ 16 := by
  decide +kernel

private theorem phase_eq {j k : ℕ} (same : j ≡ k [MOD 6]) :
    phase j = phase k := by
  unfold phase
  rw [show j%6 = k%6 from same]

private theorem six (a h n : ℕ) (nz : h%6 ≠ 0) :
    mass (∑ i ∈ range n, phase (a+h*i)) ≤ rate h*n ∧
      mass (∑ i ∈ range n, phase (a+h*i)) ≤ 16 := by
  have facts := small ⟨a%6,by omega⟩ ⟨h%6,by omega⟩ nz
  have reduce (k : ℕ) :
      (∑ i ∈ range k, phase (a+h*i)) = partialSum (a%6) (h%6) k := by
    rw [eq_sum]
    exact sum_congr rfl fun i _ =>
      phase_eq ((Nat.mod_modEq a 6).add ((Nat.mod_modEq h 6).mul_right i)).symm
  have cancel : (∑ i ∈ range 6, phase (a+h*i)) = 0 := (reduce 6).trans facts.1
  have period (k : ℕ) :
      (∑ i ∈ range (6+k), phase (a+h*i)) = ∑ i ∈ range k, phase (a+h*i) := by
    rw [sum_range_add,cancel,zero_add]
    apply sum_congr rfl
    intro i _
    apply phase_eq
    have eq : 6+i ≡ i [MOD 6] := by simp [Nat.ModEq]
    exact (eq.mul_left h).add_left a
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases sm : n < 6
    · rw [reduce]
      simpa only [rate,Nat.mod_mod] using facts.2 ⟨n,sm⟩
    rw [show n = 6+(n-6) by omega,period]
    obtain ⟨step,cap⟩ := ih (n-6) (by omega)
    exact ⟨step.trans (mul_le_mul_of_nonneg_left (by omega)
      (by unfold rate; split <;> decide)),cap⟩

/-- Multiplication by a unit modulo six either preserves or reverses
the direction. The frequency is nonzero and the interval can have any length. -/
private theorem consecutive_bounds (a t d n : ℕ) (nz : t%6 ≠ 0) (unit : d.Coprime 6) :
    mass (∑ i ∈ range n, phase (a+t*d*i)) ≤ rate t*n ∧
      mass (∑ i ∈ range n, phase (a+t*d*i)) ≤ 16 := by
  have dvd := (Nat.mod_modEq d 6).gcd_eq.trans unit.gcd_eq_one
  have dir : d%6=1 ∨ d%6=5 := by
    have h : ∀ i : Fin 6, Nat.gcd i.val 6 = 1 → i.val=1 ∨ i.val=5 := by decide +kernel
    exact h ⟨d%6,by omega⟩ dvd
  have check : ∀ i j : Fin 6, i.val ≠ 0 → (j.val=1 ∨ j.val=5) →
      (i.val*j.val)%6 ≠ 0 ∧ rate (i.val*j.val)=rate i := by decide +kernel
  have e := check ⟨t%6,by omega⟩ ⟨d%6,by omega⟩ nz dir
  have mod : (t%6*(d%6))%6 = (t*d)%6 := (Nat.mod_modEq t 6).mul (Nat.mod_modEq d 6)
  have both : (t*d)%6 ≠ 0 ∧ rate (t*d)=rate t := by
    simpa only [rate,mod,Nat.mod_mod] using e
  rw [← both.2]
  exact six _ _ _ both.1

theorem consecutive (a t d n : ℕ) (nz : t%6 ≠ 0) (unit : d.Coprime 6) :
    mass (∑ i ∈ range n, phase (a+t*d*i)) ≤ rate t*n :=
  (consecutive_bounds a t d n nz unit).1

/-- The selected indices in a residue class are one consecutive run
in the quotient coordinate, including when there are no visits. -/
theorem gather {M : Type*} [AddCommMonoid M] {d j : ℕ} (jd : j < d)
    (n : ℕ) (F : ℕ → M) :
    (∑ i ∈ range n, if i%d=j then F i else 0) =
      ∑ i ∈ range ((n+d-1-j)/d), F (j+d*i) := by
  have dp : 0 < d := by omega
  have index (i : ℕ) : i < (n+d-1-j)/d ↔ j+d*i < n := by
    rw [← Nat.succ_le_iff,Nat.le_div_iff_mul_le dp,Nat.succ_mul,Nat.mul_comm i d]
    omega
  rw [← sum_filter]
  symm
  apply sum_bij (fun i _ => j+d*i)
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr ((index i).mp (mem_range.mp hi)),
      by simp [Nat.mod_eq_of_lt jd]⟩
  · intro i _ k _ eq
    exact Nat.eq_of_mul_eq_mul_left dp (Nat.add_left_cancel eq)
  · intro x hx
    obtain ⟨xn,xj⟩ := mem_filter.mp hx
    have eq : j+d*(x/d) = x := by rw [← xj,Nat.mod_add_div]
    refine ⟨x/d,mem_range.mpr ((index _).mpr ?_),eq⟩
    rwa [eq,← mem_range]
  · intro _ _; rfl

variable {d : ℕ} [NeZero d]

/-- At one residue, the energy is bounded by the number of visits times
the phase rate. The start and unit step of the modular progression are arbitrary. -/
private theorem bucket_bounds (a t n : ℕ) (nz : t%6 ≠ 0) (unit : d.Coprime 6)
    (s h x : ZMod d) (hu : IsUnit h) :
    mass (∑ i ∈ range n, if s+h*i=x then phase (a+t*i) else 0) ≤
      rate t*(∑ i ∈ range n, if s+h*i=x then (1:ℤ) else 0) ∧
    mass (∑ i ∈ range n, if s+h*i=x then phase (a+t*i) else 0) ≤ 16 := by
  by_cases hit : ∃ k : ℕ, s+h*k=x
  · obtain ⟨k,hk⟩ := hit
    have same (i : ℕ) : s+h*i=x ↔ i%d=k%d := by
      rw [← hk,add_right_inj,hu.mul_right_inj,ZMod.natCast_eq_natCast_iff']
    have kd := Nat.mod_lt k (NeZero.pos d)
    simp_rw [same]
    rw [gather kd n (fun i => phase (a+t*i)),gather kd n (fun _ => (1:ℤ))]
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
    simp_rw [show ∀ i, a+t*(k%d+d*i) = (a+t*(k%d))+t*d*i from fun i => by ring]
    exact consecutive_bounds _ _ _ _ nz unit
  · have miss (i : ℕ) : s+h*i ≠ x := fun eq => hit ⟨i,eq⟩
    simp [miss,mass]

theorem bucket (a t n : ℕ) (nz : t%6 ≠ 0) (unit : d.Coprime 6)
    (s h x : ZMod d) (hu : IsUnit h) :
    mass (∑ i ∈ range n, if s+h*i=x then phase (a+t*i) else 0) ≤
      rate t*(∑ i ∈ range n, if s+h*i=x then (1:ℤ) else 0) :=
  (bucket_bounds a t n nz unit s h x hu).1

/-- Summing over residues charges each original index once. -/
theorem total (a t n : ℕ) (nz : t%6 ≠ 0) (unit : d.Coprime 6)
    (s h : ZMod d) (hu : IsUnit h) :
    (∑ x : ZMod d, mass (∑ i ∈ range n, if s+h*i=x then phase (a+t*i) else 0)) ≤
      rate t*n := by
  apply (sum_le_sum (s:=univ) (fun x _ => bucket a t n nz unit s h x hu)).trans
  rw [← mul_sum, sum_comm]
  simp

/-- Complete periods contribute zero. Each residue costs at most 16,
no matter how many visits it receives. -/
theorem total_cap (a t n : ℕ) (nz : t%6 ≠ 0) (unit : d.Coprime 6)
    (s h : ZMod d) (hu : IsUnit h) :
    (∑ x : ZMod d, mass (∑ i ∈ range n, if s+h*i=x then phase (a+t*i) else 0)) ≤
      16*(d:ℤ) := by
  apply (sum_le_sum (s:=univ) (fun x _ => (bucket_bounds a t n nz unit s h x hu).2)).trans
  simp [ZMod.card, mul_comm]

private theorem phase_mass (j : ℕ) : mass (phase j) = 4 := by
  have check : ∀ i : Fin 6, mass (phase i.val) = 4 := by decide +kernel
  rw [← phase_eq (Nat.mod_modEq j 6)]
  exact check ⟨j%6,by omega⟩

/-- In a short interval, every visited residue receives one phase of mass four.
There is no restriction on the frequency in this case. -/
theorem total_short (a t n : ℕ) (short : n ≤ d) (s h : ZMod d) (hu : IsUnit h) :
    (∑ x : ZMod d, mass (∑ i ∈ range n, if s+h*i=x then phase (a+t*i) else 0)) ≤
      4*(n:ℤ) := by
  have single (x : ZMod d) :
      mass (∑ i ∈ range n, if s+h*i=x then phase (a+t*i) else 0) =
        ∑ i ∈ range n, if s+h*i=x then (4:ℤ) else 0 := by
    by_cases hit : ∃ k < n, s+h*k=x
    · obtain ⟨k,kn,hk⟩ := hit
      have off (i : ℕ) (ir : i ∈ range n) (ne : i ≠ k) : s+h*i ≠ x := by
        intro eq
        have same := (ZMod.natCast_eq_natCast_iff' i k d).mp
          (hu.mul_right_inj.mp (add_left_cancel (eq.trans hk.symm)))
        rw [Nat.mod_eq_of_lt ((mem_range.mp ir).trans_le short),
          Nat.mod_eq_of_lt (kn.trans_le short)] at same
        exact ne same
      rw [sum_eq_single_of_mem k (mem_range.mpr kn) (fun i ir ne => if_neg (off i ir ne)),
        sum_eq_single_of_mem k (mem_range.mpr kn) (fun i ir ne => if_neg (off i ir ne)),
        if_pos hk,if_pos hk,phase_mass]
    · have off (i : ℕ) (ir : i ∈ range n) : s+h*i ≠ x :=
        fun eq => hit ⟨i,mem_range.mp ir,eq⟩
      rw [sum_eq_zero (fun i ir => if_neg (off i ir)),sum_eq_zero (fun i ir => if_neg (off i ir))]
      simp [mass]
  simp_rw [single]
  rw [sum_comm]
  simp [mul_comm]

end PrimeFactors.TiltedSixPhase
