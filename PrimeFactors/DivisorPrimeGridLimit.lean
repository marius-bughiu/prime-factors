import PrimeFactors.Primorial1481
import Mathlib.Tactic
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.ModEq

/-!
# Periods that isolate the factor sum using only prime off-target indices

An integer in the target residue class with a nontrivial divisor contributes
a positive term. CRT locates such integers and counts disjoint periods.
The result applies to each period, including one chosen after seeing N.
-/

namespace PrimeFactors.DivisorPrimeGridLimit
open Finset
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

/-- In the residue of N, every other exponent of interest is known to be prime. -/
def PrimeBin (N D M : ℕ) : Prop :=
  ∀ x, 2≤x → x≤D → x≠N → Nat.ModEq M x N → x.Prime

/-- A public residue N mod M contains a multiple of l in a block of lM
positions immediately above B if l and M are coprime. -/
theorem in_block {N M B l : ℕ} (mp : 0<M) (bn : B<N) (lp : l.Prime)
    (co : M.Coprime l) : ∃ x, B<x ∧ x≤B+l*M ∧ Nat.ModEq M x N ∧ l∣x := by
  let base := B+1
  obtain ⟨y,ym,yl,top⟩ : ∃ y : ℕ, Nat.ModEq M y (N-base) ∧ Nat.ModEq l y (base*(l-1)) ∧ y<M*l :=
    ⟨_,(Nat.chineseRemainder co _ _).prop.1,(Nat.chineseRemainder co _ _).prop.2,
      Nat.chineseRemainder_lt_mul co _ _ mp.ne' lp.ne_zero⟩
  let x := base+y
  have xm : Nat.ModEq M x N := by
    have h := ym.add_left base
    simpa only [x,Nat.add_sub_of_le (show base≤N by dsimp [base]; omega)] using h
  have val : base+base*(l-1)=base*l := by
    have eq : (l-1)+1=l := by have := lp.two_le; omega
    calc
      _ = base*((l-1)+1) := by ring
      _ = _ := by rw [eq]
  have xl : l∣x := by
    have h := yl.add_left base
    rw [val] at h
    exact (h.dvd_iff dvd_rfl).mpr (dvd_mul_left ..)
  refine ⟨x,?_,?_,xm,xl⟩
  · dsimp only [x,base]; omega
  · rw [Nat.mul_comm l M]
    dsimp only [x,base]
    omega

/-- The progression contains a proper multiple of every prime up to B that does
not divide the period, once it has room for a period of the CRT above B. -/
theorem primorial_dvd {N D M B : ℕ} (mp : 0<M) (bn : B<N)
    (room : B+B*M≤D) (clean : PrimeBin N D M)
    (free : ∀ l, l.Prime → l≤B → ¬l∣N) : primorial B∣M := by
  classical
  unfold primorial
  apply Finset.prod_primes_dvd
  · intro l h
    exact (mem_filter.mp h).2.prime
  intro l hm
  obtain ⟨hl,lp⟩ := mem_filter.mp hm
  have lb : l≤B := Nat.le_of_lt_succ (mem_range.mp hl)
  apply Classical.byContradiction
  intro nd
  have co := (lp.coprime_iff_not_dvd.mpr nd).symm
  obtain ⟨x,bx,xd,xm,xl⟩ := in_block mp bn lp co
  have lx : l<x := lt_of_le_of_lt lb bx
  have xd := xd.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right M lb) B).trans room)
  have diff : x≠N := fun e => free l lp lb (e ▸ xl)
  have prime := clean x (lp.two_le.trans lx.le) xd diff xm
  exact (ne_of_gt lx) ((prime.dvd_iff_eq lp.ne_one).mp xl)

/-- If the only known zero coefficients are the prime ones, every such isolated
bin needs a period greater than roughly 4N/1481 through degree 4N. -/
theorem full_width {p q M : ℕ} (hp : p.Prime) (hq : q.Prime) (small : 1481<p)
    (ord : p≤q) (cap : p*q<2^2048) (mp : 0<M) (clean : PrimeBin (p*q) (4*(p*q)) M) :
    4*(p*q)<1481+1481*M := by
  by_contra! bad
  have bn : 1481<p*q := small.trans_le (Nat.le_mul_of_pos_right _ hq.pos)
  have all := primorial_dvd mp bn bad clean (fun l lp lb dv => by
    rcases lp.dvd_mul.mp dv with h|h
    · have eq := (hp.dvd_iff_eq lp.ne_one).mp h
      omega
    · have eq := (hq.dvd_iff_eq lp.ne_one).mp h
      omega)
  have bound := (Nat.le_of_dvd mp all)
  have low := Primorial1481.bound.trans_le bound
  omega

/-- Number of distinct real readings in the usual conjugate half-grid. -/
theorem reading_floor {p q M : ℕ}
    (hp : p.Prime) (hq : q.Prime) (large : 1481<p) (ord : p≤q)
    (low : 2^2047≤p*q) (cap : p*q<2^2048) (mp : 0<M)
    (clean : PrimeBin (p*q) (4*(p*q)) M) : 2^2038<M ∧ 2^2037<M/2+1 := by
  have h := full_width hp hq large ord cap mp clean
  have key : 1481+1481*2^2038≤4*2^2047 := by decide +kernel
  have half : 2*2^2037=2^2038 := by decide +kernel
  omega

/-- Distinct non-target composite exponents in the same bin. This bound
counts individual nuisance terms and permits cancellations or bulk corrections
if a separate identity supplies them. -/
theorem contaminants {N D M B K l : ℕ} (mp : 0<M) (bn : B<N)
    (lp : l.Prime) (lb : l≤B) (nd : ¬ l∣N) (co : M.Coprime l)
    (room : B+K*(l*M)≤D) :
    K≤((range (D+1)).filter (fun x => B<x ∧ x≠N ∧ Nat.ModEq M x N ∧ ¬x.Prime)).card := by
  classical
  obtain ⟨x,bx,top,xm,xl⟩ := in_block mp bn lp co
  let step := l*M
  have pos : 0<step := Nat.mul_pos lp.pos mp
  let f (j : ℕ) := x+j*step
  have liftd (j : ℕ) : l∣f j := dvd_add xl (by dsimp only [step]; exact dvd_mul_of_dvd_right (dvd_mul_right l M) j)
  have res (j : ℕ) : Nat.ModEq M (f j) N := by
    have d : M∣j*step := dvd_mul_of_dvd_right (dvd_mul_left M l) j
    exact ((Nat.modEq_zero_iff_dvd.mpr d).add_left x).trans (by simpa using xm)
  have inj : Set.InjOn f ↑(range K) := by
    intro a _ b _ e
    have mul : a*step=b*step := Nat.add_left_cancel e
    exact Nat.eq_of_mul_eq_mul_right pos mul
  calc
    K = (range K).card := (card_range K).symm
    _ ≤ _ := card_le_card_of_injOn f (by
      intro i hi
      have im : i+1≤K := mem_range.mp hi
      have up := Nat.mul_le_mul_right step im
      rw [Nat.add_mul,one_mul] at up
      change B+K*step≤D at room
      change x≤B+step at top
      have xd : f i≤D := by dsimp only [f]; omega
      have xb : B<f i := bx.trans_le (Nat.le_add_right x _)
      have div := liftd i
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), xb, fun e => nd (e ▸ div),res i,
        fun prime => (ne_of_gt (lb.trans_lt xb)) ((prime.dvd_iff_eq lp.ne_one).mp div)⟩) inj

theorem short_contamination {p q M : ℕ}
    (hp : p.Prime) (hq : q.Prime) (large : 1481<p) (ord : p≤q)
    (low : 2^2047≤p*q) (mp : 0<M) (short : M≤2^1024) :
    2^1014≤((range (4*(p*q)+1)).filter (fun x => 1481<x ∧ x≠p*q ∧
      Nat.ModEq M x (p*q) ∧ ¬x.Prime)).card := by
  classical
  have witness : ∃ l, l.Prime ∧ l≤1481 ∧ ¬l∣M := by
    by_contra! all
    have dv : primorial 1481∣M := Finset.prod_primes_dvd M
      (fun _ h => (mem_filter.mp h).2.prime)
      (fun l h => all l (mem_filter.mp h).2 (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1)))
    have := Nat.le_of_dvd mp dv
    have primorial_size := Primorial1481.bound
    have bd : 2^1024≤(2:ℕ)^2048 := by decide +kernel
    omega
  obtain ⟨l,lp,lb,nd⟩ := witness
  have bn : 1481<p*q := large.trans_le (Nat.le_mul_of_pos_right _ hq.pos)
  apply contaminants mp bn lp lb _ (lp.coprime_iff_not_dvd.mpr nd).symm
  · have bound := Nat.mul_le_mul_left (2^1014) (Nat.mul_le_mul lb short)
    have num : 1481+2^1014*(1481*2^1024)≤4*2^2047 := by decide +kernel
    omega
  · intro div
    rcases lp.dvd_mul.mp div with d|d
    · have := (hp.dvd_iff_eq lp.ne_one).mp d; omega
    · have := (hq.dvd_iff_eq lp.ne_one).mp d; omega

end PrimeFactors.DivisorPrimeGridLimit
