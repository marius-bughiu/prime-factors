import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic
import PrimeFactors.PascalTwoSidedThreshold

/-! Dirichlet approximation applied to two-sided Pascal-column thresholds. -/
namespace PrimeFactors.PascalTwoSidedMenu

/-- Distance of x to the nearest multiple of p. -/
def near (p x : ℕ) := min (x%p) (p-x%p)

private theorem nearest {p x : ℕ} (pos : 0<p) (j : ℤ) :
    (near p x : ℤ) ≤ |(x:ℤ)-(p:ℤ)*j| := by
  have rem := Nat.mod_lt x pos
  have eq := congrArg (Nat.cast : ℕ → ℤ) (Nat.mod_add_div x p)
  simp only [Nat.cast_add,Nat.cast_mul] at eq
  have hp : (0:ℤ)<p := by exact_mod_cast pos
  by_cases left : j ≤ (x/p:ℕ)
  · have mono:=mul_le_mul_of_nonneg_left left hp.le
    have low : (near p x:ℤ)≤(x%p:ℕ) := Int.ofNat_le.mpr (min_le_left (x%p) (p-x%p))
    calc
      _ ≤ (x:ℤ)-p*j := by omega
      _ ≤ _ := le_abs_self _
  · have step : ((x/p:ℕ):ℤ)+1≤j := by omega
    have mono:=mul_le_mul_of_nonneg_left step hp.le
    rw [mul_add,mul_one] at mono
    have low : (near p x:ℤ)≤(p:ℤ)-(x%p:ℕ) := by
      exact (Int.ofNat_le.mpr (min_le_right (x%p) (p-x%p))).trans_eq (Int.ofNat_sub rem.le)
    calc
      _ ≤ -((x:ℤ)-p*j) := by omega
      _ ≤ _ := neg_le_abs _

/-- Among B positive scalings, one oriented residue has magnitude at most
floor(p/(B+1)). The winning scale may depend on the unknown prime. -/
theorem menu {B p : ℕ} (budget : 0<B) (pos : 0<p) (q : ℕ) :
    ∃ a : ℕ, 0<a ∧ a≤B ∧ (B+1)*near p (a*q)≤p := by
  obtain ⟨j,k,kp,kb,est⟩:=Real.exists_int_int_abs_mul_sub_le ((q:ℝ)/p) budget
  let a:=k.toNat
  have ka : (a:ℤ)=k := Int.toNat_of_nonneg kp.le
  have ar : (a:ℝ)=(k:ℝ) := by exact_mod_cast ka
  have ap : 0<a := by omega
  have ab : a≤B := by omega
  refine ⟨a,ap,ab,?_⟩
  have pp : (0:ℝ)<p := by exact_mod_cast pos
  have bp : (0:ℝ)<(B:ℝ)+1 := by positivity
  rw [←ar] at est
  have scaled := (le_div_iff₀ bp).mp est
  have both := mul_le_mul_of_nonneg_right scaled pp.le
  have times : ((a:ℝ)*(q/p)-j)*p=a*q-p*j := by field_simp
  have cut : |(a:ℝ)*q-p*j| * ((B:ℝ)+1)≤p := by
    rw [←times,abs_mul,abs_of_pos pp]
    simpa only [one_mul,mul_right_comm] using both
  have exactNear := nearest (x:=a*q) pos j
  have realNear : (near p (a*q) : ℝ) ≤ |(a:ℝ)*q-p*j| := by exact_mod_cast exactNear
  have total := (mul_le_mul_of_nonneg_right realNear bp.le).trans cut
  rw [Nat.mul_comm]
  exact_mod_cast total

/-- A public cap below both squared primes for balanced inputs. -/
def cap (n B : ℕ) := n/(B+1)

theorem index_cap {p q B : ℕ} (pp : 0<p) (lt : p<q) (band : q<2*p) (budget : 0<B) :
    cap (p*q) B < p^2 ∧ ∃ a : ℕ, 0<a ∧ a≤B ∧ p*near p (a*q)≤cap (p*q) B := by
  obtain ⟨a,ap,ab,hit⟩:=menu budget pp q
  constructor
  · apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos B)).mpr
    have hi:=Nat.mul_lt_mul_of_pos_left band pp
    have lo:=Nat.mul_le_mul_left (p^2) (show 2≤B+1 by omega)
    nlinarith only [hi,lo]
  · refine ⟨a,ap,ab,(Nat.le_div_iff_mul_le (Nat.succ_pos B)).mpr ?_⟩
    calc
      _ = p*((B+1)*near p (a*q)) := by change p*near p (a*q)*(B+1)=_; ring
      _ ≤ p*p := Nat.mul_le_mul_left p hit
      _ ≤ _ := Nat.mul_le_mul_left p lt.le

/-- Product-only question at column k, over all positive scales through B. -/
def seen (n B k : ℕ) : Prop :=
  ∃ a : ℕ, 0<a ∧ a≤B ∧
    (1 < ((a*n-1).choose k).gcd n ∨ 1 < ((a*n+k).choose k).gcd n)

private theorem shares {p q v : ℕ} (hp : p.Prime) (hq : q.Prime) :
    1<v.gcd (p*q) ↔ p∣v ∨ q∣v := by
  constructor
  · intro yes
    by_contra! no
    have cp := (hp.coprime_iff_not_dvd.mpr no.1).symm
    have cq := (hq.coprime_iff_not_dvd.mpr no.2).symm
    exact (lt_irrefl 1) ((cp.mul_right cq).gcd_eq_one ▸ yes)
  · have gpos := Nat.gcd_pos_of_pos_right v (Nat.mul_pos hp.pos hq.pos)
    rintro (dv|dv)
    · exact hp.one_lt.trans_le (Nat.le_of_dvd gpos (Nat.dvd_gcd dv (dvd_mul_right p q)))
    · exact hq.one_lt.trans_le (Nat.le_of_dvd gpos (Nat.dvd_gcd dv (dvd_mul_left q p)))

private theorem residue_positive {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (ap : 0<a) (small : a<p) : 0<a*q%p := by
  by_contra! zero
  have div := Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_le_zero zero)
  rcases hp.dvd_mul.mp div with h|h
  · exact Nat.not_dvd_of_pos_of_lt ap small h
  · exact ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

private theorem local_hit {p q a k : ℕ} (hp : p.Prime) (live : 0<a*q%p) (short : k<p^2) :
    (p∣(a*(p*q)-1).choose k ∨ p∣(a*(p*q)+k).choose k) ↔ p*near p (a*q)≤k := by
  rw [show a*(p*q)=p*(a*q) by ring,PascalTwoSidedThreshold.minus hp live short,
    PascalTwoSidedThreshold.plus hp short]
  by_cases le : a*q%p≤p-a*q%p
  · simp only [near,min_eq_left le]
    have := Nat.mul_le_mul_left p le
    omega
  · simp only [near,min_eq_right (by omega : p-a*q%p≤a*q%p)]
    have := Nat.mul_le_mul_left p (show p-a*q%p≤a*q%p by omega)
    omega

/-- Below the smaller prime's square, every larger-prime threshold is
preceded by a smaller-prime threshold at some scale in the same menu. -/
theorem observed_below_square {p q B k : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (small : B<p) (sp : k<p^2) :
    seen (p*q) B k ↔ ∃ a : ℕ, 0<a ∧ a≤B ∧ p*near p (a*q)≤k := by
  have sq := sp.trans (Nat.pow_lt_pow_left lt (by decide : 2≠0))
  have before : k<p*q := sp.trans_le (by simpa only [pow_two] using Nat.mul_le_mul_left p lt.le)
  constructor
  · rintro ⟨a,ap,ab,h⟩
    rw [shares hp hq,shares hp hq] at h
    have live:=residue_positive hp hq lt.ne ap (ab.trans_lt small)
    by_cases localP : p∣(a*(p*q)-1).choose k ∨ p∣(a*(p*q)+k).choose k
    · exact ⟨a,ap,ab,(local_hit hp live sp).mp localP⟩
    have localQ : q∣(a*(p*q)-1).choose k ∨ q∣(a*(p*q)+k).choose k := by tauto
    have liveQ:=residue_positive hq hp lt.ne' ap ((ab.trans_lt small).trans lt)
    rw [show a*(p*q)=q*(a*p) by ring,PascalTwoSidedThreshold.minus hq liveQ sq,
      PascalTwoSidedThreshold.plus hq sq] at localQ
    have go (d : ℕ) (pos : 0<d) (side : d=a*p%q ∨ d=q-a*p%q) (hit : q*d≤k) :
        ∃ b : ℕ, 0<b ∧ b≤B ∧ p*near p (b*q)≤k := by
      obtain ⟨b,bp,ba,earlier⟩:=PascalTwoSidedThreshold.smaller_precedes_larger lt ap pos side (hit.trans_lt before)
      exact ⟨b,bp,ba.trans ab,earlier.le.trans hit⟩
    rcases localQ with minus|plus
    · exact go _ liveQ (Or.inl rfl) minus
    · exact go _ (Nat.sub_pos_of_lt (Nat.mod_lt _ hq.pos)) (Or.inr rfl) plus
  · rintro ⟨a,ap,ab,h⟩
    refine ⟨a,ap,ab,?_⟩
    rw [shares hp hq,shares hp hq]
    have hit := (local_hit hp (residue_positive hp hq lt.ne ap (ab.trans_lt small)) sp).mpr h
    tauto

/-- The public cap lies in this monotone interval for balanced inputs. -/
theorem observed {p q B k : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) (band : q<2*p)
    (budget : 0<B) (small : B<p) (valid : k≤cap (p*q) B) :
    seen (p*q) B k ↔ ∃ a : ℕ, 0<a ∧ a≤B ∧ p*near p (a*q)≤k :=
  observed_below_square hp hq lt small (valid.trans_lt (index_cap hp.pos lt band budget).1)

/-- The first positive answer is a nonzero multiple of p below pq, so its
index alone has gcd p with N, without obtaining the actual Pascal entry. -/
theorem first_index {p q B : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) (band : q<2*p)
    (budget : 0<B) (small : B<p) :
    ∃ k≤cap (p*q) B, seen (p*q) B k ∧ k.gcd (p*q)=p ∧
      (∀ j, j<k → ¬seen (p*q) B j) ∧ (∀ j, k≤j → j≤cap (p*q) B → seen (p*q) B j) := by
  classical
  obtain ⟨short,a,ap,ab,hit⟩:=index_cap hp.pos lt band budget
  have atCap := (observed hp hq lt band budget small le_rfl).mpr ⟨a,ap,ab,hit⟩
  have existsHit : ∃ k, seen (p*q) B k := ⟨_,atCap⟩
  let k := Nat.find existsHit
  have ub : k≤cap (p*q) B := Nat.find_min' existsHit atCap
  have first : seen (p*q) B k := Nat.find_spec existsHit
  obtain ⟨b,bp,bb,earlier⟩ := (observed hp hq lt band budget small ub).mp first
  let d := near p (b*q)
  have visible := (observed hp hq lt band budget small (earlier.trans ub)).mpr ⟨b,bp,bb,le_rfl⟩
  have eq : k=p*d := le_antisymm (Nat.find_min' existsHit visible) earlier
  have live:=residue_positive hp hq lt.ne bp (bb.trans_lt small)
  have positive : 0<d := lt_min live (Nat.sub_pos_of_lt (Nat.mod_lt _ hp.pos))
  have low : d<q := ((min_le_left _ _).trans_lt (Nat.mod_lt _ hp.pos)).trans lt
  have miss := (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt positive low)).symm
  refine ⟨k,ub,first,?_,fun j h=>Nat.find_min existsHit h,?_⟩
  · rw [eq,Nat.gcd_mul_left,miss.gcd_eq_one,mul_one]
  · intro j lo hi
    exact (observed hp hq lt band budget small hi).mpr ⟨b,bp,bb,earlier.trans lo⟩

end PrimeFactors.PascalTwoSidedMenu
