import PrimeFactors.QuotientStripBestApproximation
import PrimeFactors.FareyParentSufficient

/-!
# A public gap bound from the two Farey parents of a record

Given one candidate allocation (a,b), both neighboring parents can be computed
from the modular inverse of a modulo b. The hidden sign of ap-bq selects one
parent. Taking the weaker bound gives a test that uses only the allocation,
the product, and the trace. A multiplier can have several candidate allocations.
-/

namespace PrimeFactors.QuotientStripParentGap

open QuotientStripMultiplierSupport

/-- Coefficient for a supplied lower parent denominator v and multiplier k. -/
def coefficient (k a v : ℕ) : ℕ :=
  let T := 2*a*v-1
  2*k + min T (2*k-T)

/-- Public coefficient for the reduced fraction a/b, used when b>1. -/
noncomputable def H (a b : ℕ) : ℕ :=
  coefficient (a*b) a (FareyParentSufficient.parentDen a b)

theorem coefficient_le (k a v : ℕ) : coefficient k a v ≤ 3*k := by
  unfold coefficient
  let T := 2*a*v-1
  change 2*k + min T (2*k-T) ≤ 3*k
  by_cases h : T≤k
  · have := min_le_left T (2*k-T)
    omega
  · have := min_le_right T (2*k-T)
    omega

/-- If the error e beats a neighboring error m, the signed basis identity
forces that neighbor's coefficient to be positive and greater than e. -/
private theorem margin {p b v e m : ℤ} (pp : 0<p) (bp : 0<b) (vb : v≤b) (ep : 0≤e)
    (strict : e < |m|) (basis : b*m+v*e=p) : e*(b+v)<p := by
  have mp : 0<m := by
    apply lt_of_not_ge
    intro neg
    rw [abs_of_nonpos neg] at strict
    have tail := mul_le_mul_of_nonneg_right vb ep
    have head := mul_neg_of_pos_of_neg bp (show m+e<0 by omega)
    nlinarith only [tail,head,basis,pp]
  rw [abs_of_pos mp] at strict
  nlinarith only [mul_lt_mul_of_pos_left strict bp,basis]

/-- The bound depends on which parent faces the unknown ratio. The resulting
minimum is valid for both signs. -/
theorem record_bound {p q a b z d : ℕ} (pp : 0<p) (ap : 0<a) (big : 1<b)
    (cop : a.Coprime b) (tr : z=a*p+b*q) (gap : (d:ℤ)=|(a:ℤ)*p-(b:ℤ)*q|)
    (record : ∀ u : ℤ, ∀ v : ℕ, 0<v → v≤b → (u,v)≠((a:ℤ),b) →
      (d:ℤ) < |u*p-(v:ℤ)*q|) : H a b*d < z := by
  let v := FareyParentSufficient.parentDen a b
  let u := (a*v-1)/b
  obtain ⟨vp,vb,det⟩ := FareyParentSufficient.parent_spec ap (by omega : 0<b) cop
  change 0<v at vp
  change v≤b at vb
  change a*v=b*u+1 at det
  have vs : v<b := lt_of_le_of_ne vb (by
    intro same
    have dvd : b ∣ 1 := (Nat.dvd_add_right (dvd_mul_right b u)).mp
      (det ▸ (same ▸ dvd_mul_left b a))
    have := Nat.dvd_one.mp dvd
    omega)
  let t := b-v
  let w := a-u
  have ua : u≤a := by
    apply Nat.le_of_mul_le_mul_left (c:=b) _ (by omega)
    nlinarith only [det,Nat.mul_le_mul_left a vb]
  have tv : t+v=b := Nat.sub_add_cancel vb
  have wu : w+u=a := Nat.sub_add_cancel ua
  have det' : b*w=a*t+1 := by
    have bwu := congrArg (fun x => b*x) wu
    have atv := congrArg (fun x => a*x) tv
    dsimp at bwu atv
    nlinarith only [bwu,atv,det]
  have tp : 0<t := Nat.sub_pos_of_lt vs
  have ts : t<b := by omega
  let T := 2*a*v-1
  have av : 0<2*a*v := by positivity
  have spec : T+1=2*a*v := Nat.sub_add_cancel av
  have compl : 2*(a*b)-T=2*a*t+1 := by
    have twice := congrArg (fun x => 2*a*x) tv
    dsimp at twice
    have sum : T+(2*a*t+1) = 2*(a*b) := by nlinarith only [twice,spec]
    omega
  have Hdef : H a b=2*(a*b)+min T (2*(a*b)-T) := rfl
  have bp' : 0<(b:ℤ) := by exact_mod_cast (by omega : 0<b)
  have pp' : 0<(p:ℤ) := by exact_mod_cast pp
  have ap' : 0<(a:ℤ) := by exact_mod_cast ap
  have tr' : (z:ℤ)=a*p+b*q := by exact_mod_cast tr
  rcases le_total ((b:ℤ)*q) ((a:ℤ)*p) with pos | neg
  · have bound := record u v vp vb (by intro same; have := congrArg Prod.snd same; exact vs.ne this)
    have detz : (a:ℤ)*v=b*u+1 := by exact_mod_cast det
    rw [abs_of_nonneg (sub_nonneg.mpr pos)] at gap
    have basis : (b:ℤ)*((v:ℤ)*q-u*p)+v*d=p := by
      rw [gap]; linear_combination (p:ℤ)*detz
    rw [abs_sub_comm] at bound
    have short := margin pp' bp' (by exact_mod_cast vb) (by positivity) bound basis
    have spec' : (T:ℤ)+1=2*a*v := by exact_mod_cast spec
    have strong : (2*((a:ℤ)*b)+T)*d < z := by
      nlinarith only [mul_lt_mul_of_pos_left short (show 0<2*(a:ℤ) by positivity),
        congrArg (fun x : ℤ => x*d) spec',gap,tr']
    have less := Nat.mul_le_mul_right d (Nat.add_le_add_left (min_le_left T (2*(a*b)-T)) (2*(a*b)))
    rw [Hdef]
    exact less.trans_lt (by exact_mod_cast strong)
  · have bound := record w t tp ts.le (by intro same; have := congrArg Prod.snd same; exact ts.ne this)
    have detz : (b:ℤ)*w=a*t+1 := by exact_mod_cast det'
    rw [abs_of_nonpos (sub_nonpos.mpr neg)] at gap
    have basis : (b:ℤ)*((w:ℤ)*p-t*q)+t*d=p := by
      rw [gap]; linear_combination (p:ℤ)*detz
    have short := margin pp' bp' (by exact_mod_cast ts.le) (by positivity) bound basis
    have strong : (2*((a:ℤ)*b)+(2*a*t+1))*d < z := by
      nlinarith only [mul_lt_mul_of_pos_left short (show 0<2*(a:ℤ) by positivity),gap,tr']
    have less := Nat.mul_le_mul_right d (Nat.add_le_add_left (min_le_right T (2*(a*b)-T)) (2*(a*b)))
    rw [Hdef]
    apply less.trans_lt
    rw [compl]
    exact_mod_cast strong

/-- The left side can be evaluated without knowing the sign or testing a root. -/
theorem discriminant_bound {p q a b k z d : ℕ} (pp : 0<p) (ap : 0<a) (big : 1<b)
    (wt : a*b=k) (cop : a.Coprime b) (tr : z=a*p+b*q)
    (gap : (d:ℤ)=|(a:ℤ)*p-(b:ℤ)*q|)
    (record : ∀ u : ℤ, ∀ v : ℕ, 0<v → v≤b → (u,v)≠((a:ℤ),b) →
      (d:ℤ) < |u*p-(v:ℤ)*q|) (row : QuotientStripGlobalSquare.Row (p*q) k z d) :
    (H a b)^2*(z^2-4*k*(p*q)) < z^2 := by
  subst k
  have bound := record_bound pp ap big cop tr gap record
  change z^2=d^2+4*(a*b)*(p*q) at row
  have disc : z^2-4*(a*b)*(p*q)=d^2 := by omega
  rw [disc,←mul_pow]
  exact Nat.pow_lt_pow_left bound (by decide)

/-- A public coefficient cannot exclude any candidate in this multiplier's
window when its square lies below this bound. This applies to nonsquares as
well, since the discriminant itself satisfies the endpoint inequality. -/
theorem automatic_at_weight {N r k z C : ℕ} (Np : 0<N) (win : Window N r k z)
    (guard : C^2*(16*k*(r+1)+1) < 64*k^2*(r+1)^2) :
    C^2*(z^2-4*k*N) < z^2 := by
  let D := z^2-4*k*N
  have delta : D+4*k*N=z^2 := Nat.sub_add_cancel win.2.2.1
  have kp := win.1
  have upper := win.2.2.2
  rw [mul_pow,←delta] at upper
  unfold denominator at upper
  have gap : 16*k*(r+1)^2*D ≤ N*(16*k*(r+1)+1) := by
    apply Nat.le_of_mul_le_mul_left (c:=4*k) _ (by positivity)
    nlinarith only [upper]
  have weighted := Nat.mul_lt_mul_of_pos_right guard Np
  have dmax := Nat.mul_le_mul_left (C^2) gap
  have bound : C^2*D < 4*k*N := by
    apply Nat.lt_of_mul_lt_mul_left (a := 16*k*(r+1)^2)
    nlinarith only [weighted,dmax]
  exact bound.trans_le win.2.2.1

/-- Every label in the first 4(r+1)/9 multipliers passes the test, for
every allocation of k. The label need not pass the residue filters. -/
theorem early_window {N r k z a b : ℕ} (Np : 0<N) (wt : a*b=k) (early : 9*k<4*(r+1))
    (win : Window N r k z) : (H a b)^2*(z^2-4*k*N)<z^2 := by
  have e := Nat.mul_le_mul_right (16*(r+1)) (show 9*k+1 ≤ 4*(r+1) by omega)
  have coeff : 9*(16*k*(r+1)+1) < 64*(r+1)^2 := by nlinarith only [e]
  have weighted := Nat.mul_lt_mul_of_pos_left coeff (pow_pos win.1 2)
  have h : H a b≤3*k := wt ▸ coefficient_le (a*b) a _
  have lhs := Nat.mul_le_mul_right (16*k*(r+1)+1) (Nat.pow_le_pow_left h 2)
  apply automatic_at_weight Np win
  nlinarith only [weighted,lhs]

/-- A first full-width hit has at least one allocation satisfying the parent
test when its denominator is greater than one. -/
theorem first_hit_full_width {p q r k z d : ℕ} (pp : p.Prime) (qp : q.Prime) (ord : p<q)
    (ratio : q≤2*p) (bits : 2^2047≤p*q) (cube : r^3≤p*q) (top : p*q<(r+1)^3)
    (hit : Hit (p*q) r k z d) (first : QuotientStripBestApproximation.NoEarlier (p*q) r k) :
    ∃ a b : ℕ, 0<b ∧ b≤a ∧ a≤2*b ∧ a*b=k ∧ a.Coprime b ∧ z=a*p+b*q ∧
      (1<b → (H a b)^2*(z^2-4*k*(p*q)) < z^2) := by
  obtain ⟨a,b,bp,ba,ab,wt,tr,co,gap,record⟩ :=
    QuotientStripBestApproximation.first_hit_full_width_record pp qp ord ratio bits cube top hit first
  exact ⟨a,b,bp,ba,ab,wt,co,tr,
    fun big => discriminant_bound pp.pos (bp.trans_le ba) big wt co tr gap record hit.2.2⟩

end PrimeFactors.QuotientStripParentGap
