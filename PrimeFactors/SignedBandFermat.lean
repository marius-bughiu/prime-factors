import PrimeFactors.SignedBandSquareCertificate
import PrimeFactors.SignedBandFermatPopulation
import PrimeFactors.ThetaResidues

/-! Using every occupied digit in two groups leaves a unique possible square
on a product of two distinct primes above three. The two group magnitudes
are then Fermat's midpoint square and half-gap square. -/
namespace PrimeFactors.SignedBandFermat
open SignedMaskEncoding SignedBinaryWeight SignedBandQuadratic
open scoped Classical
set_option exponentiation.threshold 2048
set_option maxRecDepth 4096
open private PrimeFactors.mem_semiprime_divisors from PrimeFactors.ThetaResidues

private theorem near_divisor {p q z : ℕ} (hp : p.Prime) (hq : q.Prime)
    (large : 4<p) (ordered : p<q) (div : z∣(p*q)^2)
    (lo : p*q<4*z) (hi : z<4*(p*q)) : z=p^2 ∨ z=p*q ∨ z=q^2 := by
  have mem := Nat.mem_divisors.mpr ⟨div,pow_ne_zero 2 (mul_ne_zero hp.ne_zero hq.ne_zero)⟩
  rw [sq,Nat.divisors_mul,Finset.mem_mul] at mem
  obtain ⟨u,hu,v,hv,rfl⟩ := mem
  have lq : 4<q := large.trans ordered
  have lp : 4*p<p*q := by simpa [mul_comm] using Nat.mul_lt_mul_of_pos_right lq hp.pos
  have lq' : 4*q<p*q := Nat.mul_lt_mul_of_pos_right large hq.pos
  have npos := Nat.mul_pos hp.pos hq.pos
  have tooP := Nat.mul_lt_mul_of_pos_right large npos
  have tooQ := Nat.mul_lt_mul_of_pos_right lq npos
  have tooN := Nat.mul_lt_mul_of_pos_right (show 4<p*q by nlinarith) npos
  rcases (PrimeFactors.mem_semiprime_divisors hp hq).mp hu with rfl|rfl|rfl|rfl <;>
    rcases (PrimeFactors.mem_semiprime_divisors hp hq).mp hv with rfl|rfl|rfl|rfl <;>
    first | (left; ring1) | (right; left; ring1) | (right; right; ring1) | (exfalso; nlinarith)

/-- Two distinct close complementary divisors of (pq)^2 must be p^2,q^2.
The closeness is measured against the public product, without a prime-gap assumption. -/
private theorem bracket {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (large : 4<p) (ordered : p<q) {u v : ℤ} (pos : 0<u) (ord : u<v)
    (prod : u*v=((p:ℤ)*q)^2) (small : u+v<4*((p:ℤ)*q)) :
    u=(p:ℤ)^2 ∧ v=(q:ℤ)^2 := by
  lift u to ℕ using pos.le
  lift v to ℕ using (pos.trans ord).le
  have h : u*v=(p*q)^2 := by exact_mod_cast prod
  have i : u<v := by exact_mod_cast ord
  have j : u+v<4*(p*q) := by exact_mod_cast small
  have hpq := Nat.mul_pos hp.pos hq.pos
  have low {a b : ℕ} (ab : a*b=(p*q)^2) (lim : b<4*(p*q)) (apos : 0<a) : p*q<4*a := by
    have line := Nat.mul_lt_mul_of_pos_left lim apos
    rw [ab,sq,show a*(4*(p*q))=(4*a)*(p*q) by ring] at line
    exact (Nat.mul_lt_mul_right hpq).mp line
  have up : 0<u := by exact_mod_cast pos
  have vp := up.trans i
  have du : u∣(p*q)^2 := ⟨v,h.symm⟩
  have dv : v∣(p*q)^2 := ⟨u,h.symm.trans (Nat.mul_comm u v)⟩
  have ulo : u<p*q := by
    apply lt_of_not_ge
    intro ge
    have bad := Nat.mul_lt_mul_of_le_of_lt ge (ge.trans_lt i) up
    nlinarith only [bad,h]
  have vlo : p*q<v := by
    apply lt_of_not_ge
    intro le
    have bad := Nat.mul_lt_mul_of_lt_of_le (i.trans_le le) le hpq
    nlinarith only [bad,h]
  have left := near_divisor hp hq large ordered du (low h (by omega) up) (by omega)
  have right := near_divisor hp hq large ordered dv (low ((Nat.mul_comm v u).trans h) (by omega) vp) (by omega)
  have between₁ : p^2<p*q := by simpa [sq] using Nat.mul_lt_mul_of_pos_left ordered hp.pos
  have between₂ : p*q<q^2 := by simpa [sq] using Nat.mul_lt_mul_of_pos_right ordered hq.pos
  have pair : u=p^2 ∧ v=q^2 := by omega
  exact_mod_cast pair

private theorem oriented {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (large : 4<p)
    (ordered : p<q) {S T w : ℤ} (pos : 0<S) (neg : T<0)
    (total : S+T=(p:ℤ)*q) (budget : S-T<2*((p:ℤ)*q))
    (sq : w^2= -4*S*T) :
    4*S=((p:ℤ)+q)^2 ∧ 4*T= -((q:ℤ)-p)^2 := by
  let root := |w|
  have rootSq : root^2= -4*S*T := (sq_abs w).trans sq
  have rootPos : 0<root := by
    have : 0< -4*S*T := by nlinarith [mul_neg_of_pos_of_neg pos neg]
    exact lt_of_le_of_ne (abs_nonneg _) (fun zero => by rw [←zero] at rootSq; nlinarith)
  have prod : (S-T-root)*(S-T+root)=((p:ℤ)*q)^2 := by rw [←total]; nlinarith
  have pp : 0<(p:ℤ)*q := by exact_mod_cast Nat.mul_pos hp.pos hq.pos
  have left : 0<S-T-root := (mul_pos_iff_of_pos_right (by linarith : 0<S-T+root)).mp
    (prod.symm ▸ sq_pos_of_pos pp)
  obtain ⟨a,b⟩ := bracket hp hq large ordered left (by linarith) prod (by linarith)
  constructor <;> nlinarith

/-- Exact characterization for complementary disjoint canonical digit groups.
The positive group is the square of the true midpoint of the two primes,
and the negative group is minus their squared half-gap. -/
theorem complementary_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (large : 4<p)
    (ordered : p<q) (f g : ℕ→Bool) (apart : ∀ a∈target (p*q), f a.1=true → g a.1=false)
    {S T : ℤ} (sEq : S=selected f (p*q)) (tEq : T=selected g (p*q))
    (sn : S≠0) (tn : T≠0) (total : S+T=(p:ℤ)*q) :
    (∃ w : ℤ, discriminant ((p:ℤ)*q) S T=w^2) ↔
      (4*S=((p:ℤ)+q)^2 ∧ 4*T= -((q:ℤ)-p)^2) ∨
      (4*T=((p:ℤ)+q)^2 ∧ 4*S= -((q:ℤ)-p)^2) := by
  have res : (p:ℤ)*q-S-T=0 := by linarith
  have disc : discriminant ((p:ℤ)*q) S T= -4*S*T := by simp [discriminant,res]
  constructor
  · rintro ⟨w,hw⟩
    have ht := SignedBandSquareSaturation.mask_budget (Nat.mul_pos hp.pos hq.pos) f g apart
    change |selected f (p*q)|+|selected g (p*q)|+|((p*q:ℕ):ℤ)-selected f (p*q)-selected g (p*q)|<2*((p*q:ℕ):ℤ) at ht
    rw [Nat.cast_mul,←sEq,←tEq,res,abs_zero,add_zero] at ht
    rw [disc] at hw
    have pp : 0<(p:ℤ)*q := by exact_mod_cast Nat.mul_pos hp.pos hq.pos
    rcases lt_or_gt_of_ne sn with s|s
    · have t : 0<T := by linarith
      rw [abs_of_neg s,abs_of_pos t] at ht
      exact Or.inr (oriented hp hq large ordered (w:=w) t s (by linarith) (by linarith) (by nlinarith))
    · have t : T<0 := by
        by_contra contra
        have := mul_pos s (lt_of_le_of_ne (le_of_not_gt contra) tn.symm)
        nlinarith [sq_nonneg w]
      rw [abs_of_pos s,abs_of_neg t] at ht
      exact Or.inl (oriented hp hq large ordered s t total (by linarith) hw.symm)
  · intro h
    obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b,hb⟩ := hq.odd_of_ne_two (by omega)
    refine ⟨((a:ℤ)+(b:ℤ)+1)*((b:ℤ)-a)*2,?_⟩
    rw [disc]
    have pa : (p:ℤ)=2*(a:ℤ)+1 := by exact_mod_cast ha
    have qb : (q:ℤ)=2*(b:ℤ)+1 := by exact_mod_cast hb
    rcases h with ⟨h₁,h₂⟩|⟨h₂,h₁⟩ <;> rw [pa,qb] at h₁ h₂ <;>
      nlinarith only [congrArg₂ (·*·) h₁ h₂]

/-- The remainder is zero. Both nonempty masks may be freely chosen after
the product is known, without a prior bound on digit count or position. -/
def ZeroResidual (n : ℕ) : Prop := ∃ f g : ℕ→Bool,
  (∀ a∈target n, f a.1=true → g a.1=false) ∧
  selected f n≠0 ∧ selected g n≠0 ∧ selected f n+selected g n=(n:ℤ) ∧
  ∃ w : ℤ, discriminant n (selected f n) (selected g n)=w^2

theorem zero_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (large : 4<p)
    (lt : p<q) : ZeroResidual (p*q) ↔ SignedBandFermatPopulation.Partition p q := by
  obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨b,hb⟩ := hq.odd_of_ne_two (by omega)
  let m := (p+q)/2
  let d := (q-p)/2
  have mn : 2*m=p+q := by dsimp [m]; omega
  have dn : 2*d+p=q := by dsimp [d]; omega
  have M : 2*(m:ℤ)=(p:ℤ)+q := by exact_mod_cast mn
  have D : 2*(d:ℤ)=(q:ℤ)-p := by
    have eq : 2*(d:ℤ)+p=(q:ℤ) := by exact_mod_cast dn
    omega
  have mid : ((p:ℤ)+q)^2=4*(m:ℤ)^2 := by rw [←M]; ring
  have gap : ((q:ℤ)-p)^2=4*(d:ℤ)^2 := by rw [←D]; ring
  have choose {f : ℕ→Bool} {T : ℤ} (sum : selected f (p*q)+T=(p:ℤ)*q)
      (pos : 4*selected f (p*q)=((p:ℤ)+q)^2) (neg : 4*T= -((q:ℤ)-p)^2) :
      SignedBandFermatPopulation.Partition p q := by
    refine ⟨f,?_,?_⟩
    · change selected f (p*q)=(m:ℤ)^2
      linarith only [pos,mid]
    · change selected (fun i=> !f i) (p*q)= -(d:ℤ)^2
      rw [selected_complement,Nat.cast_mul]
      linarith only [sum,neg,gap]
  constructor
  · rintro ⟨f,g,apart,sn,tn,sum,square⟩
    push_cast at sum square
    rcases (complementary_iff hp hq large lt f g apart rfl rfl sn tn sum).mp square with ⟨x,y⟩|⟨x,y⟩
    · exact choose sum x y
    · exact choose ((add_comm ..).trans sum) x y
  · rintro ⟨f,hs,ht⟩
    let g (i : ℕ) := !f i
    change selected f (p*q)=(m:ℤ)^2 at hs
    change selected g (p*q)= -(d:ℤ)^2 at ht
    have apart : ∀ a∈target (p*q), f a.1=true → g a.1=false := fun a _ h=>by simp [g,h]
    have sm : 0<(m:ℤ) := by exact_mod_cast (show 0<m by omega)
    have sd : 0<(d:ℤ) := by exact_mod_cast (show 0<d by omega)
    have sn : selected f (p*q)≠0 := by rw [hs]; positivity
    have tn : selected g (p*q)≠0 := by rw [ht]; exact neg_ne_zero.mpr (pow_ne_zero _ sd.ne')
    have sum : selected f (p*q)+selected g (p*q)=((p*q:ℕ):ℤ) := by
      dsimp only [g]; rw [selected_complement]; abel
    refine ⟨f,g,apart,sn,tn,sum,?_⟩
    rw [Nat.cast_mul] at sum ⊢
    exact (complementary_iff hp hq large lt f g apart rfl rfl sn tn sum).mpr
      (Or.inl ⟨by rw [hs,mid], by rw [ht,gap]; ring⟩)

noncomputable def hits := MixedPrefixSample.eligible.filter (fun z=>ZeroResidual (z.1*z.2))

attribute [local irreducible] MixedPrefixSample.eligible MixedPrefixSample.ordered MixedPrefixSample.primes

/-- Population of actual square hits, including masks with arbitrary support. -/
theorem fraction : 2^299*hits.card<MixedPrefixSample.eligible.card := by
  have same : hits=SignedBandFermatPopulation.hits := by
    ext z
    rw [hits,SignedBandFermatPopulation.hits,Finset.mem_filter,Finset.mem_filter]
    apply and_congr_right
    intro mem
    obtain ⟨pp,pq,lt,lo,_,_⟩ := PrimeGridWindowPopulation.pair_spec (p:=z.1) (q:=z.2) mem
    exact zero_iff pp pq ((by decide +kernel : 4<MixedPrefixSample.X).trans_le lo) lt
  rw [same]
  exact SignedBandFermatPopulation.fraction

end PrimeFactors.SignedBandFermat
