import PrimeFactors.FareyParentSufficient

/-!
# Strict records for the cross-product error are ordinary convergents

If a reduced positive fraction a/b has smaller |pa−qb| than every competing
pair with positive denominator at most b, it is a convergent of q/p. It
suffices to compare with the neighboring Farey parent on the target's side.
The integral coordinates of q/p in that unimodular pair are the two errors.
-/

namespace PrimeFactors.RationalRecordConvergent

private theorem neighbor_record {p q a b c d : ℕ} (pp : 0 < p) (bp : 0 < b) (db : d ≤ b)
    (side : (a*d=b*c+1 ∧ q*b<p*a) ∨ (b*c=a*d+1 ∧ p*a<q*b))
    (better : |(p:ℤ)*a-q*b| < |(p:ℤ)*c-q*d|) :
    ∃ i, (a:ℚ)/b=((q:ℝ)/p).convergent i := by
  have coords : ∃ m n : ℤ, 0<n ∧ n < |m| ∧ m*a+n*c=q ∧ m*b+n*d=p := by
    rcases side with ⟨det,less⟩ | ⟨det,less⟩
    · have e : (a:ℤ)*d = b*c+1 := by exact_mod_cast det
      have h : (q:ℤ)*b < p*a := by exact_mod_cast less
      refine ⟨(q:ℤ)*d-p*c,(p:ℤ)*a-q*b,sub_pos.mpr h,?_,?_,?_⟩
      · rw [abs_sub_comm]; rwa [abs_of_pos (sub_pos.mpr h)] at better
      · linear_combination (q:ℤ)*e
      · linear_combination (p:ℤ)*e
    · have e : (b:ℤ)*c = a*d+1 := by exact_mod_cast det
      have h : (p:ℤ)*a < q*b := by exact_mod_cast less
      refine ⟨(p:ℤ)*c-q*d,(q:ℤ)*b-p*a,sub_pos.mpr h,?_,?_,?_⟩
      · rw [abs_sub_comm ((p:ℤ)*a) (q*b),abs_of_pos (sub_pos.mpr h)] at better
        exact better
      · linear_combination (q:ℤ)*e
      · linear_combination (p:ℤ)*e
  obtain ⟨m,n,np,small,num,den⟩ := coords
  have mp : 0<m := by
    apply lt_of_not_ge
    intro nonpos
    rw [abs_of_nonpos nonpos] at small
    have d' : (d:ℤ) ≤ b := by exact_mod_cast db
    have b' : 0 < (b:ℤ) := by exact_mod_cast bp
    have p' : 0 < (p:ℤ) := by exact_mod_cast pp
    have := mul_le_mul_of_nonneg_left d' np.le
    nlinarith only [this,den,p',mul_neg_of_neg_of_pos (show m+n<0 by omega) b']
  rw [abs_of_pos mp] at small
  let M := m.toNat
  let N := n.toNat
  have cm : (M:ℤ) = m := Int.toNat_of_nonneg mp.le
  have cn : (N:ℤ) = n := Int.toNat_of_nonneg np.le
  have hit := FareyParentSufficient.mixture (m := M) (n := N) bp db
    (side.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
    (by exact_mod_cast (show 0 < (N:ℤ) by rwa [cn])) (by exact_mod_cast (cn.trans_lt (small.trans_eq cm.symm)))
  have eqn : M*a+N*c=q := by exact_mod_cast (show (M:ℤ)*a+N*c=q by rwa [cm,cn])
  have eqd : M*b+N*d=p := by exact_mod_cast (show (M:ℤ)*b+N*d=p by rwa [cm,cn])
  rwa [eqn,eqd] at hit

/-- A right Farey neighbor with positive denominator at most b. For an
integer target the next integer serves. -/
private theorem right_parent {a b : ℕ} (ap : 0<a) (bp : 0<b) (cop : a.Coprime b) :
    ∃ c d : ℕ, 0<d ∧ d≤b ∧ b*c=a*d+1 := by
  by_cases one : b=1
  · subst b; exact ⟨a+1,1,by decide,le_rfl,by ring⟩
  obtain ⟨dp,db,eq⟩ := FareyParentSufficient.parent_spec ap bp cop
  let d := FareyParentSufficient.parentDen a b
  let c := (a*d-1)/b
  change 0<d at dp
  change d≤b at db
  change a*d=b*c+1 at eq
  have ds : d<b := lt_of_le_of_ne db (by
    intro same
    have dvd : b ∣ 1 := (Nat.dvd_add_right (dvd_mul_right b c)).mp
      (eq ▸ (same ▸ dvd_mul_left b a))
    exact one (Nat.dvd_one.mp dvd))
  have ca : c ≤ a := by
    apply Nat.le_of_mul_le_mul_left (c:=b) _ bp
    have h := Nat.mul_le_mul_left a db
    nlinarith only [h,eq]
  refine ⟨a-c,b-d,Nat.sub_pos_of_lt ds,Nat.sub_le ..,?_⟩
  have left := congrArg (fun v => b*v) (Nat.sub_add_cancel ca)
  have right := congrArg (fun v => a*v) (Nat.sub_add_cancel db)
  dsimp at left right
  nlinarith only [left,right,eq]

/-- Strict record among nonnegative numerators and denominators 1,…,b.
The candidate and a competitor at the same denominator may have different
numerators. The result uses Mathlib's ordinary convergents, including the
exact last convergent of a rational. -/
theorem record_convergent {p q a b : ℕ} (pp : 0<p) (ap : 0<a) (bp : 0<b)
    (cop : a.Coprime b)
    (record : ∀ u v : ℕ, 0<v → v≤b → (u,v)≠(a,b) →
      |(p:ℤ)*a-q*b| < |(p:ℤ)*u-q*v|) :
    ∃ i, (a:ℚ)/b=((q:ℝ)/p).convergent i := by
  rcases lt_trichotomy (q*b) (p*a) with below | same | above
  · obtain ⟨dp,db,det⟩ := FareyParentSufficient.parent_spec ap bp cop
    let d := FareyParentSufficient.parentDen a b
    let c := (a*d-1)/b
    change a*d=b*c+1 at det
    have ne : (c,d)≠(a,b) := by
      intro eq
      have ec := congrArg Prod.fst eq
      have ed := congrArg Prod.snd eq
      change c=a at ec
      change d=b at ed
      rw [ec,ed] at det
      nlinarith only [det]
    exact neighbor_record pp bp db (Or.inl ⟨det,below⟩) (record c d dp db ne)
  · apply Real.exists_rat_eq_convergent
    have equal : (q:ℝ)/p = ((a:ℚ)/b:ℚ) := by
      push_cast
      apply (div_eq_div_iff (by positivity) (by positivity)).mpr
      exact_mod_cast same.trans (Nat.mul_comm p a)
    rw [equal,sub_self,abs_zero]
    positivity
  · obtain ⟨c,d,dp,db,det⟩ := right_parent ap bp cop
    have ne : (c,d)≠(a,b) := by
      rintro ⟨⟩
      nlinarith only [det]
    exact neighbor_record pp bp db (Or.inr ⟨det,above⟩) (record c d dp db ne)

/-- Integral numerator competitor form, with the error orientation used by
the factor-allocation search. -/
theorem of_integer_record {p q a b : ℕ} (pp : 0<p) (ap : 0<a) (bp : 0<b)
    (cop : a.Coprime b)
    (record : ∀ u : ℤ, ∀ v : ℕ, 0<v → v≤b → (u,v)≠((a:ℤ),b) →
      |(a:ℤ)*p-(b:ℤ)*q| < |u*p-(v:ℤ)*q|) :
    ∃ i, (a:ℚ)/b=((q:ℝ)/p).convergent i := by
  apply record_convergent pp ap bp cop
  intro u v vp cap ne
  have neq : ((u:ℤ),v) ≠ ((a:ℤ),b) := by
    intro equal
    obtain ⟨left,right⟩ := Prod.mk.inj equal
    exact ne (Prod.ext (by exact_mod_cast left) right)
  simpa only [mul_comm] using record u v vp cap neq

/-- On targets at least one, positive competitor numerators already imply
the same record: for each denominator v the positive numerator v is closer
than zero. -/
theorem positive_record {p q a b : ℕ} (pp : 0<p) (pq : p≤q) (ap : 0<a)
    (bp : 0<b) (cop : a.Coprime b)
    (record : ∀ u v : ℕ, 0<u → 0<v → v≤b → (u,v)≠(a,b) →
      |(p:ℤ)*a-q*b| < |(p:ℤ)*u-q*v|) :
    ∃ i, (a:ℚ)/b=((q:ℝ)/p).convergent i := by
  apply record_convergent pp ap bp cop
  intro u v vp vb ne
  rcases Nat.eq_zero_or_pos u with rfl | up
  · have r : (p:ℤ)*v ≤ q*v := by exact_mod_cast Nat.mul_le_mul_right v pq
    have pos : 0 < (p:ℤ)*v := by exact_mod_cast Nat.mul_pos pp vp
    have near : |(p:ℤ)*v-q*v| < |(p:ℤ)*0-q*v| := by
      rw [abs_of_nonpos (sub_nonpos.mpr r),mul_zero,zero_sub,abs_neg,abs_of_nonneg (pos.le.trans r)]
      linarith only [pos]
    by_cases same : (v,v)=(a,b)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      exact near
    · exact (record v v vp vp vb same).trans near
  · exact record u v up vp vb ne

private theorem bounded_row (i u v : ℕ) (x y : UpperConvergentDeficit.Row) :
    ∃ j ≤ v, UpperConvergentDeficit.indexed i u v x y =
      UpperConvergentDeficit.indexed j u v x y := by
  induction v using Nat.strong_induction_on generalizing i u x y with
  | h v ih =>
    by_cases zero : v=0
    · subst v
      exact ⟨0,le_rfl,by cases i <;> simp [UpperConvergentDeficit.indexed]⟩
    cases i with
    | zero => exact ⟨0,Nat.zero_le _,rfl⟩
    | succ i =>
      have rem := Nat.mod_lt u (Nat.pos_of_ne_zero zero)
      obtain ⟨j,bound,same⟩ := ih (u%v) rem i v y (UpperConvergentDeficit.step x y (u/v))
      exact ⟨j+1,by omega,by simpa only [UpperConvergentDeficit.indexed,if_neg zero] using same⟩

/-- Membership in the finite natural Euclidean enumeration, even if the
Mathlib index was chosen past termination. -/
theorem euclidean_witness {p q a b : ℕ} (pp : 0<p)
    (present : ∃ i, (a:ℚ)/b=((q:ℝ)/p).convergent i) :
    ∃ j ≤ p,
      let z := UpperConvergentDeficit.indexed j q p ⟨0,1⟩ ⟨1,0⟩
      (a:ℚ)/b=(z.a:ℚ)/z.b := by
  obtain ⟨i,hit⟩ := present
  obtain ⟨j,bound,same⟩ := bounded_row i q p ⟨0,1⟩ ⟨1,0⟩
  refine ⟨j,bound,?_⟩
  rw [←same]
  exact hit.trans (UpperConvergentDeficit.agreement q p i pp).symm

end PrimeFactors.RationalRecordConvergent
