import PrimeFactors.PascalRawSignature
import PrimeFactors.PrimePower

/-! The canonical Pascal residue yields a depressed cubic after translating the unknown
larger prime by one. Its discriminant and two coefficients classify unique roots. -/

namespace PrimeFactors.PascalOddPrimeRoots

variable {R : Type*} [CommRing R]

def cubic (u v x : R) : R := x^3+u*x+v
def quad (u r x : R) : R := x^2+r*x+(u+r^2)
def slope (u r : R) : R := 3*r^2+u
def tailDisc (u r : R) : R := -3*r^2-4*u
def disc (u v : R) : R := -4*u^3-27*v^2

/-- At odd primes this is the triple-root condition, including characteristic three. -/
def Triple (u v : R) : Prop := u=0 ∧ (v=0 ∨ (3:R)=0)

theorem pascal_root {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p) :
    let c : ℤ := FactorSumPascalCoefficient.raw (p*q)
    cubic (-1-2*c) (-2*(c+p*q)) ((q:ℤ)-1)=0 := by
  have h := FactorSumPascalCoefficient.raw_identity hp hq lt op oq bal
  have h' : 2*(FactorSumPascalCoefficient.raw (p*q):ℤ)+2*p+3*q=(q:ℤ)^2+2 := by exact_mod_cast h
  dsimp [cubic]
  linear_combination -(q:ℤ)*h'

theorem split {u v r : R} (root : cubic u v r=0) (x : R) :
    cubic u v x=(x-r)*quad u r x := by
  dsimp [cubic,quad] at *
  linear_combination root

theorem discriminant {u v r : R} (root : cubic u v r=0) :
    disc u v=tailDisc u r*(slope u r)^2 := by
  have vform : v= -r^3-u*r := by dsimp [cubic] at root; linear_combination root
  rw [disc,tailDisc,slope,vform]
  ring

private theorem quad_at (u r : R) : quad u r r=slope u r := by dsimp [quad,slope]; ring

private theorem roots_square (u r : R) (two : IsUnit (2:R)) :
    (∃x, quad u r x=0) ↔ IsSquare (tailDisc u r) := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨2*x+r,?_⟩
    dsimp [quad,tailDisc] at *
    linear_combination -4*h
  · rintro ⟨t,ht⟩
    obtain ⟨e,he⟩ := two
    let h : R := ↑(e⁻¹)
    have half : 2*h=1 := by rw [←he]; exact e.mul_inv
    refine ⟨(t-r)*h,?_⟩
    have eq : 4*quad u r ((t-r)*h)=0 := by
      calc
        _ = (2*((t-r)*h)+r)^2-tailDisc u r := by dsimp [quad,tailDisc]; ring
        _ = t^2-tailDisc u r := by rw [show 2*((t-r)*h)+r=t by linear_combination (t-r)*half]
        _ = 0 := by rw [ht]; ring
    calc
      _ = (4*quad u r ((t-r)*h))*(h^2) := by
        conv_lhs => rw [←one_mul (quad _ _ _), ←one_pow 2, ←half]
        ring
      _ = 0 := by rw [eq]; ring

private theorem square_times_unit (d t : R) (ut : IsUnit t) :
    IsSquare (d*t^2) ↔ IsSquare d := by
  obtain ⟨z,rfl⟩ := ut
  constructor
  · rintro ⟨x,h⟩
    refine ⟨x*↑(z⁻¹),?_⟩
    calc
      d = (d*(↑z:R)^2)*(↑(z⁻¹):R)^2 := by
        rw [mul_assoc, ←mul_pow, z.mul_inv, one_pow, mul_one]
      _ = _ := by rw [h]; ring
  · exact fun h => h.mul (IsSquare.sq _)

private theorem triple_at {F : Type*} [Field F] {u v r : F} (h : cubic u v r=0) :
    Triple u v ↔ slope u r=0 ∧ 3*r=0 := by
  dsimp [Triple,slope,cubic] at *
  constructor
  · rintro ⟨rfl,z|three⟩
    · have r0 : r=0 := by simpa [z] using h
      simp [r0]
    · simp [three]
  · rintro ⟨s,t⟩
    have uz : u=0 := by linear_combination s-r*t
    refine ⟨uz,?_⟩
    rcases mul_eq_zero.mp t with z|z
    · exact Or.inr z
    · exact Or.inl (by simpa [z] using h)

private theorem disc_square_field {F : Type*} [Field F] {u v r : F}
    (root : cubic u v r=0) (two : IsUnit (2:F)) :
    IsSquare (disc u v) ↔ IsSquare (tailDisc u r) := by
  rw [discriminant root]
  by_cases z : slope u r=0
  · have s := (roots_square u r two).mp ⟨r,(quad_at u r).trans z⟩
    simp [z,s]
  · exact square_times_unit _ _ (isUnit_iff_ne_zero.mpr z)

/-- The unique prime-field residue occurs on a nonsquare discriminant or a triple root. -/
theorem prime_gate {F : Type*} [Field F] {u v r : F} (root : cubic u v r=0)
    (two : IsUnit (2:F)) :
    (∀ x, cubic u v x=0 → x=r) ↔ ¬IsSquare (disc u v) ∨ Triple u v := by
  rw [disc_square_field root two, ←roots_square u r two, triple_at root]
  constructor
  · intro only
    by_cases has : ∃x,quad u r x=0
    · right
      obtain ⟨x,hx⟩ := has
      have qr : quad u r r=0 := only x (by rw [split root,hx,mul_zero]) ▸ hx
      have other : quad u r (-(2*r))=0 := by dsimp [quad] at *; linear_combination qr
      have eq := only (-(2*r)) (by rw [split root,other,mul_zero])
      exact ⟨(quad_at _ _).symm.trans qr,by linear_combination -eq⟩
    · exact Or.inl has
  · rintro (none|⟨hs,ht⟩) x hx
    · rcases mul_eq_zero.mp ((split root x).symm.trans hx) with z|z
      · exact sub_eq_zero.mp z
      · exact (none ⟨x,z⟩).elim
    · have val : cubic u v x=(x-r)^3 := by
        rw [split root]
        dsimp [quad,slope] at *
        linear_combination (x-r)*hs+(x-r)^2*ht
      exact sub_eq_zero.mp (pow_eq_zero (val.symm.trans hx))

variable {ℓ : ℕ} [pr : Fact ℓ.Prime]

def UniqueAt (m : ℕ) (u v r : ℤ) : Prop :=
  ∀ x : ZMod m, cubic (u:ZMod m) v x=0 → x=r

private noncomputable def down (ℓ k : ℕ) : ZMod (ℓ^(k+1)) →+* ZMod ℓ :=
  ZMod.castHom (dvd_pow_self _ (Nat.succ_ne_zero k)) _

private theorem unit_above (k : ℕ) {x : ZMod (ℓ^(k+1))} (nz : down ℓ k x≠0) : IsUnit x := by
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
  have nzd : ¬(ℓ:ℤ)∣z := by
    intro h
    apply nz
    simpa [down] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  have cop := (pr.out.coprime_iff_not_dvd.mpr (fun h => nzd (Int.natCast_dvd.mpr h))).symm
  have unit := (ZMod.isUnit_iff_coprime z.natAbs (ℓ^(k+1))).mpr (cop.pow_right _)
  rcases Int.natAbs_eq z with pos|neg
  · have eq := congrArg (fun t : ℤ => (t:ZMod (ℓ^(k+1)))) pos
    simp only [Int.cast_natCast] at eq
    rw [eq]
    exact unit
  · have eq := congrArg (fun t : ℤ => (t:ZMod (ℓ^(k+1)))) neg
    simp only [Int.cast_neg,Int.cast_natCast] at eq
    rw [eq,IsUnit.neg_iff]
    exact unit

private theorem regular_gate (odd : ℓ≠2) {u v r : ℤ} (h : cubic u v r=0)
    (simple : slope (u:ZMod ℓ) r≠0) (k : ℕ) :
    UniqueAt (ℓ^(k+1)) u v r ↔ ¬IsSquare ((disc u v:ℤ):ZMod (ℓ^(k+1))) := by
  let m := ℓ^(k+1)
  have hroot : cubic (u:ZMod m) v r=0 := by
    simpa [cubic] using congrArg (Int.castRingHom (ZMod m)) h
  have twop : (2:ZMod ℓ)≠0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  have two : IsUnit (2:ZMod m) := unit_above k (by simpa only [map_ofNat] using twop)
  have rd : IsUnit (slope (u:ZMod m) r) := unit_above k (by simpa only [slope,map_add,map_mul,map_pow,map_ofNat,map_intCast] using simple)
  have integral : ((disc u v:ℤ):ZMod m)=disc (u:ZMod m) v := by simp [disc]
  change _ ↔ ¬IsSquare ((disc u v:ℤ):ZMod m)
  rw [integral,discriminant hroot,square_times_unit _ _ rd,←roots_square _ _ two]
  constructor
  · rintro only ⟨x,hx⟩
    have same := only x (by rw [split hroot,hx,mul_zero])
    rw [same,quad_at] at hx
    apply simple
    simpa only [slope,map_add,map_mul,map_pow,map_ofNat,map_intCast,map_zero] using congrArg (down ℓ k) hx
  · intro no x hx
    have fac := (split hroot x).symm.trans hx
    by_cases sm : down ℓ k x=(r:ZMod ℓ)
    · have good : IsUnit (quad (u:ZMod m) r x) :=
        unit_above k (by
          simp only [quad,map_add,map_mul,map_pow,map_intCast,sm]
          simpa only [←quad_at,quad] using simple)
      exact sub_eq_zero.mp (good.mul_right_cancel (fac.trans (zero_mul _).symm))
    · have good : IsUnit (x-(r:ZMod m)) := unit_above k (by simpa using sub_ne_zero.mpr sm)
      exact (no ⟨x,good.mul_left_cancel (fac.trans (mul_zero _).symm)⟩).elim

private theorem singular_not_unique {u v r : ℤ} (h : cubic u v r=0)
    (sing : slope (u:ZMod ℓ) r=0) (k : ℕ) : ¬UniqueAt (ℓ^(k+2)) u v r := by
  let m := ℓ^(k+2)
  let t : ℤ := (ℓ:ℤ)^(k+1)
  have low : (t:ZMod ℓ)=0 := by simp [t]
  have next : (ℓ:ℤ)∣quad u r (r+t) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa [quad,low,←quad_at] using sing
  have high : (m:ℤ)∣cubic u v (r+t) := by
    rw [split h,add_sub_cancel_left]
    obtain ⟨z,hz⟩ := next
    refine ⟨z,?_⟩
    dsimp [m,t]
    push_cast
    rw [hz,pow_succ (ℓ:ℤ) (k+1)]
    ring
  intro unique
  have rx : cubic (u:ZMod m) v ((r+t:ℤ):ZMod m)=0 := by
    simpa [cubic] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr high
  have same := unique _ rx
  have tz : (t:ZMod m)=0 := by simpa using same
  have div := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp tz
  have lpos : 1<(ℓ:ℤ) := by exact_mod_cast pr.out.one_lt
  have tpos : 0<t := pow_pos (by omega) _
  have gr : t<(m:ℤ) := by
    dsimp [t,m]
    push_cast
    rw [pow_succ (ℓ:ℤ) (k+1)]
    simpa using mul_lt_mul_of_pos_left lpos tpos
  exact (not_le_of_gt gr) (Int.le_of_dvd tpos div)

/-- At every exponent at least two, a nonsquare lifted discriminant and a
nontriple base cubic are together necessary and sufficient for a unique residue. -/
theorem power_gate (odd : ℓ≠2) {u v r : ℤ} (h : cubic u v r=0) (k : ℕ) :
    UniqueAt (ℓ^(k+2)) u v r ↔
      ¬Triple (u:ZMod ℓ) v ∧ ¬IsSquare ((disc u v:ℤ):ZMod (ℓ^(k+2))) := by
  have base : cubic (u:ZMod ℓ) v r=0 := by
    simpa [cubic] using congrArg (Int.castRingHom (ZMod ℓ)) h
  rw [triple_at base]
  by_cases regular : slope (u:ZMod ℓ) r≠0
  · simp [regular,regular_gate odd h regular (k+1)]
  · push_neg at regular
    rw [iff_false_left (singular_not_unique h regular k)]
    rintro ⟨nontriple,nonsq⟩
    have slope' : 3*(r:ZMod ℓ)≠0 := fun x => nontriple ⟨regular,x⟩
    have eq : ((tailDisc u r:ℤ):ZMod ℓ)=(3*(r:ZMod ℓ))^2 := by
      dsimp [tailDisc,slope] at *
      push_cast
      linear_combination -4*regular
    have sq := (isSquare_primePow_iff_of_unit odd (tailDisc u r) (eq ▸ pow_ne_zero 2 slope')
      (k+1)).mpr (eq ▸ IsSquare.sq _)
    apply nonsq
    rw [discriminant h]
    push_cast
    exact sq.mul (IsSquare.sq _)

private theorem keep_precision {l : ℤ} (prime : Prime l) (k e : ℕ) {a b : ℤ}
    (prod : l^(k+e)∣a*b) (miss : ¬l^(e+1)∣b) : l^k∣a := by
  induction e generalizing b with
  | zero =>
    apply prime.pow_dvd_of_dvd_mul_left k (a:=b) (by simpa using miss)
    simpa [mul_comm] using prod
  | succ e ih =>
    by_cases has : l∣b
    · obtain ⟨t,rfl⟩ := has
      apply ih (b:=t)
      · obtain ⟨w,hw⟩ := prod
        refine ⟨w,mul_left_cancel₀ prime.ne_zero ?_⟩
        calc
          l*(a*t) = a*(l*t) := by ring
          _ = l^(k+(e+1))*w := hw
          _ = l*(l^(k+e)*w) := by rw [←Nat.add_assoc,pow_succ]; ring
      · intro cut
        apply miss
        simpa [pow_succ',mul_assoc] using mul_dvd_mul_left l cut
    · apply prime.pow_dvd_of_dvd_mul_left k (a:=b) has
      exact (pow_dvd_pow l (by omega : k≤k+(e+1))).trans (by simpa [mul_comm] using prod)

/-- A nonsquare at precision e+1 supplies every digit of the true root if e extra
digits of the reduced Pascal entry are acquired. This includes triple reductions. -/
theorem precision {u v r : ℤ} (h : cubic u v r=0) (k e : ℕ)
    (miss : ¬IsSquare ((disc u v:ℤ):ZMod (ℓ^(e+1)))) {x : ℤ}
    (hit : (ℓ:ℤ)^(k+e)∣cubic u v x) : (ℓ:ℤ)^k∣x-r := by
  rw [split h] at hit
  apply keep_precision (Nat.prime_iff_prime_int.mp pr.out) k e hit
  intro exactQuad
  apply miss
  rw [discriminant h]
  push_cast
  apply IsSquare.mul _ (IsSquare.sq _)
  have dvd : ((ℓ^(e+1):ℕ):ℤ)∣quad u r x := by exact_mod_cast exactQuad
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dvd
  refine ⟨2*(x:ZMod (ℓ^(e+1)))+r,?_⟩
  dsimp [quad,tailDisc] at *
  push_cast at *
  linear_combination -4*zero

private theorem three_table : ∀ p q c : ZMod 3, p≠0 → q≠0 →
    2*c+2*p+3*q=q^2+2 →
    c= -p ∧ (∀x, cubic (-1-2*c) (-2*(c+p*q)) (x-1)=0 ↔ x=q) ∧
    (p=1 → ¬Triple (-1-2*c) (-2*(c+p*q)) ∧ ¬IsSquare (disc (-1-2*c) (-2*(c+p*q)))) ∧
    (p≠1 → Triple (-1-2*c) (-2*(c+p*q))) := by
  intro p q c pn qn eqn
  have const : ∀ P Q C : ZMod 3, Q≠0 → 2*C+2*P+3*Q=Q^2+2 → C= -P := by decide
  obtain rfl := const p q c qn eqn
  have point : ∀ P Q X : ZMod 3, P≠0 → Q≠0 →
      (cubic (-1-2*(-P)) (-2*(-P+P*Q)) (X-1)=0 ↔ X=Q) := by decide
  refine ⟨rfl,fun x => point p q x pn qn,?_,?_⟩
  · intro p1
    subst p
    have coeff : (-1-2*(-1):ZMod 3)≠0 := by decide
    have ds : ∀ Q : ZMod 3, disc (-1-2*(-1)) (-2*(-1+1*Q))=2 := by decide
    have non : ∀ z : ZMod 3, (2:ZMod 3)≠z*z := by decide
    exact ⟨fun h => coeff h.1,fun ⟨z,hz⟩ => non z ((ds q).symm.trans hz)⟩
  · intro away
    have z : ∀ P : ZMod 3, P≠0 → P≠1 → -1-2*(-P)=0 := by decide
    exact ⟨z p pn away,Or.inr (by decide)⟩

/-- At three the observed trit always determines the larger prime modulo three.
    Higher precisions have a unique root exactly on the smaller-prime class one. -/
theorem three_decoder {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p) (large : 3<p) (k : ℕ) :
    let c : ℤ := FactorSumPascalCoefficient.raw (p*q)
    let u : ℤ := -1-2*c
    let v : ℤ := -2*(c+p*q)
    (c:ZMod 3)= -(p:ZMod 3) ∧
    (∀ x : ZMod 3, cubic (u:ZMod 3) v (x-1)=0 ↔ x=q) ∧
    (UniqueAt (3^(k+2)) u v ((q:ℤ)-1) ↔ (p:ZMod 3)=1) := by
  dsimp only
  let c : ℤ := FactorSumPascalCoefficient.raw (p*q)
  let u := -1-2*c
  let v : ℤ := -2*(c+p*q)
  have nz (t : ℕ) (pt : t.Prime) (sz : 3<t) : (t:ZMod 3)≠0 := by
    intro z
    have d := (ZMod.natCast_zmod_eq_zero_iff_dvd t 3).mp z
    rcases pt.eq_one_or_self_of_dvd 3 d with e|e <;> omega
  have rawEq := FactorSumPascalCoefficient.raw_identity hp hq lt op oq bal
  have ec : 2*(c:ZMod 3)+2*p+3*q=(q:ZMod 3)^2+2 := by
    simpa [c] using congrArg (fun t:ℕ => (t:ZMod 3)) rawEq
  obtain ⟨reading,test,reg,trip⟩ := three_table _ _ _ (nz p hp large) (nz q hq (by omega)) ec
  refine ⟨reading,by simpa [u,v] using test,?_⟩
  change UniqueAt (3^(k+2)) u v ((q:ℤ)-1) ↔ _
  rw [power_gate (by decide : 3≠2) (pascal_root hp hq lt op oq bal) k]
  by_cases one : (p:ZMod 3)=1
  · obtain ⟨nt,ns⟩ := reg one
    refine iff_of_true ⟨by simpa [u,v] using nt,?_⟩ one
    rintro ⟨z,hz⟩
    apply ns
    refine ⟨down 3 (k+1) z,?_⟩
    change ((disc u v:ℤ):ZMod (3^(k+2)))=z*z at hz
    have low := congrArg (down 3 (k+1)) hz
    simp only [map_intCast,map_mul] at low
    simpa [disc,u,v,c] using low
  · exact iff_of_false (fun h => h.1 (by simpa [u,v] using trip one)) one

/-- A fixed odd observation modulus can encounter the three fixed integral roots
-4, -1, 8 modulo that modulus on arbitrarily large balanced semiprimes. -/
theorem fixed_menu {M : ℕ} [NeZero M] (odd : Odd M) (B : ℕ) :
    ∃ p q : ℕ, B<p ∧ p<q ∧ p.Prime ∧ q.Prime ∧ q<2*p ∧
      (p:ZMod M)= -4 ∧ (q:ZMod M)= -4 ∧ ((p*q:ℕ):ZMod M)=16 ∧
      (FactorSumPascalCoefficient.raw (p*q):ZMod M)=19 ∧
      ∀ x : ZMod M, cubic (-1-2*(FactorSumPascalCoefficient.raw (p*q):ZMod M))
        (-2*((FactorSumPascalCoefficient.raw (p*q):ZMod M)+p*q)) (x-1)=
        (x+4)*(x+1)*(x-8) := by
  have two : IsUnit (2:ZMod M) := (ZMod.isUnit_iff_coprime 2 _).mpr odd.coprime_two_left
  have four : IsUnit (-4:ZMod M) := (IsUnit.neg_iff _).mpr (by
    convert two.mul two using 1
    norm_num)
  obtain ⟨p,q,above,lt,hp,hq,cell,rp,rq⟩ := PascalRawSignature.prime_square_cell
    four.unit (max B 5)
  rw [four.unit_spec] at rp rq
  have p5 : 5≤p := by omega
  have op := hp.odd_of_ne_two (by omega)
  have oq := hq.odd_of_ne_two (by omega)
  have bal := (PascalRawSignature.midpoint p5 lt op oq cell).2
  have eq := FactorSumPascalCoefficient.raw_identity hp hq lt op oq bal
  have high := congrArg (fun t : ℕ => (t:ZMod M)) eq
  push_cast at high
  rw [rp,rq] at high
  have c : (FactorSumPascalCoefficient.raw (p*q):ZMod M)=19 := by
    apply two.mul_left_cancel
    linear_combination high
  refine ⟨p,q,by omega,lt,hp,hq,bal,rp,rq,by push_cast; rw [rp,rq]; ring,c,?_⟩
  intro x
  rw [c,rp,rq,cubic]
  ring

private theorem template_three {l : ℕ} [prm : Fact l.Prime] (large : 3<l) :
    Nat.card {x : ZMod l // (x+4)*(x+1)*(x-8)=0}=3 := by
  classical
  have two : (2:ZMod l)≠0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  have three : (3:ZMod l)≠0 := fun h =>
    (not_le_of_gt large) (Nat.le_of_dvd (by decide : 0<3) ((ZMod.natCast_zmod_eq_zero_iff_dvd 3 l).mp h))
  have a : (-4:ZMod l)≠ -1 := fun h => three (by linear_combination -h)
  have b : (-4:ZMod l)≠8 := fun h => (mul_ne_zero (pow_ne_zero 2 two) three)
    (by linear_combination -h)
  have c : (-1:ZMod l)≠8 := fun h => (pow_ne_zero 2 three) (by linear_combination -h)
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have support : Finset.univ.filter (fun x : ZMod l => (x+4)*(x+1)*(x-8)=0)={-4,-1,8} := by
    ext x
    simp [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg,or_assoc]
  rw [support]
  simp [a,b,c]

/-- At the public template the CRT ambiguity is exactly three choices for every
distinct selected prime greater than three. -/
theorem menu_count {I : Type*} [Fintype I] (l : I→ℕ)
    (primes : ∀ i,(l i).Prime) (large : ∀ i,3<l i)
    (cop : Pairwise fun i j => (l i).Coprime (l j)) :
    Nat.card {x : ZMod (∏ i,l i) // (x+4)*(x+1)*(x-8)=0}=3^Fintype.card I := by
  classical
  let e := ZMod.prodEquivPi l cop
  let P (i:I) (x:ZMod (l i)) := (x+4)*(x+1)*(x-8)=0
  have coord (x : ZMod (∏ i,l i)) : (x+4)*(x+1)*(x-8)=0 ↔ ∀ i,P i (e x i) := by
    rw [←e.injective.eq_iff]
    simp only [map_mul,map_add,map_sub,map_ofNat,map_one,map_zero,DFunLike.ext'_iff,funext_iff]
    rfl
  have count := Nat.card_congr (((e.toEquiv.subtypeEquiv
    (p:=fun x => (x+4)*(x+1)*(x-8)=0) (q:=fun x => ∀ i,P i (x i)) coord).trans
    (Equiv.subtypePiEquivPi (p:=P))))
  have each (i:I) : Nat.card {x : ZMod (l i) // P i x}=3 := by
    letI : Fact (l i).Prime := ⟨primes i⟩
    exact template_three (large i)
  rw [count,Nat.card_pi]
  simp [each]

end PrimeFactors.PascalOddPrimeRoots
