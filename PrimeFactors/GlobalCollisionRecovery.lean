import PrimeFactors.QuadraticCollisionRows
import Mathlib.Tactic.ReduceModChar
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic

/-! Harvey's collision search distinguishes matches at one prime from matches
at the whole product (arXiv:2010.05450, Algorithms 4.1–4.2). Gao, Feng, Hu and
Pan solve the integer row quadratic at whole-product matches (arXiv:2512.19076,
Algorithm 4.3 and Proposition 4.5). Here the quadratic uses the signed weights
of `QuadraticCollisionRows`. A wrong modular match may still fail its square test. -/
namespace PrimeFactors.GlobalCollisionRecovery
open QuadraticCollisionRows

/-- The weighted sum proposed by an individual public baby label. -/
def total (m j a b i : ℤ) := m^2*i-intercept m j a b

def delta (N a t T : ℤ) := T^2-4*a*t*N

/-- Both divisions can be tried at a square. `accepts` checks each proposed
integer by exact multiplication, size and divisibility. -/
def candidates (N a t T : ℤ) : ℤ × ℤ :=
  let d := (delta N a t T).sqrt
  ((T+d)/(2*a),(T-d)/(2*a))

def accepts (N a t T d : ℤ) : Prop :=
  0≤delta N a t T ∧ (delta N a t T).sqrt^2=delta N a t T ∧
  ((2*a)*d=T+(delta N a t T).sqrt ∨ (2*a)*d=T-(delta N a t T).sqrt) ∧ 1<d ∧ d<N ∧ d ∣ N

theorem square_at_label {N a t T p q : ℤ} (product : N=p*q) (label : T=a*p+t*q) :
    delta N a t T=(a*p-t*q)^2 := by rw [product,label]; unfold delta; ring

private theorem signs {N a t T p q : ℤ} (product : N=p*q) (label : T=a*p+t*q) :
    ((2*a)*p=T+(delta N a t T).sqrt ∨ (2*a)*p=T-(delta N a t T).sqrt) := by
  have root : (delta N a t T).sqrt=|a*p-t*q| := by
    rw [square_at_label product label,pow_two,Int.sqrt_eq,Int.natCast_natAbs]
  rw [root,label]
  by_cases positive : 0≤a*p-t*q
  · left; rw [abs_of_nonneg positive]; ring
  · right; rw [abs_of_neg (lt_of_not_ge positive)]; ring

/-- At the true label one of the two integer candidates is exactly the factor,
including for a negative or zero second weight. -/
theorem recovers {N a t T p q : ℤ} (ap : 0<a) (product : N=p*q) (label : T=a*p+t*q) :
    (candidates N a t T).1=p ∨ (candidates N a t T).2=p := by
  have nz : 2*a≠0 := by positivity
  rcases signs product label with eq|eq
  · left; dsimp [candidates]; rw [←eq]; exact Int.mul_ediv_cancel_left _ nz
  · right; dsimp [candidates]; rw [←eq]; exact Int.mul_ediv_cancel_left _ nz

theorem accepts_true {N a t T p q : ℤ} (hp : 1<p) (hq : 1<q)
    (product : N=p*q) (label : T=a*p+t*q) : accepts N a t T p := by
  have square := square_at_label product label
  refine ⟨square ▸ sq_nonneg _,?_,signs product label,hp,?_,⟨q,product⟩⟩
  · rw [square]
    have root : ((a*p-t*q)^2).sqrt=|a*p-t*q| := by rw [pow_two,Int.sqrt_eq,Int.natCast_natAbs]
    rw [root,sq_abs]
  · rw [product]; exact lt_mul_of_one_lt_right (by omega) hq

/-- A trivial row shift changes the baby index and giant by the same exponent;
its proposed integer sum, discriminant and factor candidates stay identical. -/
theorem shifted_total (m j a b i z : ℤ) : total m j a (b+z*m) (i+z)=total m j a b i := by
  unfold total intercept; ring

/-- The modular gcd uses a canonical representative of the difference. -/
noncomputable def hit {N : ℕ} (x y : ZMod N) := N.gcd (x-y).val

theorem full_iff {N : ℕ} [NeZero N] (x y : ZMod N) : hit x y=N ↔ x=y := by
  rw [hit,Nat.gcd_eq_left_iff_dvd,←ZMod.natCast_zmod_eq_zero_iff_dvd,ZMod.natCast_zmod_val,sub_eq_zero]

/-- Multiplying both modular powers by a unit preserves the actual gcd. -/
theorem hit_unit {N : ℕ} [NeZero N] (x y : ZMod N) (v : (ZMod N)ˣ) :
    hit (x*(v:ZMod N)) (y*(v:ZMod N))=hit x y := by
  have cop : (v:ZMod N).val.Coprime N := (ZMod.isUnit_iff_coprime _ _).mp
    (by simpa only [ZMod.natCast_zmod_val] using v.isUnit)
  unfold hit
  rw [←sub_mul,ZMod.val_mul,Nat.gcd_comm N,←Nat.gcd_rec,Nat.gcd_comm N,
    Nat.Coprime.gcd_mul_right_cancel _ cop,Nat.gcd_comm]

/-- Shifting the baby index along with the trivial row leaves its collision gcd unchanged. -/
theorem shifted_hit {N : ℕ} [NeZero N] (z : (ZMod N)ˣ) (m j a b c i k : ℤ) :
    hit (↑(z^(giant m j a (b+k*m) (c+k*j))) : ZMod N) (↑(z^(m^2*(i+k))) : ZMod N) =
    hit (↑(z^(giant m j a b c)) : ZMod N) (↑(z^(m^2*i)) : ZMod N) := by
  rw [shifted_giant,show m^2*(i+k)=m^2*i+k*m^2 by ring,zpow_add,zpow_add,Units.val_mul,Units.val_mul]
  exact hit_unit _ _ _

private theorem first_or_full {p q : ℕ} (hq : q.Prime) {d : ℕ} (div : p ∣ d) :
    (p*q).gcd d=p ∨ (p*q).gcd d=p*q := by
  obtain ⟨k,rfl⟩ := div
  rw [Nat.gcd_mul_left]
  rcases (Nat.dvd_prime hq).mp (Nat.gcd_dvd_left q k) with eq|eq
  · left; simp [eq]
  · right; simp [eq]

/-- At the true local factor label the two public powers agree modulo `p`. -/
theorem local_power {p q : ℕ} (hp : p.Prime) (z : (ZMod (p*q))ˣ) {m j a b c t i : ℤ}
    (row : Encodes (p*q:ℕ) m j a b c t) (label : total m j a b i=a*p+t*q) :
    let f := ZMod.castHom (dvd_mul_right p q) (ZMod p)
    f ((z^(giant m j a b c) : (ZMod (p*q))ˣ) : ZMod (p*q))=
      f ((z^(m^2*i) : (ZMod (p*q))ˣ) : ZMod (p*q)) := by
  intro f
  letI : Fact p.Prime := ⟨hp⟩
  let w := Units.map f.toMonoidHom z
  have period : w^((p:ℤ)-1)=1 := by
    rw [show (p:ℤ)-1=((p-1:ℕ):ℤ) by exact_mod_cast (Int.natCast_sub hp.one_le).symm,
      zpow_natCast,←(Nat.prime_iff_card_units _).mp hp]
    exact pow_card_eq_one
  have eq := power_match (z:=w) (i:=i) period row (Nat.cast_mul p q) (by unfold total at label; linarith)
  change ((Units.map f.toMonoidHom (z^(giant m j a b c)) : (ZMod p)ˣ):ZMod p)=
    ((Units.map f.toMonoidHom (z^(m^2*i)) : (ZMod p)ˣ):ZMod p)
  rw [map_zpow,map_zpow]
  exact congrArg Units.val eq

/-- A true labeled collision gives either the first prime by gcd or an equality
modulo `N` whose two public quadratic candidates include that prime. -/
theorem recover_or_full {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (z : (ZMod (p*q))ˣ) {m j a b c t i : ℤ} (ap : 0<a)
    (row : Encodes (p*q:ℕ) m j a b c t) (label : total m j a b i=a*p+t*q) :
    let x := ((z^(giant m j a b c) : (ZMod (p*q))ˣ):ZMod (p*q))
    let y := ((z^(m^2*i) : (ZMod (p*q))ˣ):ZMod (p*q))
    let T := total m j a b i
    hit x y=p ∨ (hit x y=p*q ∧ x=y ∧ accepts (p*q:ℕ) a t T p ∧
      ((candidates (p*q:ℕ) a t T).1=p ∨ (candidates (p*q:ℕ) a t T).2=p)) := by
  intro x y T
  haveI : NeZero (p*q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  let f := ZMod.castHom (dvd_mul_right p q) (ZMod p)
  have localEq : f x=f y := local_power hp z row label
  have div : p ∣ (x-y).val := by
    apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [←map_natCast f,ZMod.natCast_zmod_val,map_sub,localEq,sub_self]
  rcases first_or_full hq div with left|right
  · exact Or.inl left
  · exact Or.inr ⟨right,(full_iff x y).mp right,accepts_true (by exact_mod_cast hp.one_lt)
      (by exact_mod_cast hq.one_lt) (Nat.cast_mul p q) label,recovers ap (Nat.cast_mul p q) label⟩

/-- The integer row at an actual hidden factor supplies exactly the label
hypothesis consumed by `recover_or_full`. -/
theorem true_label {p q : ℕ} (hp : p.Prime) {m j a b c t i x : ℤ} (mn : m≠0)
    (row : Encodes (p*q:ℕ) m j a b c t) (lane : (p:ℤ)=j+m*x)
    (eval : a*x^2+b*x+c=i*p) : total m j a b i=a*p+t*q := by
  have eq := (label_iff mn (by exact_mod_cast hp.ne_zero) row (Nat.cast_mul p q) lane).mp eval
  unfold total; linarith

/-- A whole-product equality on the true label. The power residues use the
verified binary ladder, with 37 and 21 exponent bits respectively. -/
theorem control_full : (100003:ℕ)*159979=15998379937 ∧ Encodes 15998379937 105 43 5 14 7255506 5 ∧
    (100003:ℤ)=43+105*952 ∧ 5*(952:ℤ)^2+14*952+7255506=118*100003 ∧
    giant 105 43 5 14 7255506=79991900730 ∧ (105:ℤ)^2*118=1300950 ∧
    (2:ZMod 15998379937)^(79991900730:ℕ)=464179658 ∧
    (2:ZMod 15998379937)^(1300950:ℕ)=464179658 ∧
    total 105 43 5 14 118=1299910 ∧ delta 15998379937 5 5 1299910=299880^2 ∧
    candidates 15998379937 5 5 1299910=(159979,100003) := by
  have d : delta 15998379937 5 5 1299910=299880*299880 := by norm_num [delta]
  have root : (delta 15998379937 5 5 1299910).sqrt=299880 := by rw [d,Int.sqrt_eq]; rfl
  refine ⟨by decide,by norm_num [Encodes],by decide,by decide,by norm_num [giant],by decide,
    by reduce_mod_char, by reduce_mod_char,by norm_num [total,intercept],by norm_num [delta],?_⟩
  simp [candidates,root]

/-- A wrong index can give equality of both powers while failing the square guard. -/
theorem control_false : (2:ZMod 221)^(688:ℕ)=120 ∧
    (2:ZMod 221)^(400:ℕ)=120 ∧ total 5 3 2 7 16=377 ∧
    delta 221 2 3 377=136825 ∧ ¬∃ d : ℤ, accepts 221 2 3 377 d := by
  refine ⟨by reduce_mod_char,by reduce_mod_char,by norm_num [total,intercept],by norm_num [delta],?_⟩
  rintro ⟨d,_,square,_⟩
  have root : Nat.sqrt 136825=369 := (Nat.eq_sqrt.mpr (by decide)).symm
  have h : (delta 221 2 3 377).sqrt=369 := by change (Nat.sqrt 136825:ℤ)=369; rw [root]; rfl
  rw [h] at square
  norm_num [delta] at square

end PrimeFactors.GlobalCollisionRecovery
