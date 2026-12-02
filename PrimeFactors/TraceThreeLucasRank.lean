import PrimeFactors.CyclotomicPascal
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-! Local order criterion for the ordinary fixed-parameter Lucas congruence
with trace 3, norm 1 and discriminant 5. -/
namespace PrimeFactors.TraceThreeLucasRank

open CyclotomicPascal

/-- Absolute value of the integral Lucas term. All positive-index terms are positive. -/
def term (n : ℕ) := (lucasU 3 1 n).natAbs

/-- The order bound at a prime and test index at a composite are both
expressed using the public Jacobi symbol. -/
def index (n : ℕ) := if jacobiSym 5 n=1 then n-1 else n+1

private theorem growth (n : ℕ) :
    0≤lucasU 3 1 n ∧ lucasU 3 1 n<lucasU 3 1 (n+1) ∧ lucasU 3 1 (n+1)≤4^n := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    obtain ⟨nonneg,lt,hi⟩ := ih
    change 0≤lucasU 3 1 (n+1) ∧ lucasU 3 1 (n+1)<3*lucasU 3 1 (n+1)-1*lucasU 3 1 n ∧
      3*lucasU 3 1 (n+1)-1*lucasU 3 1 n≤4^(n+1)
    rw [pow_succ]
    omega

theorem term_size {j : ℕ} (jp : 0<j) : 0<term j ∧ term j<2^(2*j) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jp.ne'
  obtain ⟨pos,lt,hi⟩ := growth n
  have large : 0<lucasU 3 1 (n+1) := pos.trans_lt lt
  have small : lucasU 3 1 (n+1) < (2:ℤ)^(2*(n+1)) := by
    rw [pow_mul,show (2:ℤ)^2=4 by decide,pow_succ]
    have := pow_pos (by decide : (0:ℤ)<4) n
    omega
  have h : ((term (n+1):ℕ):ℤ)=lucasU 3 1 (n+1) := by
    rw [term,Int.natCast_natAbs,abs_of_pos large]
  constructor
  · exact_mod_cast h.symm ▸ large
  · exact_mod_cast h.symm ▸ small

private theorem symbol_cases {p : ℕ} [Fact p.Prime] (big : 5<p) :
    jacobiSym 5 p=1 ∨ jacobiSym 5 p= -1 := by
  rw [←jacobiSym.legendreSym.to_jacobiSym]
  apply legendreSym.eq_one_or_neg_one
  norm_cast
  exact fun h => (Nat.not_dvd_of_pos_of_lt (by decide : 0<5) big) ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h)

/-- The ratio of the two eigenvalues has an order dividing p − (5/p).
All Lucas-zero indices modulo p are exactly its multiples. -/
theorem local_rank {p : ℕ} (pp : p.Prime) (big : 5<p) :
    ∃ r : ℕ, r∣index p ∧ ∀ j, p∣term j ↔ r∣j := by
  letI : Fact p.Prime := ⟨pp⟩
  let K := AlgebraicClosure (ZMod p)
  let f := algebraMap (ZMod p) K
  have lift (z : ℕ) : (z:K)^p=z := by
    simpa only [map_pow,map_natCast] using congrArg f (ZMod.pow_card (z:ZMod p))
  have nz (z : ℕ) (zp : 0<z) (lt : z<p) : (z:K)≠0 := by
    have hz : (z:ZMod p)≠0 := fun h => Nat.not_dvd_of_pos_of_lt zp lt ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h)
    simpa only [map_natCast] using ((map_ne_zero f).mpr hz)
  have tw : (2:K)≠0 := nz 2 (by decide) (by omega)
  have fv : (5:K)≠0 := nz 5 (by decide) big
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (5:K) (by decide : 0<2)
  have sn : s≠0 := by rintro rfl; exact fv (by simpa using hs.symm)
  let u := (3+s)/2
  let v := (3-s)/2
  have tr : (3:K)=u+v := by dsimp [u,v]; field_simp; ring
  have nm : u*v=1 := by dsimp [u,v]; field_simp; linear_combination -hs
  have un : u≠0 := by intro h; simp [h] at nm
  have vn : v≠0 := by intro h; simp [h] at nm
  have uv : u-v≠0 := by
    have eq : u-v=s := by dsimp [u,v]; field_simp; ring
    rwa [eq]
  let w := u/v
  have criterion (j : ℕ) : p∣term j ↔ orderOf w∣j := by
    have h := lucasU_identity (v:=u) (w:=v) (t:=3) (s:=1) (by simpa using tr) (by simpa using nm.symm) j
    have base : p∣term j ↔ ((lucasU 3 1 j:ℤ):ZMod p)=0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd,←Int.natAbs_dvd_natAbs]
      rfl
    have liftZero : ((lucasU 3 1 j:ℤ):ZMod p)=0 ↔ ((lucasU 3 1 j:ℤ):K)=0 := by
      simpa only [map_intCast,map_zero] using (f.injective.eq_iff (a:=((lucasU 3 1 j:ℤ):ZMod p)) (b:=0)).symm
    rw [base,liftZero,orderOf_dvd_iff_pow_eq_one]
    change _ ↔ (u/v)^j=1
    rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ vn),show (u^j=v^j) ↔ u^j-v^j=0 from sub_eq_zero.symm,←h,mul_eq_zero,or_iff_right uv]
  refine ⟨orderOf w,?_,criterion⟩
  apply orderOf_dvd_iff_pow_eq_one.mpr
  have fr (x : K) : ((3+x)/2)^p=(3+x^p)/2 := by rw [div_pow,add_pow_char, ←Nat.cast_ofNat (R:=K) (n:=3),lift, ←Nat.cast_ofNat (R:=K) (n:=2),lift]
  have fr' (x : K) : ((3-x)/2)^p=(3-x^p)/2 := by rw [div_pow,sub_pow_char, ←Nat.cast_ofNat (R:=K) (n:=3),lift, ←Nat.cast_ofNat (R:=K) (n:=2),lift]
  have eo := @legendreSym.eq_pow p ⟨pp⟩ 5
  rw [jacobiSym.legendreSym.to_jacobiSym] at eo
  have val : (5:K)^(p/2)=((jacobiSym 5 p:ℤ):K) := by
    simpa only [map_intCast,map_pow,Int.cast_ofNat,map_ofNat] using congrArg f eo.symm
  have odd := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  have sp : s^p=((jacobiSym 5 p:ℤ):K)*s := by
    calc
      s^p = s^(2*(p/2)+1) := by congr 1; omega
      _ = _ := by rw [pow_succ,pow_mul,hs,val]
  rcases symbol_cases big with pos | neg
  · rw [index,if_pos pos]
    have wp : w^p=w := by
      dsimp [w,u,v]
      rw [div_pow,fr,fr',sp,pos,Int.cast_one,one_mul]
    apply mul_right_cancel₀ (div_ne_zero un vn)
    change w^(p-1)*w=1*w
    rw [←pow_succ,show p-1+1=p by omega,wp,one_mul]
  · rw [index,if_neg (by omega)]
    have wp : w^p=v/u := by
      change (u/v)^p=_
      rw [div_pow]
      change ((3+s)/2)^p / ((3-s)/2)^p = _
      have negValue : ((-1:ℤ):K)*s = -s := by
        rw [Int.cast_neg,Int.cast_one,neg_one_mul]
      rw [fr,fr',sp,neg,negValue,sub_neg_eq_add]
      simp only [u,v,sub_eq_add_neg]
    rw [pow_succ,wp]
    change v/u*(u/v)=1
    field_simp

private theorem index_cast {n : ℕ} (np : 0<n) (cs : jacobiSym 5 n=1 ∨ jacobiSym 5 n= -1) :
    (index n : ℤ)=n-jacobiSym 5 n := by
  rcases cs with h|h
  · rw [index,if_pos h,h, Nat.cast_sub np,Nat.cast_one]
  · rw [index,if_neg (by omega),h,Nat.cast_add_one]; ring

/-- An order dividing the index of the product and of the first prime also
divides the index of its partner. This holds with either Frobenius sign. -/
theorem transfer {p q r : ℕ} (pp : p.Prime) (qp : q.Prime) (pb : 5<p) (qb : 5<q)
    (rp : r∣index p) (rn : r∣index (p*q)) : r∣index q := by
  letI : Fact p.Prime := ⟨pp⟩
  letI : Fact q.Prime := ⟨qp⟩
  have ps := symbol_cases pb
  have qs := symbol_cases qb
  have mul := jacobiSym.mul_right' 5 pp.ne_zero qp.ne_zero
  have ns : jacobiSym 5 (p*q)=1 ∨ jacobiSym 5 (p*q)= -1 := by
    rcases ps with h|h <;> rcases qs with f|f <;> simp [mul,h,f]
  rw [←Int.natCast_dvd_natCast,index_cast pp.pos ps] at rp
  rw [←Int.natCast_dvd_natCast,index_cast (Nat.mul_pos pp.pos qp.pos) ns,mul,Nat.cast_mul] at rn
  rw [←Int.natCast_dvd_natCast,index_cast qp.pos qs]
  have z := dvd_sub rn (dvd_mul_of_dvd_right rp (q:ℤ))
  rcases ps with h|h
  · rw [h] at z
    convert z using 1
    ring
  · rw [h] at z
    apply Int.dvd_neg.mp
    convert z using 1
    ring

/-- At every semiprime Lucas pass both local ranks divide the same gcd.
The product therefore divides the much shorter Lucas term with that index. -/
theorem common_term {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (pb : 5<p) (qb : 5<q) (hit : p*q ∣ term (index (p*q))) :
    p*q ∣ term ((index p).gcd (index q)) := by
  have one {a b : ℕ} (ap : a.Prime) (bp : b.Prime) (al : 5<a) (bl : 5<b)
      (test : a∣term (index (a*b))) : a∣term ((index a).gcd (index b)) := by
    obtain ⟨r,ra,h⟩ := local_rank ap al
    exact (h _).mpr (Nat.dvd_gcd ra (transfer ap bp al bl ra ((h _).mp test)))
  apply ((Nat.coprime_primes pp qp).mpr ne).mul_dvd_of_dvd_of_dvd
  · exact one pp qp pb qb ((dvd_mul_right ..).trans hit)
  · rw [Nat.gcd_comm]
    apply one qp pp qb pb
    rw [Nat.mul_comm q p]
    exact (dvd_mul_left ..).trans hit

/-- The common signed predecessor gcd divides the test index computed from
the product. -/
theorem common_dvd_index {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (pb : 5<p) (qb : 5<q) :
    (index p).gcd (index q) ∣ index (p*q) := by
  letI : Fact p.Prime := ⟨pp⟩
  letI : Fact q.Prime := ⟨qp⟩
  let d := (index p).gcd (index q)
  have dp : d∣index p := Nat.gcd_dvd_left ..
  have dq : d∣index q := Nat.gcd_dvd_right ..
  have ps := symbol_cases pb
  have qs := symbol_cases qb
  have mul := jacobiSym.mul_right' 5 pp.ne_zero qp.ne_zero
  have ns : jacobiSym 5 (p*q)=1 ∨ jacobiSym 5 (p*q)= -1 := by
    rcases ps with h|h <;> rcases qs with f|f <;> simp [mul,h,f]
  rw [←Int.natCast_dvd_natCast,index_cast pp.pos ps] at dp
  rw [←Int.natCast_dvd_natCast,index_cast qp.pos qs] at dq
  rw [←Int.natCast_dvd_natCast,index_cast (Nat.mul_pos pp.pos qp.pos) ns,mul,Nat.cast_mul]
  have z := dvd_add (dvd_mul_of_dvd_right dp (q:ℤ)) (dvd_mul_of_dvd_right dq (jacobiSym 5 p))
  convert z using 1
  ring

/-- The factor-aware shorter-term condition describes exactly the ordinary
Lucas passes for a product of two distinct primes above five. -/
theorem common_iff {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (pb : 5<p) (qb : 5<q) :
    p*q ∣ term (index (p*q)) ↔ p*q ∣ term ((index p).gcd (index q)) := by
  refine ⟨common_term pp qp ne pb qb,fun hit => ?_⟩
  have dm := common_dvd_index pp qp pb qb
  have lift {v : ℕ} (vp : v.Prime) (vl : 5<v) (dv : v∣p*q) : v∣term (index (p*q)) := by
    obtain ⟨r,_,rank⟩ := local_rank vp vl
    exact (rank _).mpr (((rank _).mp (dv.trans hit)).trans dm)
  exact ((Nat.coprime_primes pp qp).mpr ne).mul_dvd_of_dvd_of_dvd
    (lift pp pb (dvd_mul_right ..)) (lift qp qb (dvd_mul_left ..))

end PrimeFactors.TraceThreeLucasRank
