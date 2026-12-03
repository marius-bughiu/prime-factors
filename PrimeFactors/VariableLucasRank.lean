import PrimeFactors.CyclotomicPascal
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.NormNum.LegendreSymbol

/-! # The common Lucas index for arbitrary integral trace and norm

For an odd prime away from Q and D=P²−4Q, the quotient of the two
distinct nonzero characteristic roots has an order dividing p−(D/p).
The scalar Lucas divisibility test at pq is equivalent to divisibility of
the term at the gcd of these two local bounds. -/
namespace PrimeFactors.VariableLucasRank

open CyclotomicPascal

def discriminant (P Q : ℤ) := P^2-4*Q

/-- Absolute value of the integral Lucas sequence with U₀=0 and U₁=1. -/
def term (P Q : ℤ) (j : ℕ) := (lucasU P Q j).natAbs

/-- At denominators coprime to D this is n−(D/n). -/
def index (D : ℤ) (n : ℕ) := if jacobiSym D n=1 then n-1 else n+1

theorem term_dvd_iff (P Q : ℤ) (p j : ℕ) : p∣term P Q j ↔ (p:ℤ)∣lucasU P Q j := by
  rw [←Int.natAbs_dvd_natAbs]; rfl

theorem symbol_cases {D : ℤ} {p : ℕ} [Fact p.Prime] (nd : (D:ZMod p)≠0) :
    jacobiSym D p=1 ∨ jacobiSym D p= -1 := by
  rw [←jacobiSym.legendreSym.to_jacobiSym]
  exact legendreSym.eq_one_or_neg_one p nd

/-- Every zero index modulo p is a multiple of the order of the quotient
of the roots, and that order divides the local signed index. -/
theorem local_rank (P Q : ℤ) {p : ℕ} (pp : p.Prime) (po : 2<p)
    (pn : (Q:ZMod p)≠0) (pd : (discriminant P Q:ZMod p)≠0) :
    ∃ r : ℕ, r∣index (discriminant P Q) p ∧ ∀ j, p∣term P Q j ↔ r∣j := by
  letI : Fact p.Prime:=⟨pp⟩
  let K := AlgebraicClosure (ZMod p)
  let f := algebraMap (ZMod p) K
  let D := discriminant P Q
  have lift (z : ℤ) : (z:K)^p=z := by
    simpa only [map_pow,map_intCast] using congrArg f (ZMod.pow_card (z:ZMod p))
  have lift_nz (z : ℤ) (nz : (z:ZMod p)≠0) : (z:K)≠0 := by
    simpa only [map_intCast] using (map_ne_zero f).mpr nz
  have tw : (2:K)≠0 := by
    have nz : (2:ZMod p)≠0 := by
      intro z; exact Nat.not_dvd_of_pos_of_lt (by decide : 0<2) po ((ZMod.natCast_zmod_eq_zero_iff_dvd 2 p).mp z)
    simpa only [map_ofNat] using (map_ne_zero f).mpr nz
  have lift_two : (2:K)^p=2 := by simpa only [Int.cast_ofNat] using lift 2
  obtain ⟨s,hs⟩:=IsAlgClosed.exists_pow_nat_eq (D:K) (by decide : 0<2)
  have dn : (D:K)≠0:=lift_nz D pd
  have sn : s≠0:=by rintro rfl; exact dn (by simpa using hs.symm)
  let u := ((P:K)+s)/2
  let v := ((P:K)-s)/2
  have tr : (P:K)=u+v := by dsimp [u,v];field_simp;ring
  have nm : u*v=(Q:K) := by
    have sq : s^2=(P:K)^2-4*(Q:K) := by simpa only [D,discriminant,Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat] using hs
    dsimp [u,v];field_simp;linear_combination -sq
  have nz := mul_ne_zero_iff.mp (nm ▸ lift_nz Q pn : u*v≠0)
  have uv : u-v≠0 := by
    have eq : u-v=s := by dsimp [u,v];field_simp;ring
    rwa [eq]
  let w := u/v
  have criterion (j : ℕ) : p∣term P Q j ↔ orderOf w∣j := by
    have h := lucasU_identity u v tr nm.symm j
    have liftZero : ((lucasU P Q j:ℤ):ZMod p)=0 ↔ ((lucasU P Q j:ℤ):K)=0 := by
      simpa only [map_intCast,map_zero] using (f.injective.eq_iff (a:=((lucasU P Q j:ℤ):ZMod p)) (b:=0)).symm
    rw [term_dvd_iff,←ZMod.intCast_zmod_eq_zero_iff_dvd,liftZero,orderOf_dvd_iff_pow_eq_one]
    change _ ↔ (u/v)^j=1
    rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ nz.2),show (u^j=v^j) ↔ u^j-v^j=0 from sub_eq_zero.symm,←h,mul_eq_zero,or_iff_right uv]
  refine ⟨orderOf w,?_,criterion⟩
  apply orderOf_dvd_iff_pow_eq_one.mpr
  have fr (x : K) : (((P:K)+x)/2)^p=((P:K)+x^p)/2 := by rw [div_pow,add_pow_char,lift,lift_two]
  have fr' (x : K) : (((P:K)-x)/2)^p=((P:K)-x^p)/2 := by rw [div_pow,sub_pow_char,lift,lift_two]
  have eo := @legendreSym.eq_pow p ⟨pp⟩ D
  rw [jacobiSym.legendreSym.to_jacobiSym] at eo
  have val : (D:K)^(p/2)=((jacobiSym D p:ℤ):K) := by
    simpa only [map_intCast,map_pow] using congrArg f eo.symm
  have odd := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  have sp : s^p=((jacobiSym D p:ℤ):K)*s := by
    calc s^p = s^(2*(p/2)+1) := by congr 1;omega
         _ = _ := by rw [pow_succ,pow_mul,hs,val]
  rcases symbol_cases (D:=D) pd with pos|neg
  · rw [index,if_pos pos]
    have wp : w^p=w := by dsimp only [w,u,v];rw [div_pow,fr,fr',sp,pos,Int.cast_one,one_mul]
    apply mul_right_cancel₀ (div_ne_zero nz.1 nz.2)
    change w^(p-1)*w=1*w
    rw [←pow_succ,show p-1+1=p by omega,wp,one_mul]
  · rw [index,if_neg (by change jacobiSym D p≠1;omega)]
    have wp : w^p=v/u := by
      change (u/v)^p=_
      rw [div_pow]
      change (((P:K)+s)/2)^p / (((P:K)-s)/2)^p = _
      rw [fr,fr',sp,neg,Int.cast_neg,Int.cast_one,neg_one_mul,sub_neg_eq_add]
      simp only [u,v,sub_eq_add_neg]
    rw [pow_succ,wp]
    change v/u*(u/v)=1
    field_simp [nz.1,nz.2]

theorem index_cast {D : ℤ} {n : ℕ} (np : 0<n) (cs : jacobiSym D n=1 ∨ jacobiSym D n= -1) :
    (index D n : ℤ)=n-jacobiSym D n := by
  rcases cs with h|h
  · rw [index,if_pos h,h,Nat.cast_sub np,Nat.cast_one]
  · rw [index,if_neg (by omega),h,Nat.cast_add_one]; ring

private theorem product_symbol {D : ℤ} {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (ps : jacobiSym D p=1 ∨ jacobiSym D p= -1) (qs : jacobiSym D q=1 ∨ jacobiSym D q= -1) :
    jacobiSym D (p*q)=1 ∨ jacobiSym D (p*q)= -1 := by
  rw [jacobiSym.mul_right' D pp.ne_zero qp.ne_zero]
  rcases ps with h|h <;> rcases qs with f|f <;> simp [h,f]

/-- Every divisor common to the product index and the first signed prime
index also divides the second signed prime index. -/
theorem transfer (D : ℤ) {p q r : ℕ} (pp : p.Prime) (qp : q.Prime)
    (pd : (D:ZMod p)≠0) (qd : (D:ZMod q)≠0)
    (rp : r∣index D p) (rn : r∣index D (p*q)) : r∣index D q := by
  letI : Fact p.Prime:=⟨pp⟩
  letI : Fact q.Prime:=⟨qp⟩
  have ps:=symbol_cases pd
  have qs:=symbol_cases qd
  have ns:=product_symbol pp qp ps qs
  rw [←Int.natCast_dvd_natCast,index_cast pp.pos ps] at rp
  rw [←Int.natCast_dvd_natCast,index_cast (Nat.mul_pos pp.pos qp.pos) ns,jacobiSym.mul_right' D pp.ne_zero qp.ne_zero,Nat.cast_mul] at rn
  rw [←Int.natCast_dvd_natCast,index_cast qp.pos qs]
  have z:=dvd_sub rn (dvd_mul_of_dvd_right rp (q:ℤ))
  rcases ps with h|h
  · rw [h] at z; convert z using 1; ring
  · rw [h] at z; apply Int.dvd_neg.mp; convert z using 1; ring

/-- Both local ranks of any passing semiprime divide the same gcd. -/
theorem common_term (P Q : ℤ) {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : 2<p) (qo : 2<q) (pn : (Q:ZMod p)≠0) (qn : (Q:ZMod q)≠0)
    (pd : (discriminant P Q:ZMod p)≠0) (qd : (discriminant P Q:ZMod q)≠0)
    (hit : p*q∣term P Q (index (discriminant P Q) (p*q))) :
    p*q∣term P Q ((index (discriminant P Q) p).gcd (index (discriminant P Q) q)) := by
  let D:=discriminant P Q
  have one {s t : ℕ} (sp : s.Prime) (tp : t.Prime) (sl : 2<s) (sn : (Q:ZMod s)≠0)
      (sd : (D:ZMod s)≠0) (td : (D:ZMod t)≠0) (test : s∣term P Q (index D (s*t))) :
      s∣term P Q ((index D s).gcd (index D t)) := by
    obtain ⟨r,ra,h⟩ := local_rank P Q sp sl sn sd
    exact (h _).mpr (Nat.dvd_gcd ra (transfer D sp tp sd td ra ((h _).mp test)))
  apply ((Nat.coprime_primes pp qp).mpr ne).mul_dvd_of_dvd_of_dvd
  · exact one pp qp po pn pd qd ((dvd_mul_right ..).trans hit)
  · rw [Nat.gcd_comm]
    apply one qp pp qo qn qd pd
    rw [Nat.mul_comm q p]
    exact (dvd_mul_left ..).trans hit

/-- The factor-aware signed gcd divides the test index computed from the product. -/
theorem common_dvd_index (D : ℤ) {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (pd : (D:ZMod p)≠0) (qd : (D:ZMod q)≠0) : (index D p).gcd (index D q)∣index D (p*q) := by
  letI : Fact p.Prime:=⟨pp⟩
  letI : Fact q.Prime:=⟨qp⟩
  let g:=(index D p).gcd (index D q)
  have dp : g∣index D p:=Nat.gcd_dvd_left ..
  have dq : g∣index D q:=Nat.gcd_dvd_right ..
  have ps:=symbol_cases pd
  have qs:=symbol_cases qd
  have ns:=product_symbol pp qp ps qs
  rw [←Int.natCast_dvd_natCast,index_cast pp.pos ps] at dp
  rw [←Int.natCast_dvd_natCast,index_cast qp.pos qs] at dq
  rw [←Int.natCast_dvd_natCast,index_cast (Nat.mul_pos pp.pos qp.pos) ns,jacobiSym.mul_right' D pp.ne_zero qp.ne_zero,Nat.cast_mul]
  have z:=dvd_add (dvd_mul_of_dvd_right dp (q:ℤ)) (dvd_mul_of_dvd_right dq (jacobiSym D p))
  convert z using 1; ring

/-- The reduced-index criterion is necessary and sufficient for an ordinary
scalar Lucas pass, including if either Lucas term is zero as an integer. -/
theorem common_iff (P Q : ℤ) {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : 2<p) (qo : 2<q) (pn : (Q:ZMod p)≠0) (qn : (Q:ZMod q)≠0)
    (pd : (discriminant P Q:ZMod p)≠0) (qd : (discriminant P Q:ZMod q)≠0) :
    p*q∣term P Q (index (discriminant P Q) (p*q)) ↔
      p*q∣term P Q ((index (discriminant P Q) p).gcd (index (discriminant P Q) q)) := by
  refine ⟨common_term P Q pp qp ne po qo pn qn pd qd,fun hit=>?_⟩
  have dm:=common_dvd_index _ pp qp pd qd
  have lift {v : ℕ} (vp : v.Prime) (vo : 2<v) (vn : (Q:ZMod v)≠0) (vd : (discriminant P Q:ZMod v)≠0)
      (dv : v∣p*q) : v∣term P Q (index (discriminant P Q) (p*q)) := by
    obtain ⟨r,_,rank⟩:=local_rank P Q vp vo vn vd
    exact (rank _).mpr (((rank _).mp (dv.trans hit)).trans dm)
  exact ((Nat.coprime_primes pp qp).mpr ne).mul_dvd_of_dvd_of_dvd
    (lift pp po pn pd (dvd_mul_right ..)) (lift qp qo qn qd (dvd_mul_left ..))

/-- A negative norm and opposite Frobenius signs give a negative common term. -/
theorem negative_norm_control : discriminant (-3) (-2)=17 ∧ index 17 39=40 ∧
    (index 17 3).gcd (index 17 13)=4 ∧ lucasU (-3) (-2) 4= -39 ∧ 39∣term (-3) (-2) 40 := by
  have full : index 17 39=40 := by norm_num [index]
  have low : (index 17 3).gcd (index 17 13)=4 := by norm_num [index]
  refine ⟨by decide,full,low,by decide,?_⟩
  have eq:=common_iff (-3) (-2) (p:=3) (q:=13) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change 39∣term (-3) (-2) (index 17 39) ↔ 39∣term (-3) (-2) ((index 17 3).gcd (index 17 13)) at eq
  rw [full,low] at eq
  exact eq.mpr (by decide)

/-- A negative discriminant also allows opposite signs and a positive common term. -/
theorem negative_discriminant_control : discriminant (-3) 7= -19 ∧ index (-19) 15=16 ∧
    (index (-19) 3).gcd (index (-19) 5)=4 ∧ lucasU (-3) 7 4=15 ∧ 15∣term (-3) 7 16 := by
  have full : index (-19) 15=16 := by norm_num [index]
  have low : (index (-19) 3).gcd (index (-19) 5)=4 := by norm_num [index]
  refine ⟨by decide,full,low,by decide,?_⟩
  have eq:=common_iff (-3) 7 (p:=3) (q:=5) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change 15∣term (-3) 7 (index (-19) 15) ↔ 15∣term (-3) 7 ((index (-19) 3).gcd (index (-19) 5)) at eq
  rw [full,low] at eq
  exact eq.mpr (by decide)

end PrimeFactors.VariableLucasRank
