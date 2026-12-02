import PrimeFactors.DyadicJacobiPrefixDescent
import PrimeFactors.ReciprocalTraceHalving

/-! # Exact signed Jacobi increments near width-64 rational endpoints

For inputs equal to one modulo eight, reciprocity changes the large
denominator into the odd part of a bounded integer. -/
namespace PrimeFactors.CenteredJacobiIncrements

open Finset
open private PrimeFactors.DyadicJacobiPrefixDescent.symbol_power from PrimeFactors.DyadicJacobiPrefixDescent
open private PrimeFactors.ReciprocalTraceHalving.glue from PrimeFactors.ReciprocalTraceHalving

noncomputable def increment (N j : ℕ) (t : ℤ) := jacobiSym (((j*N/64:ℕ):ℤ)+t) N

def gap (N j : ℕ) (t : ℤ) : ℤ := 64*t-((j*N%64:ℕ):ℤ)

/-- On the positive integer line this symbol is exactly the change between
consecutive inclusive signed prefixes. -/
theorem prefix_step {N j x : ℕ} {t : ℤ} (site : ((x+1:ℕ):ℤ)=((j*N/64:ℕ):ℤ)+t) :
    JacobiEighthParity.characterSum N (x+1)-JacobiEighthParity.characterSum N x=increment N j t := by
  unfold JacobiEighthParity.characterSum increment
  rw [sum_Ioc_succ_top (Nat.zero_le x),←site]
  omega

noncomputable def oddPart (m : ℕ) := ordCompl[2] m

private theorem abs_symbol {N : ℕ} (one : N%8=1) (s : ℤ) :
    jacobiSym (s.natAbs:ℤ) N = jacobiSym s N := by
  rw [Int.natCast_natAbs]
  rcases le_total 0 s with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,jacobiSym.neg _ (Nat.odd_iff.mpr (by omega))]
    simp only [ZMod.χ₄_nat_one_mod_four (by omega : N%4=1),one_mul]

/-- The absolute gap works for every integer offset, including a negative
coordinate and an exact center. -/
theorem at_gap {N : ℕ} (one : N%8=1) (j : ℕ) (t : ℤ) :
    increment N j t=jacobiSym ((gap N j t).natAbs:ℤ) N := by
  let x : ℤ:=((j*N/64:ℕ):ℤ)+t
  have cast:=congrArg (Nat.cast : ℕ→ℤ) (Nat.mod_add_div (j*N) 64)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at cast
  have eq : gap N j t≡64*x [ZMOD (N:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨j,?_⟩
    dsimp only [gap,x]
    linarith only [cast,mul_comm (N:ℤ) j]
  have scale : jacobiSym (64:ℤ) N=1 := by
    simpa using PrimeFactors.DyadicJacobiPrefixDescent.symbol_power one 6 1
  change jacobiSym x N=_
  rw [abs_symbol one,jacobiSym.mod_left' eq,jacobiSym.mul_left,scale,one_mul]

private theorem at_oddPart {N m : ℕ} (one : N%8=1) (pos : m≠0) :
    jacobiSym m N=jacobiSym N (oddPart m) := by
  have odd : Odd (oddPart m):=Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two pos)
  calc jacobiSym m N=jacobiSym (((2^(m.factorization 2)*oddPart m):ℕ):ℤ) N :=
         congrArg (fun a : ℕ=>jacobiSym a N) (Nat.ordProj_mul_ordCompl_eq_self m 2).symm
       _ = jacobiSym (oddPart m) N := PrimeFactors.DyadicJacobiPrefixDescent.symbol_power one _ _
       _ = jacobiSym N (oddPart m) :=
         jacobiSym.quadratic_reciprocity_one_mod_four' odd (by omega)

/-- A signed increment needs one symbol whose denominator is the odd
part of the small gap. A zero gap gives zero whenever N exceeds one. -/
theorem evaluate {N : ℕ} (large : 1<N) (one : N%8=1) (j : ℕ) (t : ℤ) :
    let m:=(gap N j t).natAbs
    increment N j t=if m=0 then 0 else jacobiSym ((N%oddPart m:ℕ):ℤ) (oddPart m) := by
  dsimp only
  rw [at_gap one]
  split_ifs with zero
  · rw [zero,Nat.cast_zero,jacobiSym.zero_left large]
  · rw [at_oddPart one zero,jacobiSym.mod_left,Int.natCast_mod]

theorem gap_bound {N j R : ℕ} {t : ℤ} (within : t.natAbs≤R) :
    (gap N j t).natAbs ≤ 64*R+63 := by
  have small:=Nat.mod_lt (j*N) (by decide : 0<64)
  have both:=abs_le.mp (show |t|≤(R:ℤ) from by rw [←Int.natCast_natAbs]; exact_mod_cast within)
  rw [←Nat.cast_le (α:=ℤ),Int.natCast_natAbs,abs_le]
  dsimp only [gap]; push_cast
  omega

/-- All signed odd-prime symbols up to the largest gap, with zero allowed. -/
def LocalAgreement (N M R : ℕ) : Prop := ∀ p : ℕ, p.Prime → Odd p → p≤64*R+63 →
    jacobiSym N p=jacobiSym M p

private theorem equal_gap {N M j : ℕ} (same : N≡M [MOD 64]) (t : ℤ) :
    gap N j t=gap M j t := congrArg (fun k : ℕ=>(64:ℤ)*t-k) (show j*N%64=j*M%64 from same.mul_left j)

/-- Agreement at the odd primes controls all centered signed increments. -/
theorem of_local {N M R : ℕ} (hn : 1<N) (hm : 1<M) (oneN : N%8=1) (oneM : M%8=1)
    (same : N≡M [MOD 64]) (localEq : LocalAgreement N M R) (j : ℕ) (t : ℤ) (within : t.natAbs≤R) :
    increment N j t=increment M j t := by
  rw [at_gap oneN,at_gap oneM,←equal_gap (j:=j) same]
  let m:=(gap N j t).natAbs
  change jacobiSym m N=jacobiSym m M
  by_cases zero : m=0
  · rw [zero,Nat.cast_zero,jacobiSym.zero_left hn,jacobiSym.zero_left hm]
  rw [at_oddPart oneN zero,at_oddPart oneM zero]
  have nz : 0<oddPart m:=Nat.ordCompl_pos 2 zero
  letI : NeZero (oddPart m):=⟨nz.ne'⟩
  apply PrimeFactors.ReciprocalTraceHalving.glue
  intro p prime dvd
  have odd:=Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two zero)
  have po : Odd p:=Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr odd).of_dvd_right dvd)
  exact localEq p prime po ((Nat.le_of_dvd nz dvd).trans
    ((Nat.div_le_self m _).trans (gap_bound within)))

/-- A sufficient public modulus depending only on the radius, before choosing
the input or any grid position. -/
noncomputable def wheel (R : ℕ) := 64*∏ p ∈ (range (64*R+64)).filter (fun p=>p.Prime ∧ Odd p),p

theorem wheel_pos (R : ℕ) : 0<wheel R := by
  apply Nat.mul_pos (by decide : 0<64)
  apply prod_pos
  exact fun p hp=>(mem_filter.mp hp).2.1.pos

theorem periodic {N M R : ℕ} (hn : 1<N) (hm : 1<M) (oneN : N%8=1) (oneM : M%8=1)
    (same : N≡M [MOD wheel R]) (j : ℕ) (t : ℤ) (within : t.natAbs≤R) :
    increment N j t=increment M j t := by
  apply of_local hn hm oneN oneM (same.of_dvd (dvd_mul_right 64 _)) _ j t within
  intro p prime odd le
  have factor : p∣wheel R := (dvd_prod_of_mem id (mem_filter.mpr
    ⟨mem_range.mpr (by omega : p<64*R+64),prime,odd⟩)).trans (dvd_mul_left _ 64)
  exact jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr (same.of_dvd factor))

private theorem position {N m : ℕ} (one : N%8=1) (mo : Odd m) :
    ∃ j<64, Odd j ∧ j*N≡m [MOD 64] := by
  have cop : N.Coprime 64 := (Nat.odd_iff.mpr (by omega : N%2=1)).coprime_two_right.pow_right 6
  let v:=((N:ZMod 64)⁻¹).val
  have inv : N*v≡1 [MOD 64] :=
    (ZMod.natCast_eq_natCast_iff ..).mp (by simpa only [Nat.cast_mul,Nat.cast_one] using ZMod.mul_val_inv cop)
  let j:=(m*v)%64
  have hit : j*N≡m [MOD 64] := calc
    j*N ≡ m*v*N [MOD 64] := (Nat.mod_modEq _ 64).mul_right N
    _ = m*(N*v) := by ring
    _ ≡ m*1 [MOD 64] := inv.mul_left m
    _ = m := mul_one m
  have parity := hit.of_dvd (by decide : 2∣64)
  have both:=Nat.odd_mul.mp (Nat.odd_iff.mpr (Eq.trans parity (Nat.odd_iff.mp mo)))
  exact ⟨j,Nat.mod_lt _ (by decide),both.1,hit⟩

private theorem read_odd {N m j : ℕ} (one : N%8=1) (odd : Odd m) (hit : j*N≡m [MOD 64]) :
    increment N j (-(m/64:ℕ):ℤ)=jacobiSym N m := by
  have q:=congrArg (Nat.cast : ℕ→ℤ) (Nat.mod_add_div m 64)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at q
  have delta : gap N j (-(m/64:ℕ):ℤ)=-(m:ℤ) := by
    unfold gap; rw [show j*N%64=m%64 from hit]; omega
  rw [at_gap one,delta,Int.natAbs_neg,Int.natAbs_natCast]
  exact jacobiSym.quadratic_reciprocity_one_mod_four' odd (by omega)

/-- Knowing this subset of actual centers already recovers all the local prime
symbols. For prime p, use the negative gap -p and the offset -⌊p/64⌋. -/
theorem local_iff {N M R : ℕ} (hn : 1<N) (hm : 1<M) (oneN : N%8=1) (oneM : M%8=1)
    (same : N≡M [MOD 64]) :
    LocalAgreement N M R ↔ ∀ j<64, Odd j → ∀ t : ℤ, t.natAbs≤R →
      increment N j t=increment M j t := by
  constructor
  · intro loc j _ _ t inside
    exact of_local hn hm oneN oneM same loc j t inside
  · intro equal p prime odd le
    obtain ⟨j,small,jo,hit⟩:=position oneN odd
    have other:=(same.mul_left j).symm.trans hit
    have bound : (-(p/64:ℕ):ℤ).natAbs≤R := by simp only [Int.natAbs_neg,Int.natAbs_natCast]; omega
    exact (read_odd oneN odd hit).symm.trans ((equal j small jo _ bound).trans (read_odd oneM odd other))

private theorem prime_zero {p n : ℕ} (prime : p.Prime) : jacobiSym n p=0 ↔ p∣n := by
  rw [jacobiSym.eq_zero_iff,Int.gcd_natCast_natCast]
  change p≠0 ∧ ¬n.Coprime p ↔ p∣n
  rw [Nat.coprime_comm,prime.coprime_iff_not_dvd]
  simp [prime.ne_zero]

/-- Among moduli that retain the public remainder modulo 64, the wheel is
minimal under divisibility as a period valid for every N>1 equal to 1 mod 8.
The necessity proof uses inputs with a small prime divisor. -/
theorem wheel_minimal {T R : ℕ} (base : 64∣T)
    (period : ∀ N M : ℕ, 1<N → 1<M → N%8=1 → M%8=1 → N≡M [MOD T] →
      ∀ j<64, Odd j → ∀ t : ℤ,t.natAbs≤R → increment N j t=increment M j t) : wheel R∣T := by
  by_cases zero : T=0
  · rw [zero]; exact dvd_zero _
  let P:=(range (64*R+64)).filter (fun p=>p.Prime ∧ Odd p)
  have covers (p : ℕ) (member : p∈P) : p∣T := by
    obtain ⟨bound,prime,odd⟩:=mem_filter.mp member
    have low:=mem_range.mp bound
    let N:=p*p
    have large : 1<N := prime.one_lt.trans_le (Nat.le_mul_of_pos_right _ prime.pos)
    have one : N%8=1 := by
      have tab : ∀ i : Fin 8,i.val%2=1 → (i.val*i.val)%8=1 := by decide
      exact (Nat.mul_mod p p 8).trans (tab ⟨_,Nat.mod_lt _ (by decide)⟩
        ((Nat.mod_mod_of_dvd p (by decide : 2∣8)).trans (Nat.odd_iff.mp odd)))
    have eq : N≡N+T [MOD T] := Nat.add_modEq_right.symm
    have next : (N+T)%8=1 := Eq.trans (eq.symm.of_dvd ((by decide : 8∣64).trans base)) one
    have big : 1<N+T:=by omega
    have loc:=(local_iff large big one next (eq.of_dvd base)).mpr (period N (N+T) large big one next eq)
    have same:=loc p prime odd (by omega)
    have divides : p∣N:=dvd_mul_right p p
    have nextZero:=(prime_zero prime).mpr divides
    have both : p∣N+T:=(prime_zero prime).mp (same.symm.trans nextZero)
    exact (Nat.dvd_add_right divides).mp both
  have within : P⊆T.primeFactors := fun p hp=>Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2.1,covers p hp,zero⟩
  have part := (Finset.prod_dvd_prod_of_subset P T.primeFactors id within).trans (Nat.prod_primeFactors_dvd T)
  have cop : Nat.Coprime 64 (∏ p∈P,p) :=
    Nat.coprime_prod_right_iff.mpr fun p hp=>(Nat.coprime_two_left.mpr (mem_filter.mp hp).2.2).pow_left 6
  exact cop.mul_dvd_of_dvd_of_dvd base part

private theorem control_symbols : LocalAgreement 1648730393 1541708057 1 := by
  intro p prime odd bound
  change p≤127 at bound
  interval_cases p <;> first | solve | norm_num at prime | norm_num at odd | norm_num

/-- Two 31-bit semiprimes of the same public byte have the same integer
increments at every grid center and each of the offsets -1, 0 and 1. -/
theorem control :
    36571*45083=1648730393 ∧ 37441*41177=1541708057 ∧
    Nat.Prime 36571 ∧ Nat.Prime 45083 ∧ Nat.Prime 37441 ∧ Nat.Prime 41177 ∧
    1648730393%256=25 ∧ 1541708057%256=25 ∧ (36571+45083)%8=6 ∧ (37441+41177)%8=2 ∧
    (∀ j : ℕ, ∀ t : ℤ, t.natAbs≤1 → increment 1648730393 j t=increment 1541708057 j t) ∧
    increment 1648730393 19 0 = -1 ∧ increment 1648730393 19 1=1 := by
  refine ⟨by decide,by decide,by norm_num,by norm_num,by norm_num,by norm_num,
    by decide,by decide,by decide,by decide,?_,?_,?_⟩
  · exact of_local (by decide) (by decide) (by decide) (by decide) (by decide) control_symbols
  all_goals norm_num [increment]

end PrimeFactors.CenteredJacobiIncrements
