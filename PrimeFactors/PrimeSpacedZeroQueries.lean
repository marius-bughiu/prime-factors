import PrimeFactors.SparseZeroQueryLimit
import PrimeFactors.FractionalNonunitPrefix
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! # Exact individual-query limits for two or three prime-spaced holes -/

namespace PrimeFactors.PrimeSpacedZeroQueries
open Finset SparseZeroQueryLimit
open scoped Classical

variable {I : Type*}

noncomputable def multiples (H p : ℕ) := (Ioc 0 H).filter (fun x=>p∣x)

/-- Return the possible prime label of this site, if any. Subsequent lemmas
show that the label is unique given the spacing conditions. -/
noncomputable def label (H : ℕ) (p : I→ℕ) (x : ℕ) : Option I :=
  if h : ∃i,x∈multiples H (p i) then some h.choose else none

private theorem unique_site {H x : ℕ} (p : I→ℕ) (prime : ∀i,(p i).Prime)
    (inj : Function.Injective p) (spacing : ∀i j,i≠j → H<p i*p j) {i j : I}
    (hi : x∈multiples H (p i)) (hj : x∈multiples H (p j)) : i=j := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨inc,divI⟩:=mem_filter.mp hi
  have cop:=(Nat.coprime_primes (prime i) (prime j)).mpr (inj.ne ne)
  have size:=Nat.le_of_dvd (mem_Ioc.mp inc).1 (cop.mul_dvd_of_dvd_of_dvd divI (mem_filter.mp hj).2)
  exact (not_le_of_gt (spacing i j ne)) (size.trans (mem_Ioc.mp inc).2)

theorem label_iff {H x : ℕ} (p : I→ℕ) (prime : ∀i,(p i).Prime)
    (inj : Function.Injective p) (spacing : ∀i j,i≠j → H<p i*p j) (i : I) :
    label H p x=some i ↔ x∈multiples H (p i) := by
  unfold label
  split_ifs with h
  · rw [Option.some.injEq]
    exact ⟨fun eq=>eq ▸ h.choose_spec,fun hit=>unique_site p prime inj spacing h.choose_spec hit⟩
  · simp only [reduceCtorEq,false_iff]
    exact fun h'=>h ⟨i,h'⟩

/-- Bands of smaller and larger hidden primes give, respectively, three
and two actual multiples in the interval (0,H]. -/
noncomputable def Bands {K : ℕ} (H : ℕ) (p : Bool×ZMod K→ℕ) : Prop :=
  ∀i, if i.1 then H<4*p i ∧ 3*p i≤H else H<3*p i ∧ 2*p i≤H

private theorem from_bands {K H : ℕ} (p : Bool×ZMod K→ℕ) (bands : Bands H p)
    (big : 16≤H) : (∀i j,i≠j → H<p i*p j) ∧ (∀i,p i≤H) ∧
      ∀i,(multiples H (p i)).card=if i.1 then 3 else 2 := by
  have small (i : Bool×ZMod K) : H<4*p i ∧ 2*p i≤H := by
    have h:=bands i
    split_ifs at h <;> omega
  refine ⟨fun i j _=>(small i).1.trans_le ?_,fun i=>by have := (small i).2; omega,?_⟩
  · have pq : 4≤p j := by have := (small j).1; omega
    simpa only [Nat.mul_comm (p i)] using Nat.mul_le_mul_right (p i) pq
  · intro i
    rw [multiples,Nat.Ioc_filter_dvd_card_eq_div]
    have h:=bands i
    split_ifs at h ⊢ <;> apply Nat.div_eq_of_lt_le <;> omega

/-- The arithmetic model supplies both the true parity and a private
representative of each disjoint possible support, needed for sharpness. -/
theorem prime_model {K H : ℕ} (p : Bool×ZMod K→ℕ) (prime : ∀i,(p i).Prime)
    (inj : Function.Injective p) (bands : Bands H p) (big : 16≤H) :
    (∀i x,label H p x=some i ↔ x∈multiples H (p i)) ∧
    (∀i,label H p (p i)=some i) ∧ (∀i,(multiples H (p i)).card=if i.1 then 3 else 2) := by
  have geom:=from_bands p bands big
  have eq (i x) := label_iff (x:=x) p prime inj geom.1 i
  exact ⟨eq,fun i=>(eq i _).mpr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨(prime i).pos,geom.2.1 i⟩,dvd_refl _⟩),geom.2.2⟩

private theorem same_size {K : ℕ} [NeZero K] (b : Bool) :
    (univ.filter (fun i : Bool×ZMod K=>i.1=b)).card=K := by
  have eq : univ.filter (fun i : Bool×ZMod K=>i.1=b)={b}×ˢuniv := by
    ext ⟨c,j⟩
    simp [eq_comm]
  rw [eq]; simp

/-- A uniform half-and-half hidden-prime population is hard for every
randomized point-query tree, even if every nonzero symbol is a known sign. -/
theorem lower {K H : ℕ} [NeZero K] (p : Bool×ZMod K→ℕ) (prime : ∀i,(p i).Prime)
    (inj : Function.Injective p) (bands : Bands H p) (big : 16≤H)
    {S : Type*} [Fintype S] (weights : S→ℝ) (positive : ∀s,0≤weights s) (norm : ∑s,weights s=1)
    (rules : S→Rule ℕ) (q : ℕ) (budget : ∀s,(quiet (rules s)).length≤q) :
    ∃i,success weights rules (fun x=>decide (x∈multiples H (p i)))
      (decide (Odd (multiples H (p i)).card))≤((K:ℝ)+q)/(2*K) := by
  have model:=prime_model p prime inj bands big
  obtain ⟨i,hi⟩:=balanced_limit (label H p) Prod.fst K same_size (by simp) weights positive norm rules q budget
  have obs : holes (label H p) i=(fun x=>decide (x∈multiples H (p i))) := by
    funext x; simp only [holes,model.1 i x]
  have truth : decide (Odd (multiples H (p i)).card)=i.1 := by rw [model.2.2 i]; cases i.1 <;> decide
  exact ⟨i,by rwa [←obs,truth]⟩

/-- The entire signed prefix is attainable at a genuine product in a
prescribed unit class 1 modulo T. A hidden odd prime and its auxiliary
partner may be very unbalanced. For any unmarked x the product is 1
modulo 4x, so denominator periodicity makes the signed reply +1. -/
theorem signed_prefix {p T : ℕ} (prime : p.Prime) (odd : Odd p) (copT : p.Coprime T)
    (posT : 0<T) (H B : ℕ) :
    ∃ q : ℕ, q.Prime ∧ max (max H p) B<q ∧ p*q≡1 [MOD T] ∧
      ∀x∈Ioc 0 H,jacobiSym (x:ℤ) (p*q)=if p∣x then 0 else 1 := by
  let units:=(Ioc 0 H).filter (fun x=>p.Coprime x)
  let M:=(4*(∏x∈units,x))*T
  have cop4 : p.Coprime 4 := by
    simpa only [show (4:ℕ)=2*2 by decide,Nat.coprime_mul_iff_right] using
      And.intro odd.coprime_two_right odd.coprime_two_right
  have cop : p.Coprime M := (cop4.mul_right
    (Nat.Coprime.prod_right (fun x hx=>(mem_filter.mp hx).2))).mul_right copT
  have hm : 0<M := Nat.mul_pos (Nat.mul_pos (by decide)
    (Finset.prod_pos (fun x hx=>(mem_Ioc.mp (mem_filter.mp hx).1).1))) posT
  letI : NeZero M:=⟨hm.ne'⟩
  let u:=ZMod.unitOfCoprime p cop
  obtain ⟨q,big,qp,cong⟩:=Nat.forall_exists_prime_gt_and_eq_mod u⁻¹.isUnit (max (max H p) B)
  have bound : 2<q := prime.two_le.trans_lt (((le_max_right H p).trans (le_max_left _ B)).trans_lt big)
  have qo:=qp.odd_of_ne_two bound.ne'
  have eq : p*q≡1 [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_mul, Nat.cast_one,cong]
    exact u.mul_inv
  refine ⟨q,qp,big,eq.of_dvd (dvd_mul_left _ _),?_⟩
  intro x hx
  by_cases hit : p∣x
  · have nz : (x:ℤ).gcd (p*q)≠1 := by
      simp only [Int.gcd_eq_natAbs,Int.natAbs_natCast]
      intro h
      have c : x.Coprime p := (Nat.coprime_mul_iff_right.mp h).1
      exact prime.coprime_iff_not_dvd.mp c.symm hit
    rw [if_pos hit,jacobiSym.eq_zero_iff.mpr ⟨Nat.mul_ne_zero prime.ne_zero qp.ne_zero,nz⟩]
  · have mem : x∈units := mem_filter.mpr ⟨hx,prime.coprime_iff_not_dvd.mpr hit⟩
    have d : 4*x∣M := (Nat.mul_dvd_mul_left 4 (Finset.dvd_prod_of_mem id mem)).trans (dvd_mul_right _ _)
    have residue:=eq.of_dvd d
    have pos := (mem_Ioc.mp hx).1
    rw [if_neg hit,jacobiSym.mod_right _ (odd.mul qo),Int.natAbs_natCast,residue,
      Nat.mod_eq_of_lt (by omega : 1<4*x),jacobiSym.one_right]

/-- Four hidden primes in each band of the classroom prefix of length 300. -/
noncomputable def examplePrime (i : Bool×ZMod 4) : ℕ :=
  if i.1 then ![79,83,89,97] i.2 else ![101,103,107,109] i.2

private theorem example_prime : ∀i,(examplePrime i).Prime := by decide +kernel
private theorem example_injective : ∀i j,examplePrime i=examplePrime j → i=j := by decide +kernel
private theorem example_bands : Bands 300 examplePrime := by unfold Bands; decide +kernel

/-- All eight full signed prefixes arise from genuine semiprimes with
identical prescribed low product bits, even when the auxiliary primes
must exceed any given bound. -/
theorem example_words (h B : ℕ) :
    ∃ Q : Bool×ZMod 4→ℕ, ∀i,(Q i).Prime ∧ max 300 B<Q i ∧
      examplePrime i*Q i≡1 [MOD 2^h] ∧
      ∀x∈Ioc (0:ℕ) 300,jacobiSym (x:ℤ) (examplePrime i*Q i)=if examplePrime i∣x then 0 else 1 := by
  have large : ∀i,2<examplePrime i ∧ examplePrime i≤300 := by decide +kernel
  have each (i : Bool×ZMod 4) := by
    let odd:=(example_prime i).odd_of_ne_two (large i).1.ne'
    exact signed_prefix (example_prime i) odd (odd.coprime_two_right.pow_right h) (by positivity) 300 B
  choose Q data using each
  refine ⟨Q,fun i=>?_⟩
  simpa only [max_eq_left (large i).2] using data i

/-- Two point queries give worst-case parity success at most 3/4 across eight
actual prime-spaced masks. The rotating strategy attains this level on each
hidden state, using a fair side and a uniform start. -/
theorem example_lower {S : Type*} [Fintype S] (weights : S→ℝ) (positive : ∀s,0≤weights s)
    (norm : ∑s,weights s=1) (rules : S→Rule ℕ) (budget : ∀s,(quiet (rules s)).length≤2) :
    ∃i,success weights rules (fun x=>decide (x∈multiples 300 (examplePrime i)))
      (decide (Odd (multiples 300 (examplePrime i)).card))≤3/4 := by
  convert lower examplePrime example_prime (fun i j=>example_injective i j) example_bands
    (by decide) weights positive norm rules 2 budget using 1
  norm_num

/-- The measured mask answers only at the given prefix positions. -/
noncomputable def zeroSites (H N : ℕ) := (Ioc 0 H).filter (fun x : ℕ=>jacobiSym (x:ℤ) N=0)

/-- At every prescribed low-bit precision, one common choice of eight
semiprimes works against every two-probe randomized point observer. Its
target is the parity of the actual number of zeros in the prefix. -/
theorem signed_example_limit (h B : ℕ) :
    ∃ Q : Bool×ZMod 4→ℕ, (∀i,(Q i).Prime ∧ max 300 B<Q i ∧
        examplePrime i*Q i≡1 [MOD 2^h] ∧
        ∀x∈Ioc (0:ℕ) 300,jacobiSym (x:ℤ) (examplePrime i*Q i)=if examplePrime i∣x then 0 else 1) ∧
      ∀{S : Type} [Fintype S] (weights : S→ℝ) (_ : ∀s,0≤weights s) (_ : ∑s,weights s=1)
        (rules : S→Rule ℕ) (_ : ∀s,(quiet (rules s)).length≤2),
        ∃i,let zeros:=zeroSites 300 (examplePrime i*Q i)
           success weights rules (fun x=>decide (x∈zeros)) (decide (Odd zeros.card))≤3/4 := by
  obtain ⟨Q,words⟩:=example_words h B
  refine ⟨Q,words,?_⟩
  intro S _ weights pos norm rules budget
  obtain ⟨i,hi⟩:=example_lower weights pos norm rules budget
  have eq : zeroSites 300 (examplePrime i*Q i)=multiples 300 (examplePrime i) := by
    ext x
    by_cases inPrefix : x∈Ioc 0 300
    · simp [zeroSites,multiples,inPrefix,(words i).2.2.2 x inPrefix]
    · simp [zeroSites,multiples,inPrefix]
  exact ⟨i,by dsimp only; rw [eq]; exact hi⟩

/-- A signed control at length 16 with actual products in the same class
modulo 256. The lower prime contributes three zeros in one word and two
in the other. The finite Jacobi calculations use quadratic reciprocity. -/
theorem signed_control :
    Nat.Prime 11213 ∧ Nat.Prime 8887 ∧ 5*11213≡1 [MOD 256] ∧ 7*8887≡1 [MOD 256] ∧
    ∀ x : Fin 16,
      jacobiSym (x.val+1:ℤ) (5*11213)=(if 5∣x.val+1 then 0 else 1) ∧
      jacobiSym (x.val+1:ℤ) (7*8887)=(if 7∣x.val+1 then 0 else 1) := by
  refine ⟨by norm_num,by norm_num,by decide,by decide,?_⟩
  intro x
  fin_cases x <;> norm_num

theorem example_attained :
    let rule (b : Bool) (s : ZMod 4):=probes b (!b) (block (fun j=>examplePrime (b,j)) 2 s)
    (∀b s,depth (rule b s)=2) ∧ ∀b i,
      let mask (x : ℕ):=decide (x∈multiples 300 (examplePrime (b,i)))
      (fraction (fun s=>answer (rule b s) mask) b+
        fraction (fun s=>answer (rule (!b) s) mask) b)/2=3/4 := by
  have model:=prime_model examplePrime example_prime (fun i j=>example_injective i j) example_bands (by decide)
  have achieved:=balanced_attained (label 300 examplePrime) (fun b i=>examplePrime (b,i))
    (fun b i=>model.2.1 (b,i)) 2 (by decide)
  dsimp only at achieved ⊢
  refine ⟨achieved.1,?_⟩
  intro b i
  have obs : holes (label 300 examplePrime) (b,i)=(fun x=>decide (x∈multiples 300 (examplePrime (b,i)))) := by
    funext x; simp only [holes,model.1 (b,i) x]
  have h:=achieved.2 b i
  rw [obs] at h
  convert h using 1; norm_num

end PrimeFactors.PrimeSpacedZeroQueries
