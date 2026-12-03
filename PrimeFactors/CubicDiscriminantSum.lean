import PrimeFactors.CubicDiscriminantPopulation

/-! The population of zero Jacobi signs determines the factor sum. Even a
count with error at most half the product suffices in the balanced band.
The input to the decoder is a count over the whole coefficient plane. -/
namespace PrimeFactors.CubicDiscriminantSum

open Finset CubicDiscriminantPopulation CubicDiscriminantGate CubicCoefficientSampling
open CubicIrreducibleFamily CubicRegularCoefficientCount
open scoped Classical
open private left_mem right_cast from PrimeFactors.CubicDiscriminantPopulation
open private left_cast from PrimeFactors.CubicCoefficientSampling

noncomputable def zeros (N : ℕ) [NeZero N] : Finset (Row N) :=
  univ.filter fun z=>jacobiSym (disc (z.1.val:ℤ) (z.2.val:ℤ)) N=0

theorem zero_count {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (co : p.Coprime q) :
    (zeros (p*q)).card+(p^2-p+1)*(q^2-q+1)=(p*q)^2 := by
  classical
  have eq : zeros (p*q)=(sample co (regular p) (regular q))ᶜ := by
    ext z
    simp only [zeros,mem_filter,mem_univ,true_and,symbol_zero,mem_compl,left_mem,left_cast,right_cast,
      Int.cast_natCast,not_and_or]
  rw [eq,card_compl,sample_card,count,count,Fintype.card_prod,ZMod.card,←sq]
  have sub : (sample co (regular p) (regular q)).card≤Fintype.card (Row (p*q)):=card_le_univ _
  rw [sample_card,count,count,Fintype.card_prod,ZMod.card,←sq] at sub
  omega

/-- Count a zero at both primes exactly once. -/
theorem double_zero_count {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (co : p.Coprime q) :
    (sample co (regular p)ᶜ (regular q)ᶜ).card=(p-1)*(q-1) := by
  have local_count (r : ℕ) [Fact r.Prime] : (regular r)ᶜ.card=r-1 := by
    rw [card_compl,count,Fintype.card_prod,ZMod.card,←sq]
    have pos:=(Fact.out : r.Prime).pos
    have le : r≤r^2:=by nlinarith
    omega
  rw [sample_card,local_count,local_count]

/-- Numerical identities for the actual zero-sign count. The second gives
the ratio of all zero signs to signs vanishing at both primes. -/
theorem identities {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (co : p.Coprime q) (order : p≤q) :
    let Z:=(zeros (p*q)).card
    Z+(q-p)^2+3*(p*q)+1=(p*q)*(p+q)+(p+q) ∧
      Z+2=(p+q+1)*((p-1)*(q-1))+(p+q) := by
  have h:=zero_count co
  have pp:=(Fact.out : p.Prime).pos
  have qp:=(Fact.out : q.Prime).pos
  obtain ⟨a,pa⟩:=Nat.exists_eq_succ_of_ne_zero pp.ne'
  obtain ⟨b,qb⟩:=Nat.exists_eq_add_of_le order
  generalize Zdef : (zeros (p*q)).card=Z at h ⊢
  rw [qb,pa] at h ⊢
  have localV (x : ℕ) : (x+1)^2-(x+1)+1=x^2+x+1:=by
    rw [show (x+1)^2=(x^2+x)+(x+1) by ring,Nat.add_sub_cancel]
  rw [show a.succ+b=(a+b)+1 by omega,localV,localV] at h
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel_left,Nat.add_sub_cancel] at *
  rw [show a+1+b-1=a+b by omega]
  constructor <;> nlinarith only [h]

/-- Estimate of the nonunit-discriminant count to additive error N/2.
Only the supplied count and public product enter the formula. -/
def decode (N estimate : ℕ) := 2*((estimate+4*N)/(2*N))

private theorem gap_bound {p q : ℕ} (lt : p≤q) (band : q<2*p) :
    2*(q-p)^2<p*q := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le lt
  have sm : d<p:=by omega
  obtain ⟨k,h⟩:=Nat.exists_eq_succ_of_ne_zero (show p-d≠0 by omega)
  have e : p=d+k+1:=by omega
  rw [Nat.add_sub_cancel_left,e]
  nlinarith only [Nat.zero_le (d*k),Nat.zero_le (k*k),Nat.zero_le k,Nat.zero_le d]

/-- At every balanced pair of distinct primes at least five, a half-product
of absolute error in the count still yields the exact even prime sum. -/
theorem recover {p q estimate : ℕ} [Fact p.Prime] [Fact q.Prime] (co : p.Coprime q)
    (low : 5≤p) (lt : p≤q) (band : q<2*p)
    (under : 2*(zeros (p*q)).card≤2*estimate+p*q)
    (over : 2*estimate≤2*(zeros (p*q)).card+p*q) :
    decode (p*q) estimate=p+q := by
  have id:=(identities co lt).1
  have gap:=gap_bound lt band
  have large := Nat.mul_le_mul_right q (by omega : 4≤p)
  have half : 2*(p+q)≤p*q := by omega
  have oddp := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have oddq := (Fact.out : q.Prime).odd_of_ne_two (by omega)
  obtain ⟨a,pa⟩:=oddp;obtain ⟨b,qb⟩:=oddq
  let t:=a+b+1
  have sum : p+q=2*t := by dsimp [t];omega
  have lo : (p*q)*(p+q)≤estimate+4*(p*q) := by omega
  have hi : estimate+4*(p*q)<(p*q)*(p+q)+2*(p*q) := by omega
  have l : t*(2*(p*q))=(p*q)*(p+q) := by rw [sum];ring
  have u : (t+1)*(2*(p*q))=(p*q)*(p+q)+2*(p*q) := by rw [sum];ring
  have div : (estimate+4*(p*q))/(2*(p*q))=t := Nat.div_eq_of_lt_le (l.trans_le lo) (hi.trans_eq u.symm)
  rw [decode,div,sum]

/-- Once the estimate selects the even sum, one ordinary square root
gives both factors in their original order. -/
theorem factors {p q estimate : ℕ} [Fact p.Prime] [Fact q.Prime] (co : p.Coprime q)
    (low : 5≤p) (lt : p≤q) (band : q<2*p)
    (under : 2*(zeros (p*q)).card≤2*estimate+p*q)
    (over : 2*estimate≤2*(zeros (p*q)).card+p*q) :
    let s:=decode (p*q) estimate
    let d:=(s^2-4*(p*q)).sqrt
    ((s-d)/2,(s+d)/2)=(p,q) := by
  dsimp only
  rw [recover co low lt band under over]
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le lt
  have sqr : (p+(p+d))^2=d^2+4*(p*(p+d)):=by ring
  rw [sqr,Nat.add_sub_cancel,Nat.sqrt_eq']
  congr 1 <;> omega

/-- Count computed using the proved coefficient populations. -/
theorem example_187 : (zeros 187).card=4666 ∧ decode 187 4573=28 ∧ decode 187 4759=28 := by
  letI : Fact (Nat.Prime 11):=⟨by decide⟩
  letI : Fact (Nat.Prime 17):=⟨by decide⟩
  have h:=zero_count (p:=11) (q:=17) (by decide)
  change (zeros 187).card+30303=34969 at h
  exact ⟨by omega,by decide,by decide⟩

/-- A random coefficient pair almost always has a nonzero sign when p
is large. Conditional on a zero sign, simultaneous local singularity is
rarer than one in p+q+1. Both claims are for one fixed product. -/
theorem rarity {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (co : p.Coprime q) (order : p≤q) :
    p*(zeros (p*q)).card<2*(p*q)^2 ∧
    (p+q+1)*(sample co (regular p)ᶜ (regular q)ᶜ).card<(zeros (p*q)).card := by
  obtain ⟨id,both⟩:=identities co order
  have pp:=(Fact.out : p.Prime).two_le
  have mul := Nat.mul_le_mul_right (p*q) (show p+q≤2*q by omega)
  have pos := Nat.mul_le_mul_right q pp
  have sum : p+q≤2*(p*q) := by omega
  have cap : (zeros (p*q)).card<2*q*(p*q) := by
    rw [Nat.mul_comm (p*q) (p+q)] at id
    omega
  constructor
  · have scaled:=Nat.mul_lt_mul_of_pos_left cap (by omega : 0<p)
    nlinarith only [scaled]
  · rw [double_zero_count co]
    omega

end PrimeFactors.CubicDiscriminantSum
