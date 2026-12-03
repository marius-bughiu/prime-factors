import PrimeFactors.CubicReciprocalSliceCRT

/-! Forced coefficient choices, their CRT multiplicity, and the exact
twin-prime specialization of the four signed neighbor gcds. -/
namespace PrimeFactors.CubicReciprocalSliceEndpoints

open Finset CubicPartnerReadings CubicReciprocalSlice CubicReciprocalSliceCount
open scoped Classical

private theorem repeats (a : ℤ) {t : ℕ} (period : terms a a t=terms a a 0) (k : ℕ) :
    terms a a (k+t)=terms a a k := by
  induction k with
  | zero=>simpa using period
  | succ k h=>
    rw [show k+1+t=(k+t)+1 by omega];simp only [terms,h]

/-- These fixed integer coefficients pass at every index coprime to six,
before taking any remainder. The regular ones are 0,1,2. -/
theorem forced {a : ℤ} (lo : -1≤a) (hi : a≤3) {j : ℕ} (odd : Odd j) (three : ¬3∣j) :
    moment a a j=a := by
  have per : terms a a 12=terms a a 0:=by interval_cases a <;> decide
  have shift : ∀u : ℕ,terms a a u=terms a a (u%12):=by
    intro u;induction u using Nat.strong_induction_on with
    | h u ih=>
      by_cases small : u<12
      · rw [Nat.mod_eq_of_lt small]
      · obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 12≤u)
        rw [Nat.add_comm 12 v,repeats a per,Nat.add_mod_right]
        exact ih v (by omega)
  have reduced : moment a a j=moment a a (j%12):=congrArg Prod.fst (shift j)
  rw [reduced]
  have od:=Nat.odd_iff.mp odd
  have cases' : j%12=1 ∨ j%12=5 ∨ j%12=7 ∨ j%12=11:=by omega
  rcases cases' with h|h|h|h <;> rw [h] <;> interval_cases a <;> decide

private noncomputable def D (x : ℤ) (j : ℕ) := (Polynomial.dickson 1 (1:ℤ) j).eval x

private theorem next (x : ℤ) (j : ℕ) : D x (j+2)=x*D x (j+1)-D x j := by
  simp [D]

private theorem D_zero (x : ℤ) : D x 0=2:=by norm_num [D]
private theorem D_one (x : ℤ) : D x 1=x:=by simp [D]

private theorem grows {x : ℤ} (lo : 3≤x) : StrictMono (D x) := by
  have pos : ∀j,2≤D x j ∧ D x j<D x (j+1):=by
    intro j;induction j with
    | zero=>rw [D_zero,D_one];omega
    | succ k h=>
      refine ⟨by omega,?_⟩
      change D x (k+1)<D x (k+2)
      rw [next];nlinarith only [h.1,h.2,mul_nonneg (by omega : 0≤x-3) (by omega : 0≤D x (k+1))]
  exact strictMono_nat_of_lt_succ (fun j=>(pos j).2)

private theorem reflect (x : ℤ) (j : ℕ) : D (-x) j=(-1:ℤ)^j*D x j := by
  induction j using Nat.twoStepInduction with
  | zero=>simp [D_zero]
  | one=>simp [D_one]
  | more k h1 h2=>rw [next,next,h1,h2,pow_succ (-1:ℤ) (k+1),pow_succ (-1:ℤ) k];ring

/-- The five are the complete list of exact integer fixed coefficients
for every index greater than one coprime to six. -/
theorem forced_iff (a : ℤ) {j : ℕ} (jp : 1<j) (odd : Odd j) (three : ¬3∣j) :
    moment a a j=a ↔ -1≤a ∧ a≤3 := by
  refine ⟨fun h=>?_,fun h=>forced h.1 h.2 odd three⟩
  rw [integer_reading] at h;change 1+D (a-1) j=a at h
  constructor
  · by_contra! low
    have grow:=grows (by omega : 3≤1-a) jp
    rw [D_one] at grow
    rw [show a-1= -(1-a) by ring,reflect,odd.neg_one_pow] at h
    omega
  · by_contra! high
    have grow:=grows (by omega : 3≤a-1) jp
    rw [D_one] at grow;omega

private theorem five {p : ℕ} [Fact p.Prime] (pl : 3<p) {j : ℕ} (odd : Odd j) (three : ¬3∣j) :
    5≤(hits p j).card := by
  let f (z : ℕ) := (z:ZMod p)-1
  have p5 : 5≤p:=by
    have :=(Fact.out : p.Prime).odd_of_ne_two (by omega)
    rw [Nat.odd_iff] at this;omega
  have cap : (range 5).card≤(hits p j).card := by
    apply card_le_card_of_injOn f
    · intro a ha
      have low:=mem_range.mp ha
      let k : ℤ:=a-1
      have eq:=forced (a:=k) (by dsimp only [k];omega) (by dsimp only [k];omega) odd three
      have obs:=(mem_hits (n:=p) (j:=j) k).mpr (by rw [eq])
      simpa only [k,Int.cast_sub,Int.cast_natCast,Int.cast_one,f] using obs
    · intro a ha b hb eq
      have key : (a:ZMod p)=(b:ZMod p):=sub_left_inj.mp eq
      have low:=mem_range.mp ha;have low':=mem_range.mp hb
      have tv:=congrArg ZMod.val key
      simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : a<p),Nat.mod_eq_of_lt (by omega : b<p)] using tv
  simpa only [card_range] using cap

theorem five_local {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (pl : 3<p) (ql : 3<q) :
    5≤K p q := by
  have qo:=(Fact.out : q.Prime).odd_of_ne_two (by omega)
  rw [←local_count (by omega : 2<p) (by omega : 1<q) qo]
  apply five pl qo
  intro d;rcases (Nat.dvd_prime (Fact.out : q.Prime)).mp d with h|h <;> omega

/-- At least 25 passing coefficients for the actual product, and at least
nine with distinct roots at both primes. -/
theorem forced_count {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (ne : p≠q) (pl : 3<p) (ql : 3<q) (reg : Bool) :
    (if reg then 9 else 25)≤(CubicReciprocalSliceCRT.sample reg (p*q) (p*q)).card := by
  rw [CubicReciprocalSliceCRT.count ne (by omega) (by omega)]
  have k:=five_local pl ql
  cases reg
  · exact Nat.pow_le_pow_left k 2
  · exact Nat.pow_le_pow_left (by omega : 3≤K p q-2) 2

/-- The gap-two case has one shared neighbor p+1. -/
theorem twin_K {p : ℕ} (po : Odd p) (pl : 1<p) :
    K p (p+2)=(p+1)/2+((p-1).gcd 4)/2 := by
  have od:=Nat.odd_iff.mp po
  have left : (p-1).gcd 2=2:=Nat.gcd_eq_right (by omega)
  have right : (p+1).gcd 2=2:=Nat.gcd_eq_right (by omega)
  have dg : 2∣(p-1).gcd 4:=Nat.dvd_gcd (by omega) (by decide)
  have dgpos:=Nat.gcd_pos_of_pos_right (p-1) (by decide : 0<4)
  have g (a b : ℕ) : a.gcd (a+b)=a.gcd b:=by rw [Nat.add_comm,Nat.gcd_add_self_right]
  unfold K
  rw [show p+2-1=p+1 by omega,Nat.gcd_self,show (p-1).gcd (p+1)=(p-1).gcd 2 by
    convert g (p-1) 2 using 2;omega,show (p-1).gcd (p+2+1)=(p-1).gcd 4 by
    convert g (p-1) 4 using 2;omega,show (p+1).gcd (p+2+1)=(p+1).gcd 2 by
    exact g (p+1) 2,left,right]
  omega

theorem twin_quarter {p : ℕ} (po : Odd p) (pl : 1<p) : p*(p+2)<4*(K p (p+2))^2 := by
  rw [twin_K po pl]
  have od:=Nat.odd_iff.mp po
  have low : 2*((p+1)/2)=p+1:=by omega
  have bound:=Nat.pow_le_pow_left (Nat.le_add_right ((p+1)/2) (((p-1).gcd 4)/2)) 2
  nlinarith only [bound,congrArg (·^2) low]

end PrimeFactors.CubicReciprocalSliceEndpoints
