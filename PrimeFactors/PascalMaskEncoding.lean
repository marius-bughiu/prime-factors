import PrimeFactors.PascalValuationBlocks
import PrimeFactors.PascalHarmonicLifts
import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.Finite.Basic

/-! Integer polynomial encodings of the two coprimality labels on the signed Pascal row. -/
namespace PrimeFactors.PascalMaskEncoding

open Polynomial PascalHarmonicLifts
open scoped Polynomial

def unitAt (N k : ℕ) := ((N-1).choose k).Coprime N

instance (N k : ℕ) : Decidable (unitAt N k) := inferInstanceAs (Decidable (((N-1).choose k).Coprime N))

def Encodes (modulus N : ℕ) (a b : ℤ) (G : ℤ[X]) : Prop :=
  ∀ k<N, (modulus:ℤ) ∣ G.eval (signed N k) - (if unitAt N k then a else b)

/-- A polynomial cannot distinguish a colliding pair modulo a divisor of the precision. -/
theorem collision {m N d i j : ℕ} {a b : ℤ} {G : ℤ[X]} (f : Encodes m N a b G)
    (div : d∣m) (hi : i<N) (hj : j<N) (yes : unitAt N i) (no : ¬unitAt N j)
    (same : (d:ℤ) ∣ signed N i-signed N j) : (d:ℤ) ∣ a-b := by
  have sm := Int.natCast_dvd_natCast.mpr div
  have first := sm.trans (f i hi)
  have last := sm.trans (f j hj)
  rw [if_pos yes] at first
  rw [if_neg no] at last
  have middle := same.trans (Polynomial.sub_dvd_eval_sub _ _ G)
  convert dvd_add (dvd_sub middle first) last using 1
  ring

private theorem unit_iff {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lt : p<q) (valid : k<p*q) : unitAt (p*q) k ↔ ¬p∣(p*q-1).choose k := by
  have miss := NodalPascalSpectrum.larger_misses hq hp.pos lt valid
  rw [unitAt,Nat.coprime_mul_iff_right]
  exact ⟨fun h=> hp.coprime_iff_not_dvd.mp h.1.symm,fun h=>
    ⟨(hp.coprime_iff_not_dvd.mpr h).symm,(hq.coprime_iff_not_dvd.mpr miss).symm⟩⟩

private theorem adjacent {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (free : ¬q∣k+1) :
    (q:ℤ) ∣ signed (p*q) (k+1)-signed (p*q) k := by
  have e := recurrence (Nat.mul_pos hp.pos hq.pos) k
  have divides : (q:ℤ) ∣ ((k+1:ℕ):ℤ)*(signed (p*q) (k+1)-signed (p*q) k) := by
    rw [e,Int.natCast_mul]
    exact ⟨-(p:ℤ)*signed (p*q) k,by ring⟩
  exact ((Nat.prime_iff_prime_int.mp hq).dvd_mul.mp divides).resolve_left
    (Int.natCast_dvd_natCast.not.mpr free)

/-- The first transition changes the global Boolean label without changing its q-residue. -/
theorem necessary {p q m : ℕ} {a b : ℤ} {G : ℤ[X]} (hp : p.Prime) (hq : q.Prime)
    (lt : p<q) (prec : q∣m) (fits : Encodes m (p*q) a b G) : (q:ℤ)∣a-b := by
  let r := q%p
  have rs : 0<r := Nat.pos_of_ne_zero (fun e =>
    ((Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero e)).not_lt lt)
  have rp : r<p := Nat.mod_lt _ hp.pos
  have rep : q=p*(q/p)+r := by dsimp [r];rw [Nat.add_comm,Nat.mod_add_div]
  obtain ⟨valid,hit,early⟩ := PascalValuationBlocks.first hp lt rep rs rp
  have nz := Nat.mul_pos hp.pos rs
  have prev : p*r-1<p*r := by omega
  have yes := (unit_iff hp hq lt (prev.trans valid)).mpr (early _ prev)
  have no := (unit_iff hp hq lt valid).not.mpr (not_not.mpr hit)
  have free : ¬q∣p*r := fun h =>
    (hq.dvd_mul.mp h).elim (Nat.not_dvd_of_pos_of_lt hp.pos lt)
      (Nat.not_dvd_of_pos_of_lt rs (rp.trans lt))
  have succ : p*r-1+1=p*r := by omega
  have same := adjacent hp hq (k:=p*r-1) (by rwa [succ])
  rw [succ] at same
  apply collision fits prec (prev.trans valid) valid yes no
  simpa only [neg_sub] using dvd_neg.mpr same

private theorem mark {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) (valid : k<p*q) :
    (p:ℤ)∣(signed (p*q) k)^(p-1)-(if unitAt (p*q) k then 1 else 0) := by
  letI : Fact p.Prime := ⟨hp⟩
  let x := signed (p*q) k
  have zero : (x : ZMod p)=0 ↔ p∣(p*q-1).choose k := by
    simp [x,signed,ZMod.natCast_zmod_eq_zero_iff_dvd]
  change (p:ℤ)∣x^(p-1)-_
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  by_cases unit : unitAt (p*q) k
  · rw [if_pos unit]
    push_cast
    rw [ZMod.pow_card_sub_one_eq_one (zero.not.mpr ((unit_iff hp hq lt valid).mp unit)),sub_self]
  · rw [if_neg unit]
    push_cast
    rw [zero.mpr (not_not.mp ((unit_iff hp hq lt valid).not.mp unit)),zero_pow (by have := hp.two_le;omega)]
    simp

private theorem scale_marker {u v N : ℕ} {a b : ℤ} (H : ℤ[X]) (multiple : (v:ℤ)∣a-b)
    (marker : ∀ k<N, (u:ℤ)∣H.eval (signed N k)-(if unitAt N k then 1 else 0)) :
    Encodes (u*v) N a b (C b + C (a-b)*H) := by
  obtain ⟨c,hc⟩ := multiple
  intro k valid
  obtain ⟨d,hd⟩ := marker k valid
  refine ⟨c*d,?_⟩
  simp only [eval_add,eval_C,eval_mul,Int.natCast_mul]
  split_ifs at hd ⊢ with h
  · calc
      _ = (a-b)*(H.eval (signed N k)-1) := by ring
      _ = _ := by rw [hc,hd];ring
  · rw [sub_zero] at hd
    rw [hc,hd]
    ring

/-- An eligible label difference is represented by b+(a−b) X^(p−1). -/
theorem realizes {p q : ℕ} {a b : ℤ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (multiple : (q:ℤ)∣a-b) :
    Encodes (p*q) (p*q) a b (C b + C (a-b)*X^(p-1)) := by
  apply scale_marker _ multiple
  intro k valid
  simpa only [eval_pow,eval_X] using mark hp hq lt valid

theorem classification {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) (a b : ℤ) :
    (∃ G, Encodes (p*q) (p*q) a b G) ↔ (q:ℤ)∣a-b := by
  refine ⟨?_,fun h=>⟨_,realizes hp hq lt h⟩⟩
  rintro ⟨G,fit⟩
  exact necessary hp hq lt (dvd_mul_left _ _) fit

/-- A second point with the same label kills the first divided difference
on its entire residue class at square precision. -/
private theorem rigid {q : ℕ} (hq : q.Prime) (G : ℤ[X]) {x y z : ℤ}
    (near : (q:ℤ)∣x-y) (once : ¬(q:ℤ)^2∣x-y) (other : (q:ℤ)∣z-y)
    (flat : (q:ℤ)^2∣G.eval x-G.eval y) : (q:ℤ)^2∣G.eval z-G.eval y := by
  obtain ⟨H,fac⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (p:=G) (a:=y)
  have evaluate (w : ℤ) : G.eval w-G.eval y=(w-y)*H.eval w := by
    simpa only [eval_sub,eval_C,eval_mul,eval_X] using congrArg (eval w) fac
  obtain ⟨t,xt⟩ := near
  have tunit : ¬(q:ℤ)∣t := by
    intro hit
    exact once (xt ▸ (by simpa only [pow_two] using (mul_dvd_mul_left (q:ℤ) hit)))
  rw [evaluate,xt,mul_assoc,pow_two] at flat
  obtain ⟨c,hc⟩ := flat
  have eq : t*H.eval x=(q:ℤ)*c := by
    apply mul_left_cancel₀ (show (q:ℤ)≠0 by exact_mod_cast hq.ne_zero)
    linear_combination hc
  have hx := ((Nat.prime_iff_prime_int.mp hq).dvd_mul.mp ⟨c,eq⟩).resolve_left tunit
  have zx : (q:ℤ)∣z-x := by
    convert dvd_sub other (show (q:ℤ)∣x-y from ⟨t,xt⟩) using 1
    ring
  have hz : (q:ℤ)∣H.eval z := by
    simpa only [sub_add_cancel] using dvd_add (zx.trans (Polynomial.sub_dvd_eval_sub _ _ H)) hx
  rw [evaluate,pow_two]
  exact mul_dvd_mul other hz

private theorem adjacent_once {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (valid : k<p*q) : ¬(q:ℤ)^2 ∣ signed (p*q) (k+1)-signed (p*q) k := by
  letI : Fact q.Prime := ⟨hq⟩
  have qprime := Nat.prime_iff_prime_int.mp hq
  have punit : ¬(q:ℤ)∣(p:ℤ) := Int.natCast_dvd_natCast.not.mpr (Nat.not_dvd_of_pos_of_lt hp.pos lt)
  have qunit : ¬(q:ℤ)∣signed (p*q) k := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [signed,ZMod.natCast_zmod_eq_zero_iff_dvd] using NodalPascalSpectrum.larger_misses hq hp.pos lt valid
  intro cut
  obtain ⟨d,hd⟩ := cut
  have eq := recurrence (Nat.mul_pos hp.pos hq.pos) k
  rw [hd,Int.natCast_mul] at eq
  have factor : (p:ℤ)*signed (p*q) k=(q:ℤ)*(-((k+1:ℕ):ℤ)*d) := by
    apply mul_left_cancel₀ (show (q:ℤ)≠0 by exact_mod_cast hq.ne_zero)
    linear_combination eq
  exact (qprime.dvd_mul.mp ⟨_,factor⟩).elim punit qunit

private theorem square_triple {N m q i j k : ℕ} {a b : ℤ} {G : ℤ[X]}
    (hq : q.Prime) (prec : q^2∣m) (f : Encodes m N a b G)
    (iv : i<N) (jv : j<N) (kv : k<N)
    (labels : unitAt N i ↔ unitAt N j) (opposite : unitAt N k ↔ ¬unitAt N j)
    (ij : (q:ℤ) ∣ signed N i - signed N j) (once : ¬(q:ℤ)^2 ∣ signed N i - signed N j)
    (kj : (q:ℤ) ∣ signed N k - signed N j) : (q:ℤ)^2∣a-b := by
  have scale : (q:ℤ)^2∣(m:ℤ) := by exact_mod_cast prec
  have fi := scale.trans (f i iv)
  have fj := scale.trans (f j jv)
  have fk := scale.trans (f k kv)
  have same_labels : (if unitAt N i then a else b)=(if unitAt N j then a else b) := by simp only [labels]
  rw [same_labels] at fi
  have flat : (q:ℤ)^2∣G.eval (signed N i)-G.eval (signed N j) := by
    convert dvd_sub fi fj using 1
    ring
  have across := rigid hq G ij once kj flat
  have result : (q:ℤ)^2∣(if unitAt N k then a else b)-(if unitAt N j then a else b) := by
    convert dvd_add (dvd_sub across fk) fj using 1
    ring
  by_cases side : unitAt N j
  · rw [if_neg (opposite.not.mpr (not_not.mpr side)),if_pos side] at result
    simpa only [neg_sub] using dvd_neg.mpr result
  · simpa only [if_pos (opposite.mpr side),if_neg side] using result

/-- Two adjacent entries with one label and a neighboring entry with the
other agree in their outputs modulo q² at precision divisible by q². -/
theorem square_necessary {p q m : ℕ} {a b : ℤ} {G : ℤ[X]} (hp : p.Prime) (hq : q.Prime)
    (lt : p<q) (prec : q^2∣m) (f : Encodes m (p*q) a b G) : (q:ℤ)^2∣a-b := by
  let r := q%p
  let t := p*r
  have rs : 0<r := Nat.pos_of_ne_zero (fun e =>
    ((Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero e)).not_lt lt)
  have rp : r<p := Nat.mod_lt _ hp.pos
  have rep : q=p*(q/p)+r := by dsimp [r];rw [Nat.add_comm,Nat.mod_add_div]
  obtain ⟨tv,hit,early⟩ := PascalValuationBlocks.first hp lt rep rs rp
  change t<p*q at tv
  change p∣(p*q-1).choose t at hit
  change ∀ k<t, ¬p∣(p*q-1).choose k at early
  have pp := hp.two_le
  have minT : p≤t := Nat.le_mul_of_pos_right _ rs
  have enough := Nat.mul_le_mul_left p (show r+1≤q by omega)
  rw [Nat.mul_add,Nat.mul_one] at enough
  change t+p≤p*q at enough
  have α : t-2+1=t-1 := by omega
  have β : t-1+1=t := by omega
  have before (i : ℕ) (h : i<t) := (unit_iff hp hq lt (h.trans tv)).mpr (early i h)
  have no := (unit_iff hp hq lt tv).not.mpr (not_not.mpr hit)
  have free : ¬q∣t := fun h =>
    (hq.dvd_mul.mp h).elim (Nat.not_dvd_of_pos_of_lt hp.pos lt) (Nat.not_dvd_of_pos_of_lt rs (rp.trans lt))
  have edge := adjacent hp hq (k:=t-1) (by rwa [β])
  rw [β] at edge
  by_cases left : q∣t-1
  · have right : ¬q∣t+1 := by
      intro bad
      have plus : t+1=t-1+2 := by omega
      rw [plus] at bad
      exact Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<q) ((Nat.dvd_add_right left).mp bad)
    have next : ¬unitAt (p*q) (t+1) := by
      apply (unit_iff hp hq lt (by omega)).not.mpr
      apply not_not.mpr
      rw [NodalPascalSpectrum.digit hp hq.pos] at hit ⊢
      have div : (t+1)/p=t/p := by
        dsimp [t]
        rw [Nat.add_comm,Nat.add_mul_div_left _ _ hp.pos,Nat.div_eq_of_lt (by omega : 1<p),
          zero_add,Nat.mul_div_cancel_left _ hp.pos]
      rwa [div]
    apply square_triple hq prec f (i:=t+1) (j:=t) (k:=t-1) (by omega) tv (by omega)
      (iff_of_false next no) (iff_of_true (before _ (by omega)) no) (adjacent hp hq right)
      (adjacent_once hp hq lt tv)
    simpa only [neg_sub] using dvd_neg.mpr edge
  · have near := adjacent hp hq (k:=t-2) (by rwa [α])
    have single := adjacent_once hp hq lt (k:=t-2) (by omega)
    rw [α] at near single
    apply square_triple hq prec f (i:=t-2) (j:=t-1) (k:=t) (by omega) (by omega) tv
      (iff_of_true (before _ (by omega)) (before _ (by omega)))
      (iff_of_false no (not_not.mpr (before _ (by omega)))) _ _ edge
    · simpa only [neg_sub] using dvd_neg.mpr near
    · intro h
      exact single (by simpa only [neg_sub] using dvd_neg.mpr h)

/-- A nonconstant feasible pair of output labels directly exposes q. -/
theorem label_gcd {p q : ℕ} {a b : ℤ} {G : ℤ[X]} (hp : p.Prime) (hq : q.Prime)
    (lt : p<q) (f : Encodes (p*q) (p*q) a b G) (distinct : ¬p*q∣(a-b).natAbs) :
    (a-b).natAbs.gcd (p*q)=q := by
  have diff := necessary hp hq lt (dvd_mul_left q p) f
  have qdvd : q∣(a-b).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr diff
  have cop := hp.coprime_iff_not_dvd.mpr (fun h => ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).not_lt lt)
  have miss : ¬p∣(a-b).natAbs := fun h=>distinct (cop.mul_dvd_of_dvd_of_dvd h qdvd)
  simpa only [Nat.mul_comm q p] using NormBatchGCD.one_batch hp qdvd miss

private noncomputable def amplify (e : ℕ) (Y : ℤ[X]) := (1-(1-Y)^e)^e

private theorem amplify_zero {d y : ℤ} (cut : d∣y) (e : ℕ) :
    d^e ∣ (1-(1-y)^e)^e := by
  have near : d∣(1-y)-1 := by convert dvd_neg.mpr cut using 1;ring
  have mid : d∣(1-y)^e-1 := by simpa only [one_pow] using near.trans (sub_dvd_pow_sub_pow (1-y) 1 e)
  exact pow_dvd_pow_of_dvd (by simpa only [neg_sub] using dvd_neg.mpr mid) e

private theorem amplify_one {d y : ℤ} (cut : d∣y-1) (e : ℕ) :
    d^e ∣ (1-(1-y)^e)^e-1 := by
  have mid := pow_dvd_pow_of_dvd (by simpa only [neg_sub] using dvd_neg.mpr cut) e
  have near : d^e∣(1-(1-y)^e)-1 := by convert dvd_neg.mpr mid using 1;ring
  simpa only [one_pow] using near.trans (sub_dvd_pow_sub_pow (1-(1-y)^e) 1 e)

/-- At every exponent, divisibility of the label difference by q^e
suffices. A polynomial lifts the local p-marker to the same precision. -/
theorem power_sufficient {p q : ℕ} {a b : ℤ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (e : ℕ) (multiple : (q:ℤ)^e∣a-b) :
    ∃ G, Encodes ((p*q)^e) (p*q) a b G := by
  refine ⟨C b + C (a-b)*amplify e (X^(p-1)),?_⟩
  rw [mul_pow]
  apply scale_marker _ (by simpa only [Nat.cast_pow] using multiple)
  intro k valid
  have start := mark hp hq lt valid
  simp only [amplify,eval_pow,eval_sub,eval_one,eval_X,Nat.cast_pow]
  by_cases unit : unitAt (p*q) k
  · rw [if_pos unit] at start ⊢
    exact amplify_one start e
  · rw [if_neg unit,sub_zero] at start ⊢
    exact amplify_zero start e

theorem square_classification {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) (a b : ℤ) :
    (∃ G, Encodes ((p*q)^2) (p*q) a b G) ↔ (q:ℤ)^2∣a-b := by
  refine ⟨?_,power_sufficient hp hq lt 2⟩
  rintro ⟨G,f⟩
  exact square_necessary hp hq lt (pow_dvd_pow_of_dvd (dvd_mul_left q p) 2) f

/-- A fixed integer polynomial separates the six-column row even at arbitrary
precision. Its label difference has 3-adic valuation three. -/
theorem beyond_square (e : ℕ) :
    Encodes (6^e) 6 0 7425 ((X^2-1)*(X^2-C 25)) ∧ ¬(3:ℤ)^4∣7425 := by
  refine ⟨?_,by decide⟩
  intro k valid
  have exact_value : ((X^2-1)*(X^2-C 25) : ℤ[X]).eval (signed 6 k) =
      (if unitAt 6 k then 0 else 7425) := by
    simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one,eval_C]
    interval_cases k <;> decide +kernel
  rw [exact_value,sub_self]
  exact dvd_zero _

end PrimeFactors.PascalMaskEncoding
