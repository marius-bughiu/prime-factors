import PrimeFactors.QuadraticPartnerRoots
import Mathlib.Data.Nat.Sqrt

/-! # Monic quadratic congruences, including nonunit discriminants

Fix one root and sort the differences from it by their gcd with the
modulus. Each group is one simultaneous pair of congruences. Their
intersection has size at most the square root of the common
discriminant divisor, including at the prime two. -/
namespace PrimeFactors.MonicQuadraticRootCount

open Finset

/-- All representatives in a complete interval for signed coefficients. -/
noncomputable def roots (d : ℕ) (b c : ℤ) := (range d).filter fun x : ℕ=>
  (d:ℤ)∣(x:ℤ)^2+b*x+c

private noncomputable def shifts (d a : ℕ) := (range d).filter fun z=>d∣z*(z+a)

private theorem constraints {d a z : ℕ} (dp : 0<d) (hz : z∈shifts d a) :
    let k:=d.gcd z
    k∣z ∧ (d/k)∣z+a := by
  dsimp only
  refine ⟨Nat.gcd_dvd_right ..,?_⟩
  let k:=d.gcd z
  have kp : 0<k:=Nat.gcd_pos_of_pos_left _ dp
  have dk : k*(d/k)=d:=Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have zk : k*(z/k)=z:=Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have H := (mem_filter.mp hz).2
  have H' : k*(d/k)∣k*((z/k)*(z+a)) := by rwa [dk,←Nat.mul_assoc,zk]
  exact (Nat.coprime_div_gcd_div_gcd kp).dvd_of_dvd_mul_left ((Nat.dvd_of_mul_dvd_mul_left kp) H')

private theorem fiber {d a k : ℕ} (dp : 0<d) (kd : k∣d) :
    ((shifts d a).filter (fun z=>d.gcd z=k)).card≤k.gcd (d/k) := by
  let S:=(shifts d a).filter fun z=>d.gcd z=k
  let l:=k.lcm (d/k)
  let t:=k.gcd (d/k)
  have ltD : l*t=d := (Nat.mul_comm ..).trans ((Nat.gcd_mul_lcm ..).trans (Nat.mul_div_cancel' kd))
  have lp : 0<l := by
    apply Nat.pos_of_ne_zero; intro hz
    exact dp.ne' (by simpa only [hz,zero_mul] using ltD.symm)
  have data {z} (hz : z∈S) : z<d ∧ k∣z ∧ d/k∣z+a := by
    obtain ⟨h,hk⟩:=mem_filter.mp hz
    exact ⟨mem_range.mp (mem_filter.mp h).1,hk ▸ constraints dp h⟩
  change S.card≤t
  rw [←card_range t]
  apply card_le_card_of_injOn (s:=S) (t:=range t) (fun z=>z/l) (by
    intro z hz
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul lp).mpr ((data hz).1.trans_eq (ltD.symm.trans (Nat.mul_comm ..)))))
    (by
      intro z hz w hw quot
      change z/l=w/l at quot
      have hz':=data hz
      have hw':=data hw
      have same : z≡w [MOD l] := Nat.mod_lcm
        ((Nat.modEq_zero_iff_dvd.mpr hz'.2.1).trans (Nat.modEq_zero_iff_dvd.mpr hw'.2.1).symm)
        (Nat.ModEq.add_right_cancel' a ((Nat.modEq_zero_iff_dvd.mpr hz'.2.2).trans
          (Nat.modEq_zero_iff_dvd.mpr hw'.2.2).symm))
      calc z=z%l+l*(z/l) := (Nat.mod_add_div ..).symm
           _ = w%l+l*(w/l) := by rw [show z%l=w%l from same,quot]
           _ = w := Nat.mod_add_div ..)

private theorem shifted_bound {d a : ℕ} (dp : 0<d) (D : ℤ) (disc : (d:ℤ)∣(a:ℤ)^2-D)
    {B : ℕ} (limit : ∀ t : ℕ, t^2∣d.gcd D.natAbs → t≤B) :
    (shifts d a).card≤d.divisors.card*B := by
  have maps : Set.MapsTo (d.gcd ·) (shifts d a : Finset ℕ) d.divisors := by
    intro z _; exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,dp.ne'⟩
  rw [card_eq_sum_card_fiberwise maps]
  calc _ ≤ ∑ _k∈d.divisors,B := by
         apply sum_le_sum; intro k hk
         let S:=(shifts d a).filter fun z=>d.gcd z=k
         change S.card≤_
         by_cases filled : S.Nonempty
         · obtain ⟨z,hz⟩:=filled
           obtain ⟨h,hk'⟩:=mem_filter.mp hz
           have cons:=constraints dp h
           dsimp only at cons
           rw [hk'] at cons
           have kd:=(Nat.mem_divisors.mp hk).1
           let t:=k.gcd (d/k)
           have t1 : t∣z:= (Nat.gcd_dvd_left ..).trans cons.1
           have t2 : t∣z+a:= (Nat.gcd_dvd_right ..).trans cons.2
           have ta : t∣a := (Nat.dvd_add_iff_right t1).mpr t2
           have td : t^2∣d := by
             rw [← Nat.mul_div_cancel' kd,pow_two]
             exact Nat.mul_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
           have ti : (t^2:ℕ) ∣ D.natAbs := by
             have hh : ((t^2:ℕ):ℤ)∣(a:ℤ)^2-D := (by exact_mod_cast td : ((t^2:ℕ):ℤ)∣(d:ℤ)).trans disc
             have tt : ((t^2:ℕ):ℤ)∣(a:ℤ)^2 := by exact_mod_cast pow_dvd_pow_of_dvd ta 2
             exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (by simpa only [sub_sub_cancel] using dvd_sub tt hh))
           exact (fiber dp kd).trans (limit t (Nat.dvd_gcd td ti))
         · rw [not_nonempty_iff_eq_empty.mp filled,card_empty]; exact Nat.zero_le _
       _ = _ := by simp

private theorem translated {d : ℕ} (dp : 0<d) (b c : ℤ)
    (existsRoot : (roots d b c).Nonempty) :
    ∃ a : ℕ, (roots d b c).card≤(shifts d a).card ∧ (d:ℤ)∣(a:ℤ)^2-(b^2-4*c) := by
  letI : NeZero d:=⟨dp.ne'⟩
  obtain ⟨u,hu⟩:=existsRoot
  have root {v : ℕ} (hv : v∈roots d b c) :
      (v:ZMod d)^2+(b:ZMod d)*v+c=0 := by
    have eq:= (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (mem_filter.mp hv).2
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast] using eq
  let a:=((2*(u:ZMod d)+b):ZMod d).val
  have ac : (a:ZMod d)=2*(u:ZMod d)+b:=ZMod.natCast_zmod_val ..
  have mapped : (roots d b c).card≤(shifts d a).card := by
    apply card_le_card_of_injOn (s:=roots d b c) (t:=shifts d a) (fun v : ℕ=>((v:ZMod d)-u).val)
    · intro v hv
      refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),?_⟩
      apply (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp
      rw [Nat.cast_mul,Nat.cast_add,ZMod.natCast_zmod_val,ac]
      linear_combination root hv - root hu
    · intro v hv w hw eq
      have h : (v:ZMod d)-u=(w:ZMod d)-u:=ZMod.val_injective d eq
      exact ((ZMod.natCast_eq_natCast_iff ..).mp (sub_left_inj.mp h)).eq_of_lt_of_lt
        (mem_range.mp (mem_filter.mp hv).1) (mem_range.mp (mem_filter.mp hw).1)
  refine ⟨a,mapped,?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  simp only [Int.cast_sub,Int.cast_pow,Int.cast_natCast,Int.cast_mul,Int.cast_ofNat,ac]
  linear_combination 4*root hu

/-- Each divisor of the modulus costs at most the largest t for which
t² divides both the modulus and the discriminant. -/
theorem bound_of_square_divisors {d B : ℕ} (dp : 0<d) (b c : ℤ)
    (limit : ∀ t : ℕ, t^2∣d.gcd (b^2-4*c).natAbs → t≤B) :
    (roots d b c).card≤d.divisors.card*B := by
  by_cases filled : (roots d b c).Nonempty
  · obtain ⟨a,mapped,disc⟩:=translated dp b c filled
    exact mapped.trans (shifted_bound dp _ disc limit)
  · rw [not_nonempty_iff_eq_empty.mp filled,card_empty]; exact Nat.zero_le _

/-- A bound independent of both coefficients, with one gcd per divisor. -/
theorem divisor_sum {d : ℕ} (dp : 0<d) (b c : ℤ) :
    (roots d b c).card≤∑ k∈d.divisors,k.gcd (d/k) := by
  by_cases filled : (roots d b c).Nonempty
  · obtain ⟨a,mapped,_⟩:=translated dp b c filled
    have maps : Set.MapsTo (d.gcd ·) (shifts d a : Finset ℕ) d.divisors :=
      fun z _=>Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,dp.ne'⟩
    rw [card_eq_sum_card_fiberwise maps] at mapped
    exact mapped.trans (sum_le_sum fun k hk=>fiber dp (Nat.mem_divisors.mp hk).1)
  · rw [not_nonempty_iff_eq_empty.mp filled,card_empty]; exact Nat.zero_le _

/-- The constant is one, with a floor on the square root and no parity restriction. -/
theorem bound {d : ℕ} (dp : 0<d) (b c : ℤ) :
    (roots d b c).card≤d.divisors.card*(d.gcd (b^2-4*c).natAbs).sqrt :=
  bound_of_square_divisors dp b c fun _ h=>Nat.le_sqrt'.mpr (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ dp) h)

/-- Squarefree discriminants pay just the divisor count, even when some
prime factors of the discriminant divide the modulus. -/
theorem squarefree {d : ℕ} (dp : 0<d) {b c : ℤ} (sf : Squarefree (b^2-4*c).natAbs) :
    (roots d b c).card≤d.divisors.card := by
  simpa only [mul_one] using bound_of_square_divisors (B:=1) dp b c (fun t h=>by
    have H:=sf t (by simpa only [←sq] using h.trans (Nat.gcd_dvd_right ..))
    rw [Nat.isUnit_iff] at H; omega)

end PrimeFactors.MonicQuadraticRootCount
