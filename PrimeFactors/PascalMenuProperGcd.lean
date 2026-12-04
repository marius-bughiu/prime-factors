import PrimeFactors.PascalTwoSidedMenu

/-! A positive two-sided Pascal menu below p² returns the smaller prime
itself when scanned in ascending scale, falling before rising. -/
namespace PrimeFactors.PascalMenuProperGcd

open PascalTwoSidedThreshold PascalTwoSidedMenu
open private PrimeFactors.PascalTwoSidedMenu.shares from PrimeFactors.PascalTwoSidedMenu

def falling (n a k : ℕ) := (a*n-1).choose k
def rising (n a k : ℕ) := (a*n+k).choose k

private theorem smaller_distance {p q k d : ℕ} (lt : p<q) (short : k<p^2)
    (hit : q*d≤k) : d<p := by
  apply Nat.lt_of_mul_lt_mul_left (a:=q)
  calc q*d ≤ k := hit
       _ < p*p := by simpa [pow_two] using short
       _ ≤ q*p := Nat.mul_le_mul_right p lt.le

/-- A larger-prime falling hit forces a smaller-prime rising hit at a
strictly smaller scale. -/
theorem falling_reflection {p q a k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lt : p<q) (ap : 0<a) (small : a<p) (short : k<p^2)
    (hit : q ∣ falling (p*q) a k) :
    ∃ b, 0<b ∧ b<a ∧ p ∣ rising (p*q) b k := by
  let d := a*p%q
  let b := a*p/q
  have above := short.trans (Nat.pow_lt_pow_left lt (by decide : 2≠0))
  have pos : 0<d := scale_live hq hp lt.ne' ap (small.trans lt)
  have cut : q*d≤k := by
    rwa [falling, show a*(p*q)=q*(a*p) by ring, minus hq pos above] at hit
  have dp := smaller_distance lt short cut
  have rep : b*q+d=a*p := by
    simpa only [b,d,Nat.mul_comm _ q,Nat.add_comm] using Nat.mod_add_div (a*p) q
  have bp : 0<b := by
    apply Nat.pos_of_ne_zero
    intro bz
    rw [bz, zero_mul, zero_add] at rep
    have := Nat.le_mul_of_pos_left p ap
    omega
  have ba : b<a := (Nat.div_lt_iff_lt_mul hq.pos).mpr (Nat.mul_lt_mul_of_pos_left lt ap)
  have rem := Nat.mod_lt (b*q) hp.pos
  have sum := congrArg (· % p) rep
  change (b*q+d)%p=(a*p)%p at sum
  rw [Nat.add_mod, Nat.mod_eq_of_lt dp, Nat.mul_mod_left] at sum
  have distance : p-b*q%p = d := by
    by_cases carry : p≤b*q%p+d
    · rw [Nat.mod_eq_sub_mod carry, Nat.mod_eq_of_lt (by omega)] at sum
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at sum
      omega
  refine ⟨b,bp,ba,?_⟩
  rw [rising,show b*(p*q)=p*(b*q) by ring, plus hp short, distance]
  exact (Nat.mul_le_mul_right d lt.le).trans cut

/-- A larger-prime rising hit forces a smaller-prime falling hit at a
scale no larger than the original one. Only scale one can require a hit
at its own scale. -/
theorem rising_reflection {p q a k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lt : p<q) (ap : 0<a) (small : a<p) (short : k<p^2)
    (hit : q ∣ rising (p*q) a k) :
    ∃ b, 0<b ∧ b≤a ∧ (b<a ∨ a=1) ∧ p ∣ falling (p*q) b k := by
  let d := q-a*p%q
  let b := a*p/q+1
  have above := short.trans (Nat.pow_lt_pow_left lt (by decide : 2≠0))
  have pos : 0<d := Nat.sub_pos_of_lt (Nat.mod_lt _ hq.pos)
  have cut : q*d≤k := by
    rwa [rising, show a*(p*q)=q*(a*p) by ring, plus hq above] at hit
  have dp := smaller_distance lt short cut
  have ba : b≤a := (Nat.div_lt_iff_lt_mul hq.pos).mpr (Nat.mul_lt_mul_of_pos_left lt ap)
  have rep := Nat.mod_add_div (a*p) q
  have eq : a*p+d=b*q := by
    simp only [d,b,Nat.add_mul,one_mul]
    rw [Nat.mul_comm q] at rep
    have := Nat.mod_lt (a*p) hq.pos
    omega
  have rem := congrArg (· % p) eq
  change (a*p+d)%p=(b*q)%p at rem
  rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_eq_of_lt dp, Nat.mod_eq_of_lt dp] at rem
  have live := scale_live hp hq lt.ne (Nat.succ_pos _) (ba.trans_lt small)
  have hitB : p ∣ falling (p*q) b k := by
    rw [falling, show b*(p*q)=p*(b*q) by ring, minus hp live short, ←rem]
    exact (Nat.mul_le_mul_right d lt.le).trans cut
  rcases lt_or_eq_of_le ba with earlier | same
  · exact ⟨b,Nat.succ_pos _,ba,Or.inl earlier,hitB⟩
  · have gap : d = a*(q-p) := by
      rw [same] at eq
      rw [Nat.mul_sub_left_distrib]
      omega
    have le : q-p ≤ d := gap ▸ Nat.le_mul_of_pos_left (q-p) ap
    have narrow := le.trans_lt dp
    have qr : q%p=q-p := by
      conv_lhs => rw [show q = (q-p)+p by omega]
      rw [Nat.add_mod_right,Nat.mod_eq_of_lt narrow]
    refine ⟨1,by decide,ap,by omega,?_⟩
    rw [falling,one_mul,minus hp (by rw [qr]; omega) short,qr]
    exact (Nat.mul_le_mul_left p le).trans ((Nat.mul_le_mul_right d lt.le).trans cut)

private theorem gcd_eq_p {p q v : ℕ} (hq : q.Prime) (hit : p ∣ v) (miss : ¬ q ∣ v) :
    v.gcd (p*q) = p := by
  obtain ⟨m,rfl⟩ := hit
  have cop : m.Coprime q :=
    (hq.coprime_iff_not_dvd.mpr (fun dv => miss (dv.trans (dvd_mul_left m p)))).symm
  rw [Nat.gcd_mul_left, cop.gcd_eq_one, mul_one]

/-- At every positive column below p² the first gcd greater than one is p
when scales are visited in ascending order and the falling entry is read
before the rising entry. The previous scales have two unit gcds. -/
theorem first_nonunit {p q B k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lt : p<q) (budget : B<p) (short : k<p^2) (positive : seen (p*q) B k) :
    ∃ a, 0<a ∧ a≤B ∧
      (∀ b, 0<b → b<a → (falling (p*q) b k).gcd (p*q)=1 ∧
        (rising (p*q) b k).gcd (p*q)=1) ∧
      ((falling (p*q) a k).gcd (p*q)=p ∨
        ((falling (p*q) a k).gcd (p*q)=1 ∧ (rising (p*q) a k).gcd (p*q)=p)) := by
  classical
  let n := p*q
  let active a := 0<a ∧ a≤B ∧
    (1 < (falling n a k).gcd n ∨ 1 < (rising n a k).gcd n)
  have existsActive : ∃ a, active a := positive
  let a := Nat.find existsActive
  obtain ⟨ap,ab,current⟩ := Nat.find_spec existsActive
  have np : 0<n := Nat.mul_pos hp.pos hq.pos
  have gt {v : ℕ} (hit : p ∣ v ∨ q ∣ v) : 1 < v.gcd n :=
    (PrimeFactors.PascalTwoSidedMenu.shares hp hq).mpr hit
  have clear {b : ℕ} (bp : 0<b) (ba : b<a) :
      (falling n b k).gcd n=1 ∧ (rising n b k).gcd n=1 := by
    have prev := Nat.find_min existsActive ba
    have bb := ba.le.trans ab
    have fpos := Nat.gcd_pos_of_pos_right (falling n b k) np
    have rpos := Nat.gcd_pos_of_pos_right (rising n b k) np
    change ¬(0<b ∧ b≤B ∧ (_ ∨ _)) at prev
    omega
  have noQ : ¬ q ∣ falling n a k := by
    intro hit
    obtain ⟨b,bp,ba,pHit⟩ := falling_reflection hp hq lt ap (ab.trans_lt budget) short hit
    have earlier := gt (Or.inl pHit)
    rw [(clear bp ba).2] at earlier
    omega
  refine ⟨a,ap,ab,fun b bp ba => clear bp ba,?_⟩
  by_cases f : 1 < (falling n a k).gcd n
  · exact Or.inl (gcd_eq_p hq (((PrimeFactors.PascalTwoSidedMenu.shares hp hq).mp f).resolve_right noQ) noQ)
  · have one : (falling n a k).gcd n=1 := by
      have := Nat.gcd_pos_of_pos_right (falling n a k) np
      omega
    have miss : ¬q ∣ rising n a k := by
      intro qHit
      obtain ⟨b,bp,ba,_,pHit⟩ := rising_reflection hp hq lt ap (ab.trans_lt budget) short qHit
      have earlier := gt (Or.inl pHit)
      rcases lt_or_eq_of_le ba with smaller | same
      · rw [(clear bp smaller).1] at earlier
        omega
      · rw [same] at earlier
        exact f earlier
    have rhit := current.resolve_left f
    exact Or.inr ⟨one,gcd_eq_p hq (((PrimeFactors.PascalTwoSidedMenu.shares hp hq).mp rhit).resolve_right miss) miss⟩

end PrimeFactors.PascalMenuProperGcd
