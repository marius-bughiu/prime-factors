import PrimeFactors.NegativeEightTamePair
import PrimeFactors.NegativeEightFloorParity
import PrimeFactors.JacobiEighthParity

/-! # The seventh bit of the two finite Bernoulli gaps

Modulo two the tame symbol is supported on integers coprime to the two
primes. The weighted sum along a progression therefore has an elementary
inclusion–exclusion expansion. -/

namespace PrimeFactors.NegativeEightSeventhBit

open Finset NegativeEightTamePair NegativeEightFloorParity NegativeEightMoments
open private PrimeFactors.EighthClassNumberTransform.blocks from PrimeFactors.EighthClassNumberTransform
open private PrimeFactors.JacobiEighthParity.symbol_parity from PrimeFactors.JacobiEighthParity
open private PrimeFactors.NegativeEightFloorParity.selected PrimeFactors.NegativeEightFloorParity.selected_card
  from PrimeFactors.NegativeEightFloorParity

private abbrev Bit := ZMod 2

private noncomputable def flag (m a : ℕ) : Bit := if m∣a then 1 else 0
private noncomputable def hit (m n j : ℕ) : Bit :=
  ∑ t∈range n,(t:Bit)*flag m (j+512*t)
private noncomputable def mass (n : ℕ) : Bit := ∑ t∈range n,(t:Bit)

private theorem odd_bit {m : ℕ} (odd : Odd m) : (m:Bit)=1 := by
  have h := (ZMod.natCast_eq_natCast_iff m 1 2).mpr (Nat.odd_iff.mp odd)
  simpa using h

private theorem sieve {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (x : ℕ) :
    (jacobiSym x (p*q):Bit)=1+flag p x+flag q x+flag (p*q) x := by
  have cop := (Nat.coprime_primes pp qp).mpr ne
  have both : p*q∣x ↔ p∣x ∧ q∣x := ⟨fun h => ⟨dvd_trans (dvd_mul_right p q) h,
    dvd_trans (dvd_mul_left q p) h⟩,fun h => cop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  have unit : x.Coprime (p*q) ↔ ¬p∣x ∧ ¬q∣x := by
    rw [Nat.coprime_mul_iff_right,(show x.Coprime p ↔ p.Coprime x from Nat.coprime_comm),
      (show x.Coprime q ↔ q.Coprime x from Nat.coprime_comm),
      pp.coprime_iff_not_dvd,qp.coprime_iff_not_dvd]
  have s := PrimeFactors.JacobiEighthParity.symbol_parity (Nat.mul_ne_zero pp.ne_zero qp.ne_zero) x
  by_cases a : p∣x <;> by_cases b : q∣x <;> simp [flag,unit,both,a,b] at s ⊢ <;> rw [s] <;> decide

private theorem split_weight {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (j : ℕ) :
    (weight (p*q) j:Bit)=mass (p*q)+hit p (p*q) j+hit q (p*q) j+hit (p*q) (p*q) j := by
  simp only [weight,weightAt,mass,hit,Int.cast_sum,Int.cast_mul,Int.cast_natCast,sieve pp qp ne,
    mul_add,mul_one,sum_add_distrib]

private theorem blocks_bit (l m : ℕ) (f : ℕ → Bit) :
    ∑ a∈range (l*m),f a=∑ s∈range m,∑ k∈range l,f (s+k*m) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.succ_mul,sum_range_add,ih]
    simp only [sum_range_succ,sum_add_distrib,add_comm (l*m)]

/-- Along m*l entries, the single residue that contributes is the small
integer floor(m (v j mod 512)/512). The other terms are independent of j. -/
private theorem hit_floor {m l v j : ℕ} (mo : Odd m) (lo : Odd l)
    (inv : v*m≡1 [MOD 512]) (small : j<512) :
    hit m (m*l) j=(m*(v*j%512)/512:ℕ)+mass l := by
  let k := v*j%512
  let r := m*k/512
  have reduced : m*k≡j [MOD 512] := ((Nat.mod_modEq (v*j) 512).mul_left m).trans
    (by simpa only [←Nat.mul_assoc,Nat.mul_comm v m,one_mul] using inv.mul_right j)
  have representative : m*k%512=j := Eq.trans (show m*k%512=j%512 from reduced) (Nat.mod_eq_of_lt small)
  have exactRow : j+512*r=m*k := by simpa only [r,←representative] using Nat.mod_add_div (m*k) 512
  have fit : r<m := (Nat.div_lt_iff_lt_mul (by decide : 0<512)).mpr
    (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt (v*j) (by decide : 0<512)) mo.pos)
  have cop : m.Coprime 512 := (Nat.coprime_two_right.mpr mo).pow_right 9
  have unique (s : ℕ) (hs : s<m) : m∣j+512*s ↔ s=r := by
    constructor
    · intro h
      have known : m∣j+512*r := ⟨k,exactRow⟩
      have eq := (Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr known).symm
      exact (Nat.ModEq.cancel_left_of_coprime cop (eq.add_left_cancel' j)).eq_of_lt_of_lt hs fit
    · rintro rfl; exact ⟨k,exactRow⟩
  have stable (s k : ℕ) : flag m (j+512*(s+k*m))=flag m (j+512*s) := by
    have e : j+512*(s+k*m)=j+512*s+m*(512*k) := by ring
    simp [flag,e,Nat.dvd_add_left (dvd_mul_right m (512*k))]
  unfold hit
  rw [Nat.mul_comm m l,blocks_bit]
  calc
    _ = ∑ s∈range m,if s=r then (s:Bit)+mass l else 0 := by
      apply sum_congr rfl
      intro s hs
      simp_rw [stable,Nat.cast_add,Nat.cast_mul,odd_bit mo,mul_one]
      by_cases sr : s=r
      · simp only [flag,if_pos ((unique _ (mem_range.mp hs)).mpr sr),if_pos sr,mul_one,sum_add_distrib]
        simp [mass,odd_bit lo]
      · simp [flag,if_neg ((unique _ (mem_range.mp hs)).not.mpr sr),sr]
    _ = _ := by simp [mem_range.mpr fit,r,k]

/-- The parity of the tame first moment on the two dyadic classes. -/
noncomputable def trace (n : ℕ) : ℤ := ∑ j∈PrimeFactors.NegativeEightFloorParity.selected 1, weight n j

theorem trace_bit {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (po : Odd p) (qo : Odd q)
    (same : p%8=q%8) : (trace (p*q):Bit)=(((p%8)^2/8:ℕ):Bit) := by
  obtain ⟨vp,ip⟩ := inverse_exists po
  obtain ⟨vq,iq⟩ := inverse_exists qo
  obtain ⟨vn,iv⟩ := inverse_exists (po.mul qo)
  rw [←inverse_bit po qo same ip iq iv]
  have row (j : ℕ) (hj : j∈PrimeFactors.NegativeEightFloorParity.selected 1) :
      (weight (p*q) j:Bit)=(mass (p*q)+mass q+mass p+mass 1)+
        (p*(vp*j%512)/512:ℕ)+(q*(vq*j%512)/512:ℕ)+((p*q)*(vn*j%512)/512:ℕ) := by
    have cap := mem_range.mp (mem_filter.mp hj).1
    rw [split_weight pp qp ne,hit_floor po qo ip (by omega)]
    have hq := hit_floor qo po iq (j:=j) (by omega)
    have hn := hit_floor (po.mul qo) (by decide : Odd 1) iv (j:=j) (by omega)
    rw [Nat.mul_comm q p] at hq
    simp only [Nat.mul_one] at hn
    rw [hq,hn]
    abel
  unfold trace inverseReading
  push_cast
  rw [sum_congr rfl (fun j hj => row j hj)]
  simp only [sum_add_distrib,sum_const,PrimeFactors.NegativeEightFloorParity.selected_card 1 (by decide)]
  simp only [show (64:ℕ)=32*2 by decide,mul_smul,CharTwo.two_nsmul,smul_zero,zero_add,add_zero]

open private PrimeFactors.NegativeEightTamePair.split_sum PrimeFactors.NegativeEightTamePair.weight_neg
  PrimeFactors.NegativeEightTamePair.expression PrimeFactors.NegativeEightTamePair.refinement
  PrimeFactors.NegativeEightTamePair.anti4 PrimeFactors.NegativeEightTamePair.anti8
  PrimeFactors.NegativeEightTamePair.anti_twist PrimeFactors.NegativeEightTamePair.c4_period
  PrimeFactors.NegativeEightTamePair.c8_period from PrimeFactors.NegativeEightTamePair

private noncomputable def rowCondition (c : ℕ → ℤ) (j : ℕ) : Prop :=
  c (512-j)= -c j ∧ 128∣c j*((j:ℤ)^8+((512-j:ℕ):ℤ)^8-2)-64*(lane 1 j:ℤ)

private noncomputable instance (c : ℕ → ℤ) (j : ℕ) : Decidable (rowCondition c j) := by
  unfold rowCondition; infer_instance

private theorem local_table : ∀ i : Fin 256, rowCondition c4 (i.val+1) ∧
    rowCondition c8 (i.val+1) := by decide +kernel

private theorem measure_trace {n : ℕ} (one : n%8=1) (ns : ¬IsSquare n) {c : ℕ → ℤ}
    (z0 : c 0=0) (zm : c 256=0) (rows : ∀ i : Fin 256,rowCondition c (i.val+1)) :
    128∣NegativeEightTamePair.measure n c-64*trace n := by
  let w (j : ℕ) := (lane 1 j:ℤ)*weight n j
  have zero : w 0=0 := by simp [w,lane]
  have middle : w 256=0 := by simp [w,lane]
  have reindex : trace n=∑ i∈range 256,w (i+1) := by
    unfold trace PrimeFactors.NegativeEightFloorParity.selected
    rw [sum_filter]
    have slide := sum_range_succ' w 256
    rw [sum_range_succ,zero,middle,add_zero,add_zero] at slide
    rw [←slide]
    apply sum_congr rfl
    intro j _
    dsimp only [w,lane]
    split_ifs <;> simp
  unfold NegativeEightTamePair.measure
  rw [PrimeFactors.NegativeEightTamePair.split_sum _ (by simp [z0]) (by simp [zm]),reindex,
    mul_sum,←sum_sub_distrib]
  apply dvd_sum
  intro i hi
  let j:=i+1
  have fit := mem_range.mp hi
  obtain ⟨mirror,cell⟩ := rows ⟨i,fit⟩
  change _∣c j*weight n j*((j:ℤ)^8-1)+c (512-j)*weight n (512-j)*(((512-j:ℕ):ℤ)^8-1)-
    64*((lane 1 j:ℤ)*weight n j)
  rw [mirror,PrimeFactors.NegativeEightTamePair.weight_neg one ns (by dsimp [j]; omega)]
  convert dvd_mul_of_dvd_right cell (weight n j) using 1
  ring

private theorem read_gap {n : ℕ} (one : n%8=1) (ns : ¬IsSquare n) {c : ℕ → ℤ}
    (period : ∀ j t,c (j+512*t)=c j) (z0 : c 0=0) (zm : c 256=0)
    (rows : ∀ i : Fin 256,rowCondition c (i.val+1)) {b : ℕ} (encoded : (trace n:Bit)=(b:Bit)) :
    Delta 7 (gap (512*n) (twist n c)) (64*(b:ℚ)) := by
  have odd : Odd n := Nat.odd_iff.mpr (by omega)
  obtain ⟨u,hu⟩ := PrimeFactors.NegativeEightTamePair.expression odd ns c period
  obtain ⟨a,ha⟩ := measure_trace one ns z0 zm rows
  have same : (trace n:Bit)=((b:ℤ):Bit) := by simpa using encoded
  obtain ⟨e,he⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff ..).mp same)
  obtain ⟨f,hf⟩ := (show Odd (n:ℤ) by exact_mod_cast odd)
  have nplus : (1+(n:ℤ))=2*(f+1) := by omega
  have hq : (NegativeEightTamePair.measure n c:ℚ)-64*trace n=128*a := by exact_mod_cast ha
  have hq' : (b:ℚ)-(trace n:ℚ)=2*e := by exact_mod_cast he
  have hn : (1+(n:ℚ))=2*(f+1) := by exact_mod_cast nplus
  refine ⟨2*u-45*a+45*e-45*(b:ℤ)*(f+1),45*(n:ℤ),(by exact (by decide : Odd (45:ℤ)).mul (by exact_mod_cast odd)),?_⟩
  push_cast
  rw [mul_sub,hu]
  linear_combination (-45)*hq + 2880*hq' - 2880*(b:ℚ)*hn

/-- The actual binary digit, equal to one on the two nonsquare classes
for 2 and zero on the other two odd classes. -/
def residueBit (p : ℕ) : ℕ := if p%8=3 ∨ p%8=5 then 1 else 0

private theorem digit {p : ℕ} (odd : Odd p) :
    (((p%8)^2/8:ℕ):Bit)=(residueBit p:Bit) := by
  have tab : ∀ i : Fin 8, Odd i.val →
      ((i.val^2/8:ℕ):Bit)=((if i.val=3 ∨ i.val=5 then 1 else 0 : ℕ):Bit) := by decide
  exact tab ⟨p%8,Nat.mod_lt _ (by decide)⟩ (Nat.odd_iff.mpr
    ((Nat.mod_mod_of_dvd p (by decide : 2∣8)).trans (Nat.odd_iff.mp odd)))

/-- At each native period the seventh bit is the parity of the square
of the common residue divided by eight. The analytic identification
with L-values and ordinary class numbers is separate. -/
theorem native_gap_bit {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : Odd p) (qo : Odd q) (one : p*q%8=1) :
    let n:=p*q
    let b:=residueBit p
    Delta 7 (gap (4*n) (twist n c4)) (64*(b:ℚ)) ∧
      Delta 7 (gap (8*n) (twist n c8)) (64*(b:ℚ)) := by
  have cop := (Nat.coprime_primes pp qp).mpr ne
  have sf := (Nat.squarefree_mul cop).mpr ⟨pp.squarefree,qp.squarefree⟩
  have ns : ¬IsSquare (p*q) := by
    rintro ⟨a,eq⟩
    have h := sf a ⟨1,by simp [eq]⟩
    have small : a=1 := Nat.isUnit_iff.mp h
    have large := Nat.le_mul_of_pos_right p qp.pos
    rw [small] at eq
    have := pp.one_lt
    omega
  have same : p%8=q%8 := by
    have tab : ∀ x y : Fin 8,(x.val*y.val)%8=1 → x=y := by decide
    have h := tab ⟨p%8,Nat.mod_lt _ (by decide)⟩ ⟨q%8,Nat.mod_lt _ (by decide)⟩
      (by simpa only [←Nat.mul_mod] using one)
    exact congrArg Fin.val h
  have parity := (trace_bit pp qp ne po qo same).trans (digit po)
  obtain ⟨p4,z4⟩ := PrimeFactors.NegativeEightTamePair.anti_twist (PrimeFactors.NegativeEightTamePair.anti4 one)
  obtain ⟨p8,z8⟩ := PrimeFactors.NegativeEightTamePair.anti_twist (PrimeFactors.NegativeEightTamePair.anti8 one)
  have r4 := PrimeFactors.NegativeEightTamePair.refinement p4 z4 7
  have r8 := PrimeFactors.NegativeEightTamePair.refinement p8 z8 6
  rw [show 2^7*(2*(2*(p*q)))=512*(p*q) by ring,show 2*(2*(p*q))=4*(p*q) by ring] at r4
  rw [show 2^6*(2*(4*(p*q)))=512*(p*q) by ring,show 2*(4*(p*q))=8*(p*q) by ring] at r8
  dsimp only
  rw [←r4,←r8]
  exact ⟨read_gap one ns PrimeFactors.NegativeEightTamePair.c4_period (by decide) (by decide)
    (fun i => (local_table i).1) parity,
    read_gap one ns PrimeFactors.NegativeEightTamePair.c8_period (by decide) (by decide)
    (fun i => (local_table i).2) parity⟩

end PrimeFactors.NegativeEightSeventhBit
