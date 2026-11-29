import PrimeFactors.ThetaResidues
import Mathlib.Tactic

/-! # One additive reading for the unordered odd residues modulo eight

The product class is public. The second coordinate adds the same fixed weight
of each factor class in a cyclic group. Seven is the smallest possible modulus.
Allowing the weight function itself to depend on the product class reduces this
minimum to five. -/

namespace PrimeFactors.WeightedDivisorResidueCode

open Finset

/-- The ten unordered pairs of odd classes, written in increasing order. -/
def labels : List (ℕ × ℕ) :=
  [(1,1),(1,3),(1,5),(1,7),(3,3),(3,5),(3,7),(5,5),(5,7),(7,7)]

/-- A table of natural representatives for the four weights. -/
def weights (a b c d r : ℕ) : ℕ :=
  if r=1 then a else if r=3 then b else if r=5 then c else if r=7 then d else 0

def weight := weights 0 1 2 4

def reading (m : ℕ) (w : ℕ → ℕ) (z : ℕ × ℕ) : ℕ × ℕ :=
  ((z.1*z.2)%8, (w z.1 + w z.2)%m)

/-- Distinct labels must have different readings, using the same weights in each row. -/
abbrev Separates (m : ℕ) (w : ℕ → ℕ) :=
  (labels.map (reading m w)).Nodup

theorem seven_separates : Separates 7 weight := by decide +kernel

/-- Look up the sorted classes. An inconsistent reading has no entry. -/
def decode (productClass code : ℕ) : Option (ℕ × ℕ) :=
  labels.find? (fun z => reading 7 weight z == (productClass,code))

private theorem decode_table : ∀ i j : Fin 8, i.val%2=1 → j.val%2=1 →
    decode ((i.val*j.val)%8) ((weight i.val + weight j.val)%7) =
      some (min i.val j.val, max i.val j.val) := by decide +kernel

theorem decode_odd {p q : ℕ} (po : Odd p) (qo : Odd q) :
    decode ((p*q)%8) ((weight (p%8) + weight (q%8))%7) =
      some (min (p%8) (q%8), max (p%8) (q%8)) := by
  obtain ⟨a,ha⟩ := po
  obtain ⟨b,hb⟩ := qo
  rw [Nat.mul_mod]
  exact decode_table ⟨p%8,Nat.mod_lt _ (by decide)⟩ ⟨q%8,Nat.mod_lt _ (by decide)⟩
    (by dsimp; omega) (by dsimp; omega)

private theorem reduce_weights (m : ℕ) (w : ℕ → ℕ) :
    labels.map (reading m (weights (w 1%m) (w 3%m) (w 5%m) (w 7%m))) =
      labels.map (reading m w) := by
  simp [labels,reading,weights,Nat.mod_add_mod,Nat.add_mod_mod]

/-- For the even moduli through six, doubling produces at most three values.
Modulo five, four different weights omit one residue. Reflecting about the
omitted residue pairs the four occupied weights into two equal sums, and the
two complementary pairs of distinct classes have equal product modulo eight.
The finite verification covers all weight choices, including repeated weights. -/
private theorem small_tables : ∀ k : Fin 6, ∀ a b c d : Fin (k.val+1),
    ¬ Separates (k.val+1) (weights a.val b.val c.val d.val) := by
  decide +kernel

theorem seven_minimal {m : ℕ} (pos : 0<m) (w : ℕ → ℕ) (h : Separates m w) : 7≤m := by
  by_contra! small
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  let r (i : ℕ) : Fin (k+1) := ⟨w i%(k+1),Nat.mod_lt _ (by omega)⟩
  apply small_tables ⟨k,by omega⟩ (r 1) (r 3) (r 5) (r 7)
  change (labels.map (reading (k+1) (weights _ _ _ _))).Nodup
  rw [show weights (r 1).val (r 3).val (r 5).val (r 7).val =
    weights (w 1%(k+1)) (w 3%(k+1)) (w 5%(k+1)) (w 7%(k+1)) by rfl,reduce_weights]
  exact h

/-- All ten labels occur at products of two distinct odd primes at most 43. -/
theorem prime_witnesses : ∀ z ∈ labels, ∃ p ∈ [3,5,7,17], ∃ q ∈ [23,29,41,43],
    Nat.Prime p ∧ Nat.Prime q ∧ p<q ∧ (p%8,q%8)=z := by decide +kernel

/-- With product-dependent weights only the diagonal row needs four codes. -/
def adaptiveWeight (productClass r : ℕ) : ℕ :=
  if productClass=1 then weights 0 1 2 3 r else weights 1 0 0 0 r

abbrev AdaptiveSeparates (m : ℕ) (w : ℕ → ℕ → ℕ) :=
  (labels.map (fun z => reading m (w ((z.1*z.2)%8)) z)).Nodup

theorem five_adaptive : AdaptiveSeparates 5 adaptiveWeight := by decide +kernel

private def diagonal : List (ℕ×ℕ) := [(1,1),(3,3),(5,5),(7,7)]

private def doubles (m a b c d : ℕ) : List (ℕ×ℕ) :=
  [(1,(a+a)%m),(1,(b+b)%m),(1,(c+c)%m),(1,(d+d)%m)]

private theorem few_doubles : ∀ k : Fin 4, ∀ a b c d : Fin (k.val+1),
    ¬ (doubles (k.val+1) a.val b.val c.val d.val).Nodup := by decide +kernel

theorem five_adaptive_minimal {m : ℕ} (pos : 0<m) (w : ℕ → ℕ → ℕ)
    (h : AdaptiveSeparates m w) : 5≤m := by
  by_contra! small
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  let r (i : ℕ) : Fin (k+1) := ⟨w 1 i%(k+1),Nat.mod_lt _ (by omega)⟩
  have sub : List.Sublist diagonal labels := by decide +kernel
  have hd := h.sublist (sub.map (fun z => reading (k+1) (w ((z.1*z.2)%8)) z))
  apply few_doubles ⟨k,by omega⟩ (r 1) (r 3) (r 5) (r 7)
  simpa [diagonal,doubles,reading,r,Nat.mod_add_mod,Nat.add_mod_mod] using hd

/-- Every smaller fixed additive reading collides even when the test data are
     restricted to the ten genuine prime products in `prime_witnesses`. -/
theorem small_collision {m : ℕ} (pos : 0<m) (small : m<7) (w : ℕ → ℕ) :
    ∃ x ∈ labels, ∃ y ∈ labels, reading m w x=reading m w y ∧ x≠y := by
  by_contra! injective
  have nd : Separates m w := (List.nodup_map_iff_inj_on (by decide +kernel : labels.Nodup)).mpr
    (fun x hx y hy eq => injective x hx y hy eq)
  exact (Nat.not_le_of_lt small) (seven_minimal pos w nd)

/-- Raw divisor coefficient. Its difference from the desired weight sum at pq
is exactly the known weight of its product class. -/
noncomputable def divisorWeight (N : ℕ) : ℕ := ∑ d ∈ N.divisors, weight (d%8)

open private PrimeFactors.mem_semiprime_divisors from PrimeFactors.ThetaResidues

theorem divisor_weight_product {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q) :
    divisorWeight (p*q) = weight (p%8) + weight (q%8) + weight ((p*q)%8) := by
  have divs : (p*q).divisors = {1,p,q,p*q} := by
    ext d
    simp only [PrimeFactors.mem_semiprime_divisors hp hq,mem_insert,mem_singleton]
  have p_lt : p<p*q := by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
  have q_lt : q<p*q := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hq.pos
  have pq_gt := hp.one_lt.trans p_lt
  simp [divisorWeight,divs,hp.ne_one.symm,hq.ne_one.symm,pq_gt.ne,ne,p_lt.ne,q_lt.ne,
    show weight (1%8) = 0 by decide,Nat.add_assoc]

/-- Cumulative weighted divisor sum. -/
noncomputable def prefixValue (D : ℕ) : ℕ := ∑ n ∈ Icc 1 D, divisorWeight n

/-- The two prefix residues are sufficient. Adding fourteen before subtracting
keeps the representative nonnegative for every possible prefix residue. -/
def prefixCode (N before after : ℕ) : ℕ :=
  (after%7 + 14 - before%7 - weight (N%8))%7

theorem decode_prefix {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (po : Odd p) (qo : Odd q) :
    decode ((p*q)%8) (prefixCode (p*q) (prefixValue (p*q-1)) (prefixValue (p*q))) =
      some (min (p%8) (q%8),max (p%8) (q%8)) := by
  have pos := Nat.mul_pos hp.pos hq.pos
  have step := sum_Icc_succ_top (by omega : 1 ≤ p*q-1+1) divisorWeight
  rw [show p*q-1+1=p*q by omega] at step
  change prefixValue (p*q) = prefixValue (p*q-1) + divisorWeight (p*q) at step
  rw [divisor_weight_product hp hq ne] at step
  have wb : weight ((p*q)%8) ≤ 4 := by
    have t : ∀ x : Fin 8, weight x.val ≤ 4 := by decide +kernel
    exact t ⟨(p*q)%8,Nat.mod_lt _ (by decide)⟩
  rw [show prefixCode (p*q) (prefixValue (p*q-1)) (prefixValue (p*q)) =
    (weight (p%8)+weight (q%8))%7 by unfold prefixCode; omega]
  exact decode_odd po qo

/-- Partial sum of the weights. The weights on every complete period add to seven. -/
def axis (t : ℕ) : ℕ := (t+5)/8 + 2*((t+3)/8) + 4*((t+1)/8)

private theorem axis_total (t : ℕ) : (∑ d ∈ Icc 1 t, weight (d%8)) = axis t := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    rw [sum_Icc_succ_top (by omega : 1≤t+1),ih]
    generalize hr : (t+1)%8 = r
    have bound : r<8 := hr ▸ Nat.mod_lt _ (by decide)
    interval_cases r <;> simp [axis,weight,weights] <;> omega

/-- The prefix as a weighted sum of floor quotients. -/
theorem columns (D : ℕ) : prefixValue D = ∑ d∈Ioc 0 D, weight (d%8)*(D/d) := by
  have row (n : ℕ) (hn : n∈Icc 1 D) :
      divisorWeight n = ∑ d∈Ioc 0 D, if d∣n then weight (d%8) else 0 := by
    obtain ⟨pos,top⟩ := mem_Icc.mp hn
    have eq : (Ioc 0 D).filter (fun d => d∣n) = n.divisors := by
      ext d
      simp only [mem_filter,mem_Ioc,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,by omega⟩,fun h =>
        ⟨⟨Nat.pos_of_dvd_of_pos h.1 pos,(Nat.le_of_dvd pos h.1).trans top⟩,h.1⟩⟩
    rw [←sum_filter,eq,divisorWeight]
  rw [prefixValue,sum_congr rfl row,sum_comm]
  apply sum_congr rfl
  intro d _
  rw [←sum_filter,Nat.Icc_succ_left 0 D,sum_const,Nat.Ioc_filter_dvd_card_eq_div,nsmul_eq_mul,Nat.cast_id,mul_comm]

/-- Group all divisors past the square root by their positive complementary
coordinate. The axis formula sums each resulting interval in constant work. -/
private theorem long_columns (D : ℕ) :
    (∑ x∈Ioc D.sqrt D, weight (x%8)*(D/x)) =
      ∑ k∈Ioc 0 D.sqrt, (axis (D/k)-axis D.sqrt) := by
  have entry (x : ℕ) (hx : x∈Ioc D.sqrt D) :
      weight (x%8)*(D/x) = ∑ k∈Ioc 0 D.sqrt, if k≤D/x then weight (x%8) else 0 := by
    have large := (mem_Ioc.mp hx).1
    have bound : D/x≤D.sqrt := Nat.lt_succ_iff.mp <| (Nat.div_lt_iff_lt_mul (by omega : 0<x)).mpr
      ((Nat.lt_succ_sqrt D).trans_le (Nat.mul_le_mul_left _ large))
    have e : (Ioc 0 D.sqrt).filter (fun k => k≤D/x)=Ioc 0 (D/x) := by
      ext k; simp only [mem_filter,mem_Ioc]; omega
    rw [←sum_filter,e,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,Nat.cast_id,mul_comm]
  rw [sum_congr rfl entry,sum_comm]
  apply sum_congr rfl
  intro k hk
  obtain ⟨kp,small⟩ := mem_Ioc.mp hk
  have upper : D.sqrt≤D/k := (Nat.le_div_iff_mul_le kp).mpr
    ((Nat.mul_le_mul_left _ small).trans (Nat.sqrt_le D))
  have e : (Ioc D.sqrt D).filter (fun x => k≤D/x) = Ioc D.sqrt (D/k) := by
    ext x
    simp only [mem_filter,mem_Ioc]
    constructor
    · rintro ⟨⟨large,_⟩,fit⟩
      have mul := (Nat.le_div_iff_mul_le (by omega : 0<x)).mp fit
      exact ⟨large,(Nat.le_div_iff_mul_le kp).mpr (by simpa only [mul_comm] using mul)⟩
    · rintro ⟨large,fit⟩
      have mul := (Nat.le_div_iff_mul_le kp).mp fit
      exact ⟨⟨large,fit.trans (Nat.div_le_self _ _)⟩,(Nat.le_div_iff_mul_le (by omega : 0<x)).mpr
        (by simpa only [mul_comm] using mul)⟩
  rw [←sum_filter,e]
  have axes (t : ℕ) : (∑ d∈Ioc 0 t, weight (d%8)) = axis t := by
    rw [←Nat.Icc_succ_left 0 t,axis_total]
  have split : axis D.sqrt + (∑ d∈Ioc D.sqrt (D/k),weight (d%8)) = axis (D/k) := by
    rw [←axes,←axes]
    exact sum_Ioc_consecutive (fun d => weight (d%8)) (Nat.zero_le _) upper
  omega

private def row (D h k : ℕ) : ℕ :=
  let q := D/k
  weight (k%8)*q + (axis q-axis h)

private def rowsFrom (D h start : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => rowsFrom D h start i + row D h (start+i+1)

private theorem rows_from_eq (D h start k : ℕ) :
    rowsFrom D h start k = ∑ i ∈ Ioc start (start+k), row D h i := by
  induction k with
  | zero => simp [rowsFrom]
  | succ k ih =>
    rw [rowsFrom,ih,show start+(k+1)=start+k+1 by omega,sum_Ioc_succ_top (by omega)]

private def blocks (D h : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => blocks D h i + rowsFrom D h (8*i) 8

private theorem blocks_eq (D h k : ℕ) : blocks D h k = ∑ i ∈ Ioc 0 (8*k), row D h i := by
  induction k with
  | zero => simp [blocks]
  | succ k ih =>
    rw [blocks,ih,rows_from_eq,Nat.mul_succ]
    exact sum_Ioc_consecutive _ (Nat.zero_le _) (by omega)

/-- One input-dependent quotient per row and exactly floor(sqrt(D)) rows.
The three divisions in axis have the fixed denominator eight. Complete blocks
of eight and the final partial block evaluate the same row formula. -/
def groupedPrefix (D : ℕ) : ℕ :=
  let h := D.sqrt
  blocks D h (h/8) + rowsFrom D h (8*(h/8)) (h%8)

theorem grouped_correct (D : ℕ) : groupedPrefix D=prefixValue D := by
  have split := sum_Ioc_consecutive (fun x => weight (x%8)*(D/x)) (Nat.zero_le _) (Nat.sqrt_le_self D)
  rw [groupedPrefix,blocks_eq,rows_from_eq,sum_Ioc_consecutive _ (Nat.zero_le _) (by omega),
    show 8*(D.sqrt/8)+D.sqrt%8 = D.sqrt by omega,columns,←split,long_columns]
  exact sum_add_distrib
/-- Compute the unordered pair from the two product-only prefix sums. -/
def readProduct (N : ℕ) : Option (ℕ×ℕ) :=
  decode (N%8) (prefixCode N (groupedPrefix (N-1)) (groupedPrefix N))

theorem read_product_correct {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (po : Odd p) (qo : Odd q) :
    readProduct (p*q) = some (min (p%8) (q%8),max (p%8) (q%8)) := by
  simpa only [readProduct,grouped_correct] using decode_prefix hp hq ne po qo

/-- Independent evaluations of the two grouped sums together take at least
2^1024 rows when the product has 2048 bits. -/
theorem full_width_rows {N : ℕ} (wide : 2^2047≤N) :
    2^1024 ≤ (N-1).sqrt + N.sqrt := by
  have room : (2^1023:ℕ)*(2^1023)<2^2047 := by decide +kernel
  have left : 2^1023≤(N-1).sqrt := Nat.le_sqrt.mpr (by omega)
  have right : 2^1023≤N.sqrt := left.trans (Nat.sqrt_le_sqrt (Nat.sub_le N 1))
  calc
    2^1024 = 2^1023+2^1023 := by decide +kernel
    _ ≤ _ := Nat.add_le_add left right

/-- All four diagonal labels occur for 16-bit products of distinct 8-bit primes.
The residue pair records the prefix just before and at the product. -/
theorem matched_controls :
    ∀ pq ∈ [(193,233),(211,227),(197,229),(191,199)],
      Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ pq.1<pq.2 ∧
        128≤pq.1 ∧ pq.2<256 ∧ 2^15≤pq.1*pq.2 ∧ pq.1*pq.2<2^16 ∧
        (pq.1*pq.2)%8=1 ∧ readProduct (pq.1*pq.2)=some (pq.1%8,pq.2%8) := by
  have inputs : ∀ pq ∈ [(193,233),(211,227),(197,229),(191,199)],
      Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ pq.1<pq.2 ∧
        128≤pq.1 ∧ pq.2<256 ∧ 2^15≤pq.1*pq.2 ∧ pq.1*pq.2<2^16 ∧
        (pq.1*pq.2)%8=1 ∧ pq.1%8=pq.2%8 := by decide +kernel
  intro pq mem
  obtain ⟨hp,hq,lt,lo,hi,wide,top,res,same⟩ := inputs pq mem
  have decode := read_product_correct hp hq lt.ne (hp.odd_of_ne_two (by omega))
    (hq.odd_of_ne_two (by omega))
  exact ⟨hp,hq,lt,lo,hi,wide,top,res,by simpa [same] using decode⟩

private theorem prefix_at_height (D h a : ℕ) (height : h*h≤D ∧ D<(h+1)*(h+1))
    (ev : (blocks D h (h/8) + rowsFrom D h (8*(h/8)) (h%8))%7=a) :
    groupedPrefix D%7=a := by
  have e : D.sqrt=h := le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr height.2))
    (Nat.le_sqrt.mpr height.1)
  simpa only [groupedPrefix,e] using ev

private theorem at_44968 : groupedPrefix 44968%7=1 :=
  prefix_at_height 44968 212 1 (by decide) (by decide +kernel)

private theorem at_44969 : groupedPrefix 44969%7=1 :=
  prefix_at_height 44969 212 1 (by decide) (by decide +kernel)

private theorem at_47896 : groupedPrefix 47896%7=0 :=
  prefix_at_height 47896 218 0 (by decide) (by decide +kernel)

private theorem at_47897 : groupedPrefix 47897%7=2 :=
  prefix_at_height 47897 218 2 (by decide) (by decide +kernel)

private theorem at_45112 : groupedPrefix 45112%7=5 :=
  prefix_at_height 45112 212 5 (by decide) (by decide +kernel)

private theorem at_45113 : groupedPrefix 45113%7=2 :=
  prefix_at_height 45113 212 2 (by decide) (by decide +kernel)

private theorem at_38008 : groupedPrefix 38008%7=4 :=
  prefix_at_height 38008 194 4 (by decide) (by decide +kernel)

private theorem at_38009 : groupedPrefix 38009%7=5 :=
  prefix_at_height 38009 194 5 (by decide) (by decide +kernel)

theorem matched_prefix_residues :
    (groupedPrefix 44968%7=1 ∧ groupedPrefix 44969%7=1) ∧
    (groupedPrefix 47896%7=0 ∧ groupedPrefix 47897%7=2) ∧
    (groupedPrefix 45112%7=5 ∧ groupedPrefix 45113%7=2) ∧
    (groupedPrefix 38008%7=4 ∧ groupedPrefix 38009%7=5) :=
  ⟨⟨at_44968,at_44969⟩,⟨at_47896,at_47897⟩,⟨at_45112,at_45113⟩,⟨at_38008,at_38009⟩⟩

end PrimeFactors.WeightedDivisorResidueCode
