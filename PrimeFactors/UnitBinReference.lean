import PrimeFactors.DivisorGridControls
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log

/-! Closed arithmetic-progression sums for the reference value u+1 of
a residual u. Removing prime and smooth residuals this way does not require
a primality test. The special residual u=1 has reference value one. -/

namespace PrimeFactors.UnitBinReference
open Finset
open ArithmeticFunction (sigma)

def length (limit first step : ℕ) : ℕ :=
  if first ≤ limit then (limit-first)/step+1 else 0

def closed (limit first step e : ℕ) : ℕ :=
  let c := length limit first step
  c*(e*first+1) + (e*step)*(c*(c-1)/2)

/-- Every positive solution belongs to one progression beginning at its
least positive representative; the formula also covers an empty row. -/
theorem closed_sum {m first : ℕ} (mp : 0 < m) (fp : 0 < first) (small : first ≤ m)
    (limit e : ℕ) :
    (∑ v ∈ (Icc 1 limit).filter (fun v => Nat.ModEq m v first), (e*v+1)) =
      closed limit first m e := by
  have index : (Icc 1 limit).filter (fun v => Nat.ModEq m v first) =
      (range (length limit first m)).image (fun k => first+m*k) := by
    ext v
    constructor
    · intro hv
      obtain ⟨inside,eq⟩ := mem_filter.mp hv
      obtain ⟨vp,vu⟩ := mem_Icc.mp inside
      have fv : first ≤ v := by
        by_contra! lt
        have diff := (Nat.modEq_iff_dvd' lt.le).mp eq
        have positive : 0 < first-v := by omega
        have := Nat.le_of_dvd positive diff
        omega
      have divides := (Nat.modEq_iff_dvd' fv).mp eq.symm
      obtain ⟨k,hk⟩ := divides
      have form : first+m*k = v := by omega
      have le := (Nat.le_div_iff_mul_le mp).mpr
        (show k*m ≤ limit-first by rw [Nat.mul_comm]; omega)
      exact mem_image.mpr ⟨k,mem_range.mpr (by simp [length,fv.trans vu]; omega),form⟩
    · intro hv
      obtain ⟨k,inrange,rfl⟩ := mem_image.mp hv
      have kk := mem_range.mp inrange
      by_cases fl : first ≤ limit
      · simp only [length,if_pos fl] at kk
        have bound := (Nat.le_div_iff_mul_le mp).mp (show k ≤ (limit-first)/m by omega)
        rw [Nat.mul_comm k m] at bound
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by simp [Nat.ModEq]⟩
      · simp [length,fl] at kk
  rw [index,sum_image (fun _ _ _ _ h => Nat.mul_left_cancel mp (Nat.add_left_cancel h))]
  simp_rw [show ∀ k, e*(first+m*k)+1=(e*first+1)+(e*m)*k by intro k; ring]
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum,sum_range_id]
  rfl

/-- The least positive representative; zero residue is represented by m. -/
noncomputable def firstResidue (m h r : ℕ) : ℕ :=
  let v := ((r : ZMod m) * (h : ZMod m)⁻¹).val
  if v=0 then m else v

/-- The modular inverse gives the first positive solution, including m=1. -/
theorem residue {m h : ℕ} (mp : 0 < m) (unit : h.Coprime m) (r : ℕ) :
    firstResidue m h r ∈ Icc 1 m ∧ ∀ v : ℕ,
      (h*v)%m = r%m ↔ Nat.ModEq m v (firstResidue m h r) := by
  letI : NeZero m := ⟨mp.ne'⟩
  let val := ((r : ZMod m) * (h : ZMod m)⁻¹).val
  have vcap : val < m := ZMod.val_lt _
  have bounds : firstResidue m h r ∈ Icc 1 m := by
    change (if val=0 then m else val) ∈ _
    split <;> exact mem_Icc.mpr ⟨by omega,by omega⟩
  have eqval : Nat.ModEq m (firstResidue m h r) val := by
    change Nat.ModEq m (if val=0 then m else val) val
    by_cases z : val=0 <;> simp [z,Nat.ModEq]
  have hunit := (ZMod.isUnit_iff_coprime h m).mpr unit
  have sol : Nat.ModEq m (h*val) r := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    simp only [Nat.cast_mul,val,ZMod.natCast_zmod_val]
    rw [mul_left_comm,ZMod.mul_inv_of_unit _ hunit,mul_one]
  refine ⟨bounds,fun v => ?_⟩
  change Nat.ModEq m (h*v) r ↔ _
  have good := (eqval.mul_left h).trans sol
  exact ⟨fun c => Nat.ModEq.cancel_left_of_coprime unit.symm (c.trans good.symm),
    fun c => (c.mul_left h).trans good⟩

/-- The zero branch is used when h or e shares a factor with the unit-bin modulus. -/
noncomputable def ap (U m h r e : ℕ) : ℕ :=
  if (h*e).Coprime m then closed (U/e) (firstResidue m (h*e) r) m e else 0

private noncomputable def bin (U m h r : ℕ) := (Icc 1 U).filter (fun u => (h*u)%m=r%m)

/-- The term for e sums u+1 over all admissible multiples u=e*v. -/
theorem multiples {m e : ℕ} (mp : 0<m) (ep : 0<e) (U h r : ℕ) (unit : r.Coprime m) :
    (∑ u ∈ (bin U m h r).filter (fun u => e ∣ u), (u+1)) = ap U m h r e := by
  let V := (Icc 1 (U/e)).filter (fun v => ((h*e)*v)%m=r%m)
  have indices : (bin U m h r).filter (fun u => e∣u) = V.image (fun v => e*v) := by
    ext u
    constructor
    · intro hu
      obtain ⟨inbin,⟨v,rfl⟩⟩ := mem_filter.mp hu
      obtain ⟨bound,hit⟩ := mem_filter.mp inbin
      obtain ⟨pos,cap⟩ := mem_Icc.mp bound
      have vp : 0<v := Nat.pos_of_mul_pos_left pos
      have vmax : v≤U/e := (Nat.le_div_iff_mul_le ep).mpr (by simpa [mul_comm] using cap)
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_Icc.mpr ⟨vp,vmax⟩,by simpa [mul_assoc] using hit⟩,rfl⟩
    · intro hu
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      obtain ⟨bound,hit⟩ := mem_filter.mp hv
      obtain ⟨vp,cap⟩ := mem_Icc.mp bound
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ep vp,
        by simpa [mul_comm] using (Nat.le_div_iff_mul_le ep).mp cap⟩,by simpa [mul_assoc] using hit⟩,
        dvd_mul_right ..⟩
  rw [indices,sum_image (fun _ _ _ _ eq => Nat.mul_left_cancel ep eq)]
  by_cases hu : (h*e).Coprime m
  · obtain ⟨inside,eq⟩ := residue mp hu r
    dsimp [V]
    simp_rw [eq]
    rw [ap,if_pos hu]
    exact closed_sum mp (mem_Icc.mp inside).1 (mem_Icc.mp inside).2 _ _
  · have empty : V = ∅ := by
      apply eq_empty_of_forall_not_mem
      intro v hv
      have hit : Nat.ModEq m (h*e*v) r := (mem_filter.mp hv).2
      exact hu (Nat.Coprime.of_dvd_left (dvd_mul_right ..) (hit.gcd_eq.trans unit))
    simp [empty,ap,hu]

/-- The public reference at residual u=1 is one. Every other residual has reference u+1. -/
def referenceValue (u : ℕ) : ℕ := if u=1 then 1 else u+1

private theorem local_ie (u : ℕ) :
    (if u.Coprime 6 then (referenceValue u : ℤ) else 0) =
    (u+1:ℤ) - (if 2∣u then (u+1:ℤ) else 0) - (if 3∣u then (u+1:ℤ) else 0) +
      (if 6∣u then (u+1:ℤ) else 0) - (if u=1 then 1 else 0) := by
  have cop : u.Coprime 6 ↔ ¬2 ∣ u ∧ ¬3 ∣ u := by
    rw [Nat.coprime_comm,show (6:ℕ)=2*3 by decide,Nat.coprime_mul_iff_left,
      Nat.prime_two.coprime_iff_not_dvd,Nat.prime_three.coprime_iff_not_dvd]
  by_cases z : u=1
  · subst u; decide +kernel
  · simp only [referenceValue,if_neg z,sub_zero,cop,Nat.cast_add,Nat.cast_one]
    split_ifs <;> omega

/-- One smooth multiplier h has four progression sums and one endpoint correction.
The positive residual bound U is normally the quotient floor(D/h). -/
theorem row {m U : ℕ} (mp : 0<m) (up : 0<U) (h r : ℕ) (unit : r.Coprime m) :
    (∑ u ∈ (Icc 1 U).filter (fun u => (h*u)%m=r%m ∧ u.Coprime 6),
        (referenceValue u : ℤ)) =
      ap U m h r 1 - (ap U m h r 2 : ℤ) - (ap U m h r 3 : ℤ) +
        (ap U m h r 6 : ℤ) - (if h%m=r%m then 1 else 0) := by
  let S := bin U m h r
  have filt : (Icc 1 U).filter (fun u => (h*u)%m=r%m ∧ u.Coprime 6) =
      S.filter (fun u => u.Coprime 6) := by ext; simp [S,bin,and_assoc]
  have each (e : ℕ) (ep : 0<e) :
      (∑ u ∈ S, (if e ∣ u then (u+1:ℤ) else 0)) = ap U m h r e := by
    rw [←sum_filter,←multiples mp ep U h r unit, Nat.cast_sum]
    simp [S]
  have first := each 1 (by decide)
  simp only [one_dvd,ite_true] at first
  have correction : (∑ u ∈ S, (if u=1 then (1:ℤ) else 0)) = if h%m=r%m then 1 else 0 := by
    rw [sum_ite_eq']
    simp [S,bin,show 1≤U from up]
  rw [filt,sum_filter]
  simp only [local_ie]
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,first,each 2 (by decide),each 3 (by decide),each 6 (by decide),correction]

/-- Smooth multipliers are indexed by their exponents at two and three. -/
def multiplier (t : ℕ × ℕ) : ℕ := 2^t.1*3^t.2

noncomputable def exponents (D : ℕ) := ((range (D.log2+1)) ×ˢ (range (D.log2+1))).filter
  (fun t => multiplier t ≤ D)

theorem mem_exponents {D : ℕ} {t : ℕ × ℕ} : t ∈ exponents D ↔ multiplier t ≤ D := by
  constructor
  · exact fun ht => (mem_filter.mp ht).2
  · intro bound
    have pos : 0 < multiplier t := by unfold multiplier; positivity
    have nz : D≠0 := (pos.trans_le bound).ne'
    have i : 2^t.1 ≤ D := (Nat.le_mul_of_pos_right _ (by positivity : 0<3^t.2)).trans bound
    have j : 2^t.2 ≤ D := (Nat.pow_le_pow_left (by decide : 2≤3) t.2).trans
      ((Nat.le_mul_of_pos_left _ (by positivity : 0<2^t.1)).trans bound)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,bound⟩
    · rw [mem_range,Nat.log2_eq_log_two]
      exact Nat.lt_succ_of_le ((Nat.pow_le_iff_le_log Nat.one_lt_two nz).mp i)
    · rw [mem_range,Nat.log2_eq_log_two]
      exact Nat.lt_succ_of_le ((Nat.pow_le_iff_le_log Nat.one_lt_two nz).mp j)

/-- At most four progression formulas per smooth multiplier are needed.
This counts progression evaluations separately from the arithmetic of a
modular inverse, a division or a large integer multiplication. -/
theorem work_bound (D : ℕ) : 4*(exponents D).card ≤ 4*(D.log2+1)^2 := by
  apply Nat.mul_le_mul_left
  exact (card_le_card (filter_subset ..)).trans_eq (by simp [pow_two])

/-- The degree reference grouped by wheel multiplier. -/
noncomputable def reference (D m r : ℕ) : ℤ :=
  ∑ t ∈ exponents D, (sigma 1 (multiplier t) : ℤ) *
    ∑ u ∈ (Icc 1 (D/multiplier t)).filter (fun u =>
      (multiplier t*u)%m=r%m ∧ u.Coprime 6), (referenceValue u : ℤ)

/-- Exact total of the closed progression formulas in the bounded evaluator. -/
theorem total {m : ℕ} (mp : 0<m) (r : ℕ) (unit : r.Coprime m) (D : ℕ) :
    reference D m r = ∑ t ∈ exponents D, let h := multiplier t
      (sigma 1 h : ℤ) * (ap (D/h) m h r 1 - (ap (D/h) m h r 2 : ℤ) -
        (ap (D/h) m h r 3 : ℤ) + (ap (D/h) m h r 6 : ℤ) -
        (if h%m=r%m then 1 else 0)) := by
  apply sum_congr rfl
  intro t ht
  have positive : 0 < multiplier t := by dsimp [multiplier]; positivity
  have up : 0 < D/multiplier t := (Nat.le_div_iff_mul_le positive).mpr
    (by simpa using mem_exponents.mp ht)
  exact congrArg _ (row mp up (multiplier t) r unit)

/-- Strip powers of two, then powers of three as in the degreewise evaluator. -/
noncomputable def coordinates (d : ℕ) : ℕ × ℕ :=
  (d.factorization 2, (d/2^(d.factorization 2)).factorization 3)

noncomputable def degreeValue (d : ℕ) : ℤ :=
  let h := multiplier (coordinates d)
  (sigma 1 h : ℤ) * (referenceValue (d/h) : ℤ)

private theorem coordinates_mul (t : ℕ × ℕ) {u : ℕ} (up : 0<u) (cop : u.Coprime 6) :
    coordinates (multiplier t*u) = t := by
  obtain ⟨i,j⟩ := t
  have c2 := (cop.coprime_dvd_right (by decide : 2∣6)).symm
  have c3 := (cop.coprime_dvd_right (by decide : 3∣6)).symm
  have not2 := Nat.prime_two.coprime_iff_not_dvd.mp
    (((by decide : Nat.Coprime 2 3).pow_right j).mul_right c2)
  have not3 := Nat.prime_three.coprime_iff_not_dvd.mp c3
  have count2 : (2^i*(3^j*u)).factorization 2=i := by
    simp [Nat.factorization_mul (by positivity : 2^i≠0) (by positivity : 3^j*u≠0),
      Nat.prime_two.factorization_pow,Nat.factorization_eq_zero_of_not_dvd not2]
  have count3 : (3^j*u).factorization 3=j := by
    simp [Nat.factorization_mul (by positivity : 3^j≠0) up.ne',
      Nat.prime_three.factorization_pow,Nat.factorization_eq_zero_of_not_dvd not3]
  simp [coordinates,multiplier,Nat.mul_assoc,count2,Nat.mul_div_cancel_left _ (by positivity : 0<2^i),count3]

private theorem decomposition {d : ℕ} (dp : 0<d) :
    ∃ u, 0<u ∧ u.Coprime 6 ∧ multiplier (coordinates d)*u=d := by
  let i := d.factorization 2
  let d' := d/2^i
  let j := d'.factorization 3
  let u := d'/3^j
  have dp' : 0<d' := Nat.ordCompl_pos 2 dp.ne'
  have p : 0<u := Nat.ordCompl_pos 3 dp'.ne'
  have c2 : Nat.Coprime 2 u := Nat.Coprime.of_dvd_right (Nat.ordCompl_dvd d' 3)
    (Nat.coprime_ordCompl Nat.prime_two dp.ne')
  have c3 : Nat.Coprime 3 u := Nat.coprime_ordCompl Nat.prime_three dp'.ne'
  refine ⟨u,p,c2.symm.mul_right c3.symm,?_⟩
  change 2^i*3^j*u=d
  rw [Nat.mul_assoc,Nat.ordProj_mul_ordCompl_eq_self d' 3]
  exact Nat.ordProj_mul_ordCompl_eq_self d 2

/-- Summing the grouped rows gives exactly the reference computed by visiting
every positive degree in the bin. Each stripped cofactor occurs in one row. -/
theorem degree_sum (D m r : ℕ) : reference D m r =
    ∑ d ∈ (Icc 1 D).filter (fun d => d%m=r%m), degreeValue d := by
  let S := (Icc 1 D).filter (fun d => d%m=r%m)
  have lands : ∀ d ∈ S, coordinates d ∈ exponents D := by
    intro d hd
    obtain ⟨dp,bound⟩ := mem_Icc.mp (mem_filter.mp hd).1
    obtain ⟨u,up,_,prod⟩ := decomposition dp
    exact mem_exponents.mpr ((Nat.le_mul_of_pos_right _ up).trans (prod.le.trans bound))
  have groups := sum_fiberwise_of_maps_to lands degreeValue
  apply Eq.trans _ groups
  apply sum_congr rfl
  intro t _
  let h := multiplier t
  have hp : 0<h := by dsimp [h,multiplier]; positivity
  let U := (Icc 1 (D/h)).filter (fun u => (h*u)%m=r%m ∧ u.Coprime 6)
  have indices : S.filter (fun d => coordinates d=t) = U.image (fun u => h*u) := by
    ext d
    constructor
    · intro hd
      obtain ⟨hd,label⟩ := mem_filter.mp hd
      obtain ⟨band,hit⟩ := mem_filter.mp hd
      obtain ⟨dp,bound⟩ := mem_Icc.mp band
      obtain ⟨u,up,cop,prod⟩ := decomposition dp
      rw [label] at prod
      change h*u=d at prod
      have cap : u≤D/h := (Nat.le_div_iff_mul_le hp).mpr
        (by rw [Nat.mul_comm,prod]; exact bound)
      exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_Icc.mpr ⟨up,cap⟩,prod ▸ hit,cop⟩,prod⟩
    · intro hd
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
      obtain ⟨band,hit,cop⟩ := mem_filter.mp hu
      obtain ⟨up,bound⟩ := mem_Icc.mp band
      have cap : h*u ≤ D := by simpa [mul_comm] using (Nat.le_div_iff_mul_le hp).mp bound
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp up,cap⟩,hit⟩,
        coordinates_mul t up cop⟩
  change (sigma 1 h : ℤ)*(∑ u ∈ U,(referenceValue u : ℤ)) = _
  rw [indices,sum_image (fun _ _ _ _ eq => Nat.mul_left_cancel hp eq),mul_sum]
  apply sum_congr rfl
  intro u hu
  obtain ⟨band,_,cop⟩ := mem_filter.mp hu
  have label := coordinates_mul t (mem_Icc.mp band).1 cop
  change _ = (sigma 1 (multiplier (coordinates (h*u))) : ℤ) * _
  simp only [show coordinates (h*u)=t from label]
  change _ = (sigma 1 h : ℤ) * (referenceValue (h*u/h) : ℤ)
  rw [Nat.mul_div_cancel_left _ hp]

end PrimeFactors.UnitBinReference
