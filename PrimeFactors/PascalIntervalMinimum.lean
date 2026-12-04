import PrimeFactors.PascalFiveClassChooser

/-! A deterministic lower bound on the number of integers left in the
balanced factor interval by supplied local observations. -/
namespace PrimeFactors.PascalIntervalMinimum
open Finset PascalFiveClassChooser PascalReadingCurve
open scoped Classical
set_option exponentiation.threshold 4096
set_option maxRecDepth 4096

/-- All surviving odd integers in the wheel and interval, including composites. -/
noncomputable def candidates (lo hi : ℕ) (accept : ℕ→Prop) : Finset ℕ :=
  (Ioc lo hi).filter (fun z => Odd z ∧ z.Coprime M ∧ accept z)

private noncomputable def representative (v : Vec) : ℕ :=
  let r := (crt.symm v : ZMod M).val
  if Odd r then r else r+M

private theorem rep_spec (v : Vec) :
    representative v<2*M ∧ Odd (representative v) ∧
    representative v%M=(crt.symm v : ZMod M).val := by
  let r := (crt.symm v : ZMod M).val
  have small : r<M := ZMod.val_lt _
  change (if Odd r then r else r+M)<2*M ∧ Odd (if Odd r then r else r+M) ∧
    (if Odd r then r else r+M)%M=r
  by_cases h : Odd r
  · rw [if_pos h]; exact ⟨by omega,h,Nat.mod_eq_of_lt small⟩
  · rw [if_neg h,Nat.odd_iff] at *
    refine ⟨by omega,?_,?_⟩
    · dsimp [M]; omega
    · simp [Nat.mod_eq_of_lt small]

private noncomputable def pack (lo k : ℕ) (v : Vec) : ℕ :=
  (lo/(2*M)+1+k)*(2*M)+representative v

private theorem packed (lo k : ℕ) (v : Vec) :
    lo<pack lo k v ∧ pack lo k v≤lo+(k+2)*(2*M) ∧
    Odd (pack lo k v) ∧ (pack lo k v : ZMod M)=crt.symm v := by
  obtain ⟨small,odd,rem⟩ := rep_spec v
  have left : lo%(2*M)<2*M := Nat.mod_lt _ (by decide)
  have decomposition := Nat.mod_add_div lo (2*M)
  have packed_rem : pack lo k v%M=(crt.symm v : ZMod M).val := by
    simp [pack,Nat.add_mod,Nat.mul_mod,rem,Nat.mod_eq_of_lt (ZMod.val_lt _)]
  refine ⟨?_,?_,?_,?_⟩
  · dsimp [pack,M] at *; omega
  · dsimp [pack,M] at *; omega
  · rw [Nat.odd_iff] at odd ⊢
    simp [pack,Nat.add_mod,Nat.mul_mod,odd]
  · apply ZMod.val_injective M
    simpa only [ZMod.val_natCast] using packed_rem

private theorem pack_inj (lo : ℕ) {a b : ℕ} {u v : Vec}
    (eq : pack lo a u=pack lo b v) : a=b ∧ u=v := by
  have cast := congrArg (fun z : ℕ => (z:ZMod M)) eq
  dsimp only at cast
  rw [(packed lo a u).2.2.2,(packed lo b v).2.2.2] at cast
  have same := crt.symm.injective (Units.ext cast)
  subst v
  refine ⟨?_,rfl⟩
  dsimp [pack,M] at eq
  omega

/-- Count a full block for each accepted wheel class. One period of slack
allows the first complete aligned block to begin after an arbitrary lo. -/
theorem period_bound (lo hi k : ℕ) (S : Finset Vec) (accept : ℕ→Prop)
    (room : lo+(k+1)*(2*M)≤hi)
    (valid : ∀ v∈S,∀ z : ℕ,(z:ZMod M)=crt.symm v → accept z) :
    k*S.card≤(candidates lo hi accept).card := by
  have inject := card_le_card_of_injOn (s:=(range k) ×ˢ S) (t:=candidates lo hi accept)
    (fun z => pack lo z.1 z.2)
    (by
      rintro ⟨a,u⟩ mem
      obtain ⟨ak,us⟩ := mem_product.mp mem
      have ak' := mem_range.mp ak
      obtain ⟨low,high,odd,cast⟩ := packed lo a u
      have bound := Nat.mul_le_mul_right (2*M) (show a+2≤k+1 by omega)
      have unit : IsUnit (pack lo a u : ZMod M) := cast ▸ (crt.symm u).isUnit
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨low,high.trans ((Nat.add_le_add_left bound _).trans room)⟩,odd,(ZMod.isUnit_iff_coprime ..).mp unit,
        valid u us _ cast⟩)
    (by
      rintro ⟨a,u⟩ _ ⟨b,v⟩ _ eq
      obtain ⟨ab,uv⟩ := pack_inj lo eq
      exact Prod.ext ab uv)
  simpa only [card_product,card_range] using inject

private theorem sqrt_gap {n t : ℕ} (pos : 0<t) (base : 5*t≤n.sqrt) :
    n.sqrt+2*t≤(2*n-1).sqrt := by
  obtain ⟨u,eu⟩ := Nat.exists_eq_add_of_le base
  have square := Nat.sqrt_le n
  have positive := Nat.mul_pos pos pos
  have strict : (n.sqrt+2*t)*(n.sqrt+2*t)<2*n := by
    rw [eu] at square ⊢
    nlinarith only [square,positive,Nat.zero_le (t*u),Nat.zero_le (u*u)]
  exact Nat.le_sqrt.mpr (by omega)

theorem interval_width {n : ℕ} (size : 2^2047≤n) :
    n.sqrt+2^1022≤(2*n-1).sqrt := by
  rw [show (2:ℕ)^1022=2*2^1021 by decide +kernel]
  apply sqrt_gap (by decide +kernel)
  exact Nat.le_sqrt.mpr ((by decide +kernel : (5*2^1021)*(5*2^1021)≤(2:ℕ)^2047).trans size)

private theorem room {n : ℕ} (size : 2^2047≤n) :
    n.sqrt+(2^998+1)*(2*M)≤(2*n-1).sqrt :=
  (Nat.add_le_add_left (by decide +kernel : (2^998+1)*(2*M)≤(2:ℕ)^1022) _).trans (interval_width size)

/-- Reducing the full wheel-unit representative recovers each local class. -/
theorem local_cast {z : ℕ} {v : Vec} (eq : (z : ZMod M)=crt.symm v)
    (i : Fin 5) : (z:ZMod (prime i))=(v i:ZMod (prime i)) := by
  have cop := (ZMod.isUnit_iff_coprime z M).mp (eq ▸ (crt.symm v).isUnit)
  have ueq : ZMod.unitOfCoprime z cop=crt.symm v := Units.ext eq
  have coord := crt_nat cop i
  rw [ueq,crt.apply_symm_apply] at coord
  exact coord.symm

/-- Unconditional multiplicity of a fixed local class in any sufficiently long interval. -/
theorem single_class_span {lo hi k : ℕ} (room : lo+(k+1)*(2*M)≤hi)
    (i : Fin 5) (x : Local i) (accept : ℕ→Prop)
    (kept : ∀ z : ℕ,(z:ZMod (prime i))=x → accept z) :
    k*(5322240/(prime i-1))≤(candidates lo hi accept).card := by
  let S := univ.filter (fun v : Vec => v i=x)
  have bound := period_bound lo hi k S accept room (by
    intro v hv z eq
    exact kept z ((local_cast eq i).trans (congrArg Units.val (mem_filter.mp hv).2)))
  have count : S.card=5322240/(prime i-1) := fiber i x
  simpa only [count] using bound

/-- An arbitrary trimmed interval containing k complete aligned wheel periods. -/
theorem full_class_span {lo hi k : ℕ} (room : lo+(k+1)*(2*M)≤hi)
    (v : Vec) (accept : ℕ→Prop) (kept : ∀ z : ℕ,(z:ZMod M)=crt.symm v → accept z) :
    k≤(candidates lo hi accept).card := by
  have bound := period_bound lo hi k {v} accept room
    (fun w hw z eq => kept z ((mem_singleton.mp hw) ▸ eq))
  simpa only [card_singleton,Nat.mul_one] using bound

/-- Every single feasible local class occurs more than 2^1015 times.
No primality or probability estimate is required for the candidates. -/
theorem single_class {n : ℕ} (size : 2^2047≤n) (i : Fin 5) (x : Local i)
    (accept : ℕ→Prop) (kept : ∀ z : ℕ,(z:ZMod (prime i))=x → accept z) :
    2^1015<(candidates n.sqrt (2*n-1).sqrt accept).card := by
  have bound := single_class_span (room size) i x accept kept
  have enough : ∀ j : Fin 5,177408≤5322240/(prime j-1) := by decide +kernel
  exact (by decide +kernel : (2:ℕ)^1015<2^998*177408).trans_le
    ((Nat.mul_le_mul_left _ (enough i)).trans bound)

/-- Supplying all five true residues still leaves a complete wheel class. -/
theorem full_class {n : ℕ} (size : 2^2047≤n) (v : Vec) (accept : ℕ→Prop)
    (kept : ∀ z : ℕ,(z:ZMod M)=crt.symm v → accept z) :
    2^998≤(candidates n.sqrt (2*n-1).sqrt accept).card := by
  exact full_class_span (room size) v accept kept

/-- Test the actual doubled canonical Pascal observation at one menu prime. -/
def agrees (n : ℕ) (i : Fin 5) (z : ℕ) :=
  reading (2*(n:ZMod (prime i))) (z:ZMod (prime i))=
    2*(FactorSumPascalCoefficient.raw n:ZMod (prime i))

/-- The ratio-only interval retains the stated numbers of integers after
one actual reading, after all five, and even with the true full wheel residue. -/
theorem actual_readings {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (balanced : q<2*p) (size : 2^2047≤p*q) (i : Fin 5) :
    let n := p*q
    2^1015<(candidates n.sqrt (2*n-1).sqrt (agrees n i)).card ∧
    2^998≤(candidates n.sqrt (2*n-1).sqrt (fun z => ∀ j,agrees n j z)).card ∧
    2^998≤(candidates n.sqrt (2*n-1).sqrt (fun z => (z:ZMod M)=q)).card := by
  let n := p*q
  have large : M<q := by
    by_contra! h
    have := Nat.mul_le_mul (lt.le.trans h) h
    exact (by decide +kernel : ¬(2:ℕ)^2047≤M*M) (size.trans this)
  have qc := hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) large)
  let u := ZMod.unitOfCoprime q qc
  let v := crt u
  have full : (q:ZMod M)=crt.symm v := by rw [show crt.symm v=u from crt.symm_apply_apply u]; rfl
  have op : Odd p := hp.odd_of_ne_two (by dsimp [M] at large; omega)
  have oq : Odd q := hq.odd_of_ne_two (by dsimp [M] at large; omega)
  have genuine (j : Fin 5) : agrees n j q := by
    have unit : (q:ZMod (prime j))≠0 := (local_cast full j) ▸ (v j).ne_zero
    unfold agrees n
    simpa only [Nat.cast_mul,mul_assoc] using
      actual (F:=ZMod (prime j)) hp hq lt op oq balanced unit
  have keep (j : Fin 5) (z : ℕ) (classEq : (z:ZMod (prime j))=v j) : agrees n j z := by
    unfold agrees
    rw [classEq,←local_cast full j]
    exact genuine j
  exact ⟨single_class size i (v i) _ (keep i),
    full_class size v _ (fun z eq j => keep j z (local_cast eq j)),
    full_class size v _ (fun _ eq => eq.trans full.symm)⟩

end PrimeFactors.PascalIntervalMinimum
