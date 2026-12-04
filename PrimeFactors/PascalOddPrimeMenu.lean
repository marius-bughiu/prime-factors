import PrimeFactors.CRTSquareNorm
import PrimeFactors.PascalOddPrimeRoots
import PrimeFactors.ProjectedSlopeNonresidues
import PrimeFactors.QuotientStripPrimeChoice

/-! A least-prime-outside bound at enlarged levels gives a fixed first-power menu with
enough distinct residues. Lamzouri–Li–Soundararajan Theorem 1.1(1) supplies the
analytic hypothesis under Dirichlet GRH; the selection and numeric bounds here are finite. -/

namespace PrimeFactors.PascalOddPrimeMenu
open Finset ProjectedSlopeNonresidues PascalOddPrimeRoots Real

/-- All odd inert primes detected from the quadratic factor. -/
noncomputable def inert (D : ℤ) (X : ℕ) : Finset ℕ := by
  classical
  exact ((X+1).primesBelow).filter fun l => 2<l ∧ ¬IsSquare (D:ZMod l)

private theorem odd_unit {D : ℤ} {l : ℕ} (cop : l.Coprime (level D)) : Odd l :=
  Nat.coprime_two_right.mp (cop.of_dvd_right (show 2∣level D from ⟨2*D.natAbs,by dsimp [level];ring⟩))

private noncomputable def lifted (D : ℤ) (nz : D≠0) (S : ℕ) :
    (ZMod (level D*S))ˣ →* ℤ :=
  (signHom D nz).comp (ZMod.unitsMap (dvd_mul_right (level D) S))

private theorem lifted_at {D : ℤ} (nz : D≠0) (S l : ℕ) (cop : l.Coprime (level D*S)) :
    lifted D nz S (ZMod.unitOfCoprime l cop)=jacobiSym D l := by
  have dep := cop.of_dvd_right (dvd_mul_right (level D) S)
  have reduce : ZMod.unitsMap (dvd_mul_right (level D) S) (ZMod.unitOfCoprime l cop)=
      ZMod.unitOfCoprime l dep := by
    apply Units.ext
    rw [ZMod.unitsMap_val,ZMod.coe_unitOfCoprime,ZMod.cast_natCast (dvd_mul_right (level D) S),ZMod.coe_unitOfCoprime]
  exact (congrArg (signHom D nz) reduce).trans (sign_at nz l dep)

private theorem lift_witness {D : ℤ} (nz : D≠0) (ns : 0<D → ¬IsSquare D.natAbs)
    {S : ℕ} (sp : 0<S) : ∃ v, lifted D nz S v= -1 := by
  have pos : 0<level D*S := Nat.mul_pos (by dsimp [level]; have := Int.natAbs_pos.mpr nz; omega) sp
  letI : NeZero (level D*S) := ⟨pos.ne'⟩
  obtain ⟨a,unit,bad⟩ := signed_witness nz ns
  obtain ⟨v,hv⟩ := ZMod.unitsMap_surjective (dvd_mul_right (level D) S) (ZMod.unitOfCoprime a unit)
  exact ⟨v,(congrArg (signHom D nz) hv).trans ((sign_at nz a unit).trans bad)⟩

private theorem next_prime {D : ℤ} (nz : D≠0) (ns : 0<D → ¬IsSquare D.natAbs)
    {S X : ℕ} (sp : 0<S) (least : SmallPrimeOutside (level D*S) X) :
    ∃ l∈inert D X, ¬l∣S := by
  classical
  obtain ⟨v,hv⟩ := lift_witness nz ns sp
  have proper : (lifted D nz S).ker≠⊤ := by
    intro full
    have mem : v∈(lifted D nz S).ker := full ▸ Subgroup.mem_top _
    have := MonoidHom.mem_ker.mp mem
    omega
  obtain ⟨l,pl,bound,unit,neg⟩ := least _ proper
  have cop := unit.of_dvd_right (dvd_mul_right (level D) S)
  have odd := odd_unit cop
  have nzl : D.gcd l=1 := (cop.symm.of_dvd_left (show D.natAbs∣level D from dvd_mul_left ..)).gcd_eq_one
  have neq : jacobiSym D l≠1 := fun h =>
    neg (MonoidHom.mem_ker.mpr ((lifted_at nz S l unit).trans h))
  have sig : jacobiSym D l= -1 := by
    rcases jacobiSym.trichotomy D l with h|h|h
    · exact (jacobiSym.ne_zero nzl h).elim
    · exact (neq h).elim
    · exact h
  refine ⟨l,mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨by omega,pl⟩,?_,
    ZMod.nonsquare_of_jacobiSym_eq_neg_one sig⟩,?_⟩
  · have := pl.two_le; have := Nat.odd_iff.mp odd; omega
  · exact pl.coprime_iff_not_dvd.mp (unit.of_dvd_right (dvd_mul_left S (level D)))

/-- Excluding every previously usable prime costs only one extra factor of their product. -/
theorem product_cover {D : ℤ} (nz : D≠0) (ns : 0<D → ¬IsSquare D.natAbs) (T X : ℕ)
    (least : ∀ S : ℕ, 0<S → S<T → SmallPrimeOutside (level D*S) X) :
    T≤∏ l∈inert D X,l := by
  classical
  by_contra! short
  let S := ∏ l∈inert D X,l
  have pos : 0<S := prod_pos (fun l hl => (Nat.mem_primesBelow.mp (mem_filter.mp hl).1).2.pos)
  obtain ⟨l,mem,absent⟩ := next_prime nz ns pos (least S pos short)
  exact absent (dvd_prod_of_mem _ mem)

/-- A full period of the enlarged character always supplies a fresh negative prime. -/
private theorem next_in_period {D : ℤ} (nz : D≠0) (ns : 0<D → ¬IsSquare D.natAbs)
    {S : ℕ} (sp : 0<S) : ∃ l∈inert D (level D*S), ¬l∣S := by
  classical
  obtain ⟨v,neg⟩ := lift_witness nz ns sp
  let m := level D*S
  have mp : 0<m := Nat.mul_pos (by dsimp [level]; have := Int.natAbs_pos.mpr nz; omega) sp
  letI : NeZero m := ⟨mp.ne'⟩
  let a := (v:ZMod m).val
  have av : ZMod.unitOfCoprime a ((ZMod.isUnit_iff_coprime a m).mp
      (by simpa only [a,ZMod.natCast_zmod_val] using v.isUnit))=v := by
    apply Units.ext; simp [a,ZMod.coe_unitOfCoprime]
  have cop := (ZMod.isUnit_iff_coprime a m).mp (by simpa only [a,ZMod.natCast_zmod_val] using v.isUnit)
  have sig : jacobiSym D a= -1 := (lifted_at nz S a cop).symm.trans (av ▸ neg)
  obtain ⟨l,pl,dvd,bad⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one sig
  have unit := cop.of_dvd_left dvd
  have odd := odd_unit (unit.of_dvd_right (dvd_mul_right (level D) S))
  have apos := (odd_unit (cop.of_dvd_right (dvd_mul_right (level D) S))).pos
  have limit := (Nat.le_of_dvd apos dvd).trans_lt (v:ZMod m).val_lt
  refine ⟨l,mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨by change l<m+1;omega,pl⟩,?_,
    ZMod.nonsquare_of_jacobiSym_eq_neg_one bad⟩,?_⟩
  · have := pl.two_le; have := Nat.odd_iff.mp odd; omega
  · exact pl.coprime_iff_not_dvd.mp (unit.of_dvd_right (dvd_mul_left S (level D)))

/-- An elementary, usually much larger, cutoff for the same product exercise. -/
theorem unconditional {D : ℤ} (nz : D≠0) (ns : 0<D → ¬IsSquare D.natAbs) (T : ℕ) :
    T≤∏ l∈inert D (level D*T),l := by
  classical
  by_contra! short
  let S := ∏ l∈inert D (level D*T),l
  have pos : 0<S := prod_pos (fun l hl => (Nat.mem_primesBelow.mp (mem_filter.mp hl).1).2.pos)
  obtain ⟨l,mem,absent⟩ := next_in_period nz ns pos
  obtain ⟨range,rest⟩ := mem_filter.mp mem
  obtain ⟨hi,pl⟩ := Nat.mem_primesBelow.mp range
  have le : level D*S≤level D*T := Nat.mul_le_mul_left _ short.le
  exact absent (dvd_prod_of_mem _ (mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨by omega,pl⟩,rest⟩))

/-- A quarter of the discriminant of the cofactor quadratic at the actual factor. -/
noncomputable def radicand (p q : ℕ) : ℤ := (((q-3)/2:ℕ):ℤ)^2-2*p

private theorem residue_data {p q : ℕ} (op : Odd p) :
    radicand p q≠0 ∧ (0<radicand p q → ¬IsSquare (radicand p q).natAbs) := by
  obtain ⟨a,ha⟩ := op
  have obstruction : ¬IsSquare (radicand p q) := by
    rintro ⟨b,hb⟩
    rw [radicand,ha] at hb
    have eq := congrArg (fun z : ℤ => (z:ZMod 4)) hb
    push_cast at eq
    exact (by decide : ∀ a j b : ZMod 4, j^2-2*(2*a+1)≠b*b) _ _ _ eq
  refine ⟨fun h => obstruction (h ▸ IsSquare.zero),?_⟩
  rintro h ⟨t,ht⟩
  apply obstruction
  refine ⟨(t:ℤ),?_⟩
  simpa only [Int.natCast_natAbs,abs_of_pos h,Nat.cast_mul] using
    congrArg (fun x : ℕ => (x:ℤ)) ht

private theorem half_eq {q : ℕ} (oq : Odd q) (size : 3≤q) : q=2*((q-3)/2)+3 := by
  obtain ⟨a,ha⟩ := oq
  omega

/-- The discriminant of the observable cubic, using only the two supplied residues. -/
noncomputable def publicDisc (N C : ℕ) : ℤ := disc (-1-2*(C:ℤ)) (-2*((C:ℤ)+N))

open private disc_square_field square_times_unit from PrimeFactors.PascalOddPrimeRoots

/-- Every inert prime is already unramified. A prime dividing the squared
resultant already has square cofactor discriminant. -/
theorem square_class {p q l : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p) [Fact l.Prime] (odd : 2<l) :
    IsSquare (publicDisc (p*q) (FactorSumPascalCoefficient.raw (p*q)):ZMod l) ↔
      IsSquare (radicand p q:ZMod l) := by
  let c : ℤ := FactorSumPascalCoefficient.raw (p*q)
  let u : ℤ := -1-2*c
  let v : ℤ := -2*(c+p*q)
  let r : ℤ := (q:ℤ)-1
  have root : cubic u v r=0 := pascal_root hp hq lt op oq bal
  have localRoot : cubic (u:ZMod l) v r=0 := by
    simpa [cubic] using congrArg (fun x : ℤ => (x:ZMod l)) root
  have two : IsUnit (2:ZMod l) := isUnit_iff_ne_zero.mpr (by
    exact mt (ZMod.natCast_zmod_eq_zero_iff_dvd 2 l).mp (Nat.not_dvd_of_pos_of_lt (by decide) odd))
  have rawEq : 2*c+2*p+3*q=(q:ℤ)^2+2 := by
    dsimp only [c]
    exact_mod_cast FactorSumPascalCoefficient.raw_identity hp hq lt op oq bal
  have half : (q:ℤ)=2*(((q-3)/2:ℕ):ℤ)+3 := by
    exact_mod_cast half_eq oq (by have := hp.two_le; omega)
  have tail : tailDisc u r=radicand p q*2^2 := by
    unfold tailDisc u r radicand
    linear_combination 4*rawEq + ((q:ℤ)+2*(((q-3)/2:ℕ):ℤ)-3)*half
  have tail' : tailDisc (u:ZMod l) (r:ZMod l)=(radicand p q:ZMod l)*2^2 := by
    simpa only [tailDisc,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_neg,
      Int.cast_ofNat] using congrArg (fun x : ℤ => (x:ZMod l)) tail
  have public : (publicDisc (p*q) c.toNat:ZMod l)=disc (u:ZMod l) (v:ZMod l) := by
    simp [publicDisc,c,u,v,disc]
  change IsSquare (publicDisc (p*q) c.toNat:ZMod l) ↔ _
  rw [public,disc_square_field localRoot two,tail',square_times_unit _ _ two]

set_option exponentiation.threshold 4096

private theorem level_bounds {p q : ℕ} (low : 2^1023≤p) (lt : p<q) (high : q<2^1024)
    (oq : Odd q) : 2^2045≤level (radicand p q) ∧ level (radicand p q)<2^2048 := by
  have lowq := low.trans lt.le
  have hs : (q:ℤ)=2*(((q-3)/2:ℕ):ℤ)+3 := by exact_mod_cast half_eq oq (by omega)
  have eq : 4*radicand p q=(q:ℤ)^2-6*q+9-8*p := by
    unfold radicand
    linear_combination (-(q:ℤ)-2*(((q-3)/2:ℕ):ℤ)+3)*hs
  have sqlo : (2:ℤ)^2046≤(q:ℤ)^2 := by
    have s := Nat.pow_le_pow_left lowq 2
    exact_mod_cast (show 2^2046≤q^2 from (by decide +kernel : 2^2046≤((2:ℕ)^1023)^2).trans s)
  have sqhi : (q:ℤ)^2<(2:ℤ)^2048 := by
    have s := Nat.pow_lt_pow_left high (by decide : (2:ℕ)≠0)
    exact_mod_cast (show q^2<2^2048 from s.trans_le (by decide +kernel))
  have gap : (0:ℤ)≤q*((q:ℤ)-28) := mul_nonneg (by positivity) (by omega)
  have plt : (p:ℤ)<q := by exact_mod_cast lt
  have bot : (2:ℤ)^2045≤4*radicand p q := by nlinarith only [eq,sqlo,gap,plt]
  have pos : 0<radicand p q := by omega
  have top : 4*radicand p q<(2:ℤ)^2048 := by linarith only [eq,sqhi,show (2:ℤ)≤q by omega,show (0:ℤ)≤p by positivity]
  have data : (level (radicand p q):ℤ)=4*radicand p q := by
    simp [level,Int.natCast_natAbs,abs_of_pos pos]
  constructor
  · rw [←data] at bot
    exact_mod_cast bot
  · rw [←data] at top
    exact_mod_cast top

private theorem distinct_bound {M : ℕ} (pos : 0<M) (hi : M<2^3072) : M.primeFactors.card≤784 := by
  let H := M.primeFactors.filter (16≤·)
  have sub : H⊆M.primeFactors := filter_subset _ _
  have product := (prod_dvd_prod_of_subset H M.primeFactors id sub).trans (Nat.prod_primeFactors_dvd M)
  have sizes := pow_card_le_prod H id 16 (fun i hi => (mem_filter.mp hi).2)
  have bound := sizes.trans (Nat.le_of_dvd pos product)
  have hs : H.card<768 := by
    by_contra! h
    have too := (Nat.pow_le_pow_right (by decide : 0<16) h).trans bound
    exact (not_lt_of_ge ((by decide +kernel : 2^3072≤16^768).trans too)) hi
  have rem : M.primeFactors\H ⊆ range 16 := by
    intro i mem
    obtain ⟨h,n⟩ := mem_sdiff.mp mem
    exact mem_range.mpr (lt_of_not_ge (fun hh => n (mem_filter.mpr ⟨h,hh⟩)))
  have small := card_le_card rem
  rw [card_range] at small
  have := card_sdiff_add_card_eq_card sub
  omega

private theorem numeric {M : ℕ} (lo : 2^2045≤M) (hi : M<2^3072) :
    (log M+QuotientStripPrimeChoice.correction M 0)^2<5000000 := by
  have mp : 0<M := (by positivity : 0<(2:ℕ)^2045).trans_le lo
  have bot := Real.log_le_log (by positivity : (0:ℝ)<2^2045) (by exact_mod_cast lo : (2:ℝ)^2045≤M)
  have top := Real.log_lt_log (by exact_mod_cast mp : 0<(M:ℝ)) (by exact_mod_cast hi : (M:ℝ)<2^3072)
  rw [Real.log_pow] at bot top
  norm_num only [Nat.cast_ofNat] at bot top
  have l : (1400:ℝ)<log M := by linarith only [bot,Real.log_two_gt_d9]
  have h : log M<(2130:ℝ) := by linarith only [top,Real.log_two_lt_d9]
  have d0 : 0≤log (log M) := Real.log_nonneg (by linarith)
  have d := Real.log_lt_log (by linarith only [l] : 0<log M)
    (by linarith only [h] : log M<(2:ℝ)^12)
  rw [Real.log_pow] at d
  norm_num only [Nat.cast_ofNat] at d
  have du : log (log M)<8.4 := by linarith only [d,Real.log_two_lt_d9]
  have count : (M.primeFactors.card:ℝ)≤784 := by exact_mod_cast distinct_bound mp hi
  have sq := pow_le_pow_left₀ d0 du.le 2
  have num := mul_le_mul count sq (sq_nonneg _) (by norm_num : (0:ℝ)≤784)
  have fraction : 2*(M.primeFactors.card:ℝ)*log (log M)^2/log M < 80 :=
    (div_lt_iff₀ (by linarith only [l])).mpr (by linarith only [num,l])
  have bounded : QuotientStripPrimeChoice.correction M 0<100 :=
    max_lt (by norm_num) (by linarith only [fraction,du])
  have positive : 0≤log M+QuotientStripPrimeChoice.correction M 0 :=
    add_nonneg (by linarith only [l]) (le_max_left _ _)
  exact (pow_lt_pow_left₀ (by linarith only [h,bounded] : log M+_<2230)
    positive (by decide : (2:ℕ)≠0)).trans (by norm_num)

theorem public_menu {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p) (X : ℕ) :
    inert (publicDisc (p*q) (FactorSumPascalCoefficient.raw (p*q))) X=inert (radicand p q) X := by
  classical
  ext l
  simp only [inert,mem_filter]
  constructor <;> rintro ⟨hl,odd,ns⟩ <;> refine ⟨hl,odd,?_⟩
  · letI := Fact.mk (Nat.mem_primesBelow.mp hl).2
    exact fun h => ns ((square_class hp hq lt op oq bal odd).mpr h)
  · letI := Fact.mk (Nat.mem_primesBelow.mp hl).2
    exact fun h => ns ((square_class hp hq lt op oq bal odd).mp h)

/-- The outside-subgroup conclusion with the nonnegative subtraction in the published
correction dropped, over precisely the range where this application needs it. -/
def OutsideInRange : Prop :=
  ∀ M : ℕ, 2^2045≤M → M<2^3072 →
    LeastPrimeBoundInterface.RealOutside M ((log M+QuotientStripPrimeChoice.correction M 0)^2)

/-- A single first-power menu works uniformly for all balanced 1,024-bit prime pairs,
given their reduced Pascal readings and the stated analytic premise. -/
theorem conditional_menu {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p) (low : 2^1023≤p) (high : q<2^1024)
    (outside : OutsideInRange) :
    2^1024≤∏ l∈inert (publicDisc (p*q) (FactorSumPascalCoefficient.raw (p*q))) 4999999,l := by
  rw [public_menu hp hq lt op oq bal]
  obtain ⟨nz,ns⟩ := residue_data (q:=q) op
  apply product_cover nz ns
  intro S sp cap
  obtain ⟨lo,hi⟩ := level_bounds low lt high oq
  let M := level (radicand p q)*S
  have bot : 2^2045≤M := lo.trans (Nat.le_mul_of_pos_right _ sp)
  have top : M<2^3072 := (Nat.mul_lt_mul_of_lt_of_le hi cap.le (by positivity)).trans_le (by decide +kernel)
  intro H proper
  obtain ⟨l,pl,cop,miss,cut⟩ := outside M bot top H proper
  have lim : (l:ℝ)<5000000 := cut.trans_lt (numeric bot top)
  have intlim : l<5000000 := by exact_mod_cast lim
  exact ⟨l,pl,by omega,cop,miss⟩

/-- An elementary width-only fallback uses a full character period. -/
theorem elementary_menu {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p) (low : 2^1023≤p) (high : q<2^1024) :
    2^1024≤∏ l∈inert (publicDisc (p*q) (FactorSumPascalCoefficient.raw (p*q))) (2^3072),l := by
  rw [public_menu hp hq lt op oq bal]
  obtain ⟨nz,ns⟩ := residue_data (q:=q) op
  obtain ⟨_,hi⟩ := level_bounds low lt high oq
  have cap : level (radicand p q)*2^1024≤2^3072 :=
    (Nat.mul_le_mul_right _ hi.le).trans (by decide +kernel)
  have sub : inert (radicand p q) (level (radicand p q)*2^1024)⊆inert (radicand p q) (2^3072) := by
    classical
    intro l mem
    obtain ⟨range,h⟩ := mem_filter.mp mem
    obtain ⟨short,prime⟩ := Nat.mem_primesBelow.mp range
    exact mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨by omega,prime⟩,h⟩
  have pos : 0<∏ l∈inert (radicand p q) (2^3072),l := by
    classical
    exact prod_pos (fun l hl => (Nat.mem_primesBelow.mp (mem_filter.mp hl).1).2.pos)
  exact (unconditional nz ns _).trans (Nat.le_of_dvd pos (prod_dvd_prod_of_subset _ _ id sub))

/-- CRT identifies a bounded integer once its distinct prime readings span the range. -/
theorem crt_identifies (P : Finset ℕ) (primes : ∀ l∈P,l.Prime) {x y : ℕ}
    (smallX : x<∏ l∈P,l) (smallY : y<∏ l∈P,l) (reads : ∀ l∈P,x ≡ y [MOD l]) : x=y := by
  suffices h : x ≡ y [MOD ∏ l∈P,l] from h.eq_of_lt_of_lt smallX smallY
  apply Nat.modEq_iff_dvd.mpr
  rw [Nat.cast_prod]
  exact prod_dvd_of_coprime (fun i hi j hj ne => ((Nat.coprime_primes (primes i hi)
    (primes j hj)).mpr ne).isCoprime) (fun l hl => Nat.modEq_iff_dvd.mp (reads l hl))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
/-- Taking all supplied readings also reconstructs the Pascal entry itself, without
testing any discriminant. These 233 odd primes already span every 2,048-bit input. -/
theorem baseline_size :
    let P := (List.range 1482).filter (fun l => decide (l.Prime ∧ 2<l))
    P.length=233 ∧ 2^2048≤P.prod := by
  rw [crtOddPrimes_trial 1482 (by decide)]
  decide +kernel

end PrimeFactors.PascalOddPrimeMenu
