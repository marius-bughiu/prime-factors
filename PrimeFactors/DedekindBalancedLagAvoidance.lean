import PrimeFactors.DedekindLagAvoidance
import PrimeFactors.Fermat

/-! Common-coefficient prime tuples with prescribed finite quadratic characters.
The two analytic inputs appear as explicit propositions. -/
namespace PrimeFactors.DedekindBalancedLagAvoidance

open Finset
open private base tag tag_odd tag_nonsquare tag_coprime_lt tag_coprime_base
  from PrimeFactors.DedekindLagAvoidance

/-- All sufficiently large prime fields contain either nonzero sign on a
whole progression of J positions, for any specified nonzero step and sign seed. -/
def CharacterRuns (J : ℕ) : Prop :=
  ∃ L, ∀ l > L, l.Prime → ∀ step seed : ℕ, ¬ l ∣ step → ¬ l ∣ seed →
    ∃ z : ℕ, ∀ i < J, jacobiSym ((z+step*i:ℕ):ℤ) l = jacobiSym (seed:ℤ) l

/-- The common-coefficient special case of the admissible linear forms theorem. -/
def PrimePairs (J : ℕ) : Prop :=
  ∀ A c step : ℕ, 0 < A → 0 < step →
    (∀ l, l.Prime → ∃ n : ℕ, ∀ i < J, ¬ l ∣ A*n+c+step*i) →
    ∀ T, ∃ n > T, ∃ i j : ℕ, i < j ∧ j < J ∧
      (A*n+c+step*i).Prime ∧ (A*n+c+step*j).Prime

private theorem eq_of_local {a b d : ℕ} (dp : 0 < d)
    (same : ∀ l, l.Prime → l ∣ d → jacobiSym (a:ℤ) l = jacobiSym (b:ℤ) l) :
    jacobiSym (a:ℤ) d = jacobiSym (b:ℤ) d := by
  have units (l) (hl : l ∈ d.primeFactorsList) := (Nat.pos_of_mem_primeFactorsList hl).ne'
  rw [←Nat.prod_primeFactorsList dp.ne', jacobiSym.list_prod_right units,
    jacobiSym.list_prod_right units]
  congr 1
  apply List.map_congr_left
  intro l hl
  exact same l (Nat.prime_of_mem_primeFactorsList hl) (Nat.dvd_of_mem_primeFactorsList hl)

private theorem local_data {L J E H : ℕ} (leH : L ≤ H) (eH : E ≤ H)
    (runs : ∀ l > L, l.Prime → ∀ step seed : ℕ, ¬ l ∣ step → ¬ l ∣ seed →
      ∃ z : ℕ, ∀ i < J, jacobiSym ((z+step*i:ℕ):ℤ) l = jacobiSym (seed:ℤ) l) :
    let M := ∏ u ∈ Icc 1 E, tag H u
    ∃ x : ℕ, (∀ i < J, (x + 2*base H*i).Coprime M) ∧
      ∀ i < J, ∀ u ∈ Icc 1 E, jacobiSym ((x + 2*base H*i:ℕ):ℤ) (tag H u) = -1 := by
  classical
  let S := Icc 1 E
  let M := ∏ u ∈ S, tag H u
  change ∃ x : ℕ, (∀ i < J, (x+2*base H*i).Coprime M) ∧ _
  have mpos : 0 < M := prod_pos fun u _ => (tag_odd H u).pos
  have cop : (2*base H).Coprime M := Nat.Coprime.prod_right fun u _ => tag_coprime_base H u
  have tagPair : Set.Pairwise (S : Set ℕ) (fun i j => (tag H i).Coprime (tag H j)) := by
    intro i hi j hj ne
    rcases lt_or_gt_of_ne ne with a|b
    · exact tag_coprime_lt a ((mem_Icc.mp hj).2.trans eH)
    · exact (tag_coprime_lt b ((mem_Icc.mp hi).2.trans eH)).symm
  have negative (u) (hu : u ∈ S) :=
    AffineNonsquareSign.nonprincipal (tag_odd H u) (tag_nonsquare (mem_Icc.mp hu).1)
  let target (u : ℕ) := if h : u ∈ S then (negative u h).choose else 1
  let y := Nat.chineseRemainderOfFinset target (tag H) S (fun u _ => (tag_odd H u).pos.ne') tagPair
  have yneg (u) (hu : u ∈ S) : jacobiSym (y.val:ℤ) (tag H u) = -1 := by
    have := jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr (y.property u hu))
    exact this.trans (by simpa [target,hu] using (negative u hu).choose_spec)
  have yc : y.val.Coprime M := Nat.Coprime.prod_right fun u hu => by
    by_contra fail
    have z := jacobiSym.eq_zero_iff.mpr ⟨(tag_odd H u).pos.ne',
      (by simpa only [Int.gcd_natCast_natCast] using fail : (y.val:ℤ).gcd (tag H u) ≠ 1)⟩
    have := yneg u hu
    omega
  have pattern (l) (hl : l ∈ M.primeFactors) : ∃ z : ℕ, ∀ i < J,
      jacobiSym ((z+2*base H*i:ℕ):ℤ) l = jacobiSym (y.val:ℤ) l := by
    have ⟨pr,div,_⟩ := Nat.mem_primeFactors.mp hl
    have nstep : ¬ l ∣ 2*base H := fun h =>
      pr.not_dvd_one ((Nat.dvd_gcd h div).trans (show (2*base H).gcd M ∣ 1 by rw [cop.gcd_eq_one]))
    have nseed : ¬ l ∣ y.val := fun h =>
      pr.not_dvd_one ((Nat.dvd_gcd h div).trans (show y.val.gcd M ∣ 1 by rw [yc.gcd_eq_one]))
    have big : L < l := by
      by_contra! h
      exact nstep ((Nat.dvd_factorial pr.pos (show l ≤ 2*H+2 by omega)).trans (dvd_mul_left _ _))
    exact runs l big pr _ _ nstep nseed
  let z (l : ℕ) := if hl : l ∈ M.primeFactors then (pattern l hl).choose else 1
  let x := Nat.chineseRemainderOfFinset z id M.primeFactors
    (fun l hl => (Nat.prime_of_mem_primeFactors hl).ne_zero)
    (fun _ hl _ ht ne => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hl)
      (Nat.prime_of_mem_primeFactors ht)).mpr ne)
  have localSign (i) (hi : i < J) (l) (hl : l ∈ M.primeFactors) :
      jacobiSym ((x.val+2*base H*i:ℕ):ℤ) l = jacobiSym (y.val:ℤ) l := by
    have cong : x.val+2*base H*i ≡ z l+2*base H*i [MOD l] :=
      (x.property l hl).add_right _
    exact (jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr cong)).trans
      (by simpa only [z,dif_pos hl] using (pattern l hl).choose_spec i hi)
  refine ⟨x.val, ?_, ?_⟩
  · intro i hi
    apply Nat.coprime_of_dvd
    intro l pr div lm
    have hl := Nat.mem_primeFactors.mpr ⟨pr,lm,mpos.ne'⟩
    letI : Fact l.Prime := ⟨pr⟩
    have z : jacobiSym ((x.val+2*base H*i:ℕ):ℤ) l=0 := by
      rw [←jacobiSym.legendreSym.to_jacobiSym (fp:=⟨pr⟩)]
      exact (legendreSym.eq_zero_iff l _).mpr (by simpa using (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr div)
    rw [localSign i hi l hl] at z
    exact (jacobiSym.eq_zero_iff.mp z).2 (by simpa only [Int.gcd_natCast_natCast] using (yc.coprime_dvd_right lm))
  · intro i hi u hu
    apply Eq.trans _ (yneg u hu)
    apply eq_of_local (tag_odd H u).pos
    intro l pr div
    exact localSign i hi l (Nat.mem_primeFactors.mpr ⟨pr,div.trans (dvd_prod_of_mem _ hu),mpos.ne'⟩)

/-- For either orientation the discriminant at the other prime depends only
on the difference q−p. This finite implication contains no analytic inputs. -/
theorem exclude_lags {p q d K : ℕ} (pp : p.Prime) (qp : q.Prime) (pq : p < q) (gap : q = p+d)
    (discs : ∀ k ∈ Icc 1 K,
      ¬IsSquare (((k*d:ℕ):ZMod p)^2+4) ∧ ¬IsSquare (((k*d:ℕ):ZMod q)^2+4)) :
    ∀ h ∈ Icc 1 (K*p), ∀ a : ZMod (p*q), ¬DedekindLagCounts.mixed (h:ZMod (p*q)) a := by
  letI : Fact p.Prime := ⟨pp⟩
  letI : Fact q.Prime := ⟨qp⟩
  have cop := (Nat.coprime_primes pp qp).mpr pq.ne
  have pcast : (p:ZMod q) = -(d:ZMod q) := by
    have sum : (p:ZMod q)+d=0 := by rw [←Nat.cast_add,←gap,ZMod.natCast_self]
    linear_combination sum
  have qcast : (q:ZMod p) = (d:ZMod p) := by rw [gap,Nat.cast_add,ZMod.natCast_self,zero_add]
  intro h hh
  obtain ⟨hp,cap⟩ := mem_Icc.mp hh
  by_cases ph : p ∣ h
  · obtain ⟨k, hk⟩ := ph
    have eq : h = k*p := hk.trans (Nat.mul_comm ..)
    have kp : 0 < k := by by_contra! h; have := Nat.eq_zero_of_le_zero h; simp_all
    have kk := Nat.le_of_mul_le_mul_right (eq ▸ cap) pp.pos
    have ns : ¬IsSquare ((h:ZMod q)^2+4) := by
      simpa only [eq,Nat.cast_mul,pcast,mul_neg,neg_sq] using (discs k (mem_Icc.mpr ⟨kp,kk⟩)).2
    have qh : ¬q ∣ h := by
      intro div
      apply ns
      rw [(ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr div,zero_pow (by decide),zero_add]
      exact ⟨2,by norm_num⟩
    exact fun _ hit => ns (DedekindLagCounts.square_of_mixed cop ⟨k,hk⟩ qh hit)
  · by_cases qh : q ∣ h
    · obtain ⟨k,hk⟩ := qh
      have eq : h = k*q := hk.trans (Nat.mul_comm ..)
      have kp : 0 < k := by by_contra! h; have := Nat.eq_zero_of_le_zero h; simp_all
      have kk := Nat.le_of_mul_le_mul_right (eq ▸ cap.trans (Nat.mul_le_mul_left K pq.le)) qp.pos
      have ns : ¬IsSquare ((h:ZMod p)^2+4) := by
        simpa only [eq,Nat.cast_mul,qcast] using (discs k (mem_Icc.mpr ⟨kp,kk⟩)).1
      have allStarts : ∀ a : ZMod (q*p), ¬DedekindLagCounts.mixed (h:ZMod (q*p)) a :=
        fun _ hit => ns (DedekindLagCounts.square_of_mixed cop.symm ⟨k,hk⟩ ph hit)
      rw [Nat.mul_comm q p] at allStarts
      exact allStarts
    · have unit := (ZMod.isUnit_iff_coprime h (p*q)).mpr
        ((pp.coprime_iff_not_dvd.mpr ph).symm.mul_right (qp.coprime_iff_not_dvd.mpr qh).symm)
      exact fun a => DedekindLagCounts.unit_lag _ a unit

/-- A tuple wholly inside one aligned block, above the first block, lies in
one binary-width interval irrespective of how sparse the prime hits are. -/
theorem same_width {r t p q : ℕ} (tp : 0 < t) (lo : 2^r*t ≤ p) (hi : q < 2^r*(t+1)) :
    ∃ w, 2^w ≤ p ∧ q < 2^(w+1) := by
  let e := Nat.log 2 t
  refine ⟨r+e,?_,?_⟩
  · rw [pow_add]
    exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 tp.ne')).trans lo
  · rw [Nat.add_assoc,pow_add]
    exact hi.trans_le (Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide : 1<2) t))

private theorem admissible {A c step J : ℕ} (sd : step ∣ A)
    (small : ∀ l, l.Prime → l ≤ J → l ∣ A)
    (constants : ∀ i < J, (c+step*i).Coprime A) :
    ∀ l, l.Prime → ∃ n : ℕ, ∀ i < J, ¬ l ∣ A*n+c+step*i := by
  intro l pr
  letI : Fact l.Prime := ⟨pr⟩
  by_cases lA : l ∣ A
  · refine ⟨0,fun i hi => ?_⟩
    simpa only [mul_zero,zero_add] using
      pr.coprime_iff_not_dvd.mp ((constants i hi).coprime_dvd_right lA).symm
  · have az : (A:ZMod l)≠0 := fun h => lA ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h)
    have sz : (step:ZMod l)≠0 := fun h => lA (((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h).trans sd)
    let n : ZMod l := (step-c)/A
    have shift : (A:ZMod l)*n+c=step := by dsimp only [n]; field_simp
    refine ⟨n.val,?_⟩
    intro i hi div
    have ip : i+1 < l := by
      have large : J < l := lt_of_not_ge (fun less => lA (small l pr less))
      omega
    have iz : ((i+1:ℕ):ZMod l)≠0 := fun h =>
      (Nat.not_dvd_of_pos_of_lt (by omega) ip) ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h)
    have zz := (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr div
    push_cast at zz iz
    rw [ZMod.natCast_zmod_val,shift,show (step:ZMod l)+step*i=step*(i+1) by ring] at zz
    exact (mul_ne_zero sz iz) zz

private theorem tag_four (H u : ℕ) : tag H u % 4 = 1 := by
  obtain ⟨v,hv⟩ : 2 ∣ base H := Nat.dvd_factorial (by decide) (by omega)
  rw [tag,hv,show (u*(2*v))^2+1=4*(u*v)^2+1 by ring]
  omega

private theorem nonsquare_four {t d : ℕ} (od : Odd t) (neg : jacobiSym (d:ℤ) t = -1) :
    ¬IsSquare ((4*d:ℕ):ZMod t) := by
  have two : (2:ℤ).gcd t = 1 := by exact_mod_cast od.coprime_two_left
  have four : jacobiSym 4 t = 1 := jacobiSym.sq_one' two
  have h : jacobiSym ((4*d:ℕ):ℤ) t = -1 := by
    rw [Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,four,neg,one_mul]
  simpa only [Int.cast_natCast] using ZMod.nonsquare_of_jacobiSym_eq_neg_one h

/-- Under the two stated classical inputs, a fixed finite gap bound works
for arbitrarily large prime pairs of exactly the same binary width, while all
positive distances through K*p have no mixed fractional collision. -/
theorem balanced {J : ℕ} (jpos : 0 < J) (runs : CharacterRuns J) (cluster : PrimePairs J) (K : ℕ) :
    ∃ D > 0, ∀ T : ℕ, ∃ p q w : ℕ, T < p ∧ p.Prime ∧ q.Prime ∧
      p < q ∧ q-p ≤ D ∧ 2^w ≤ p ∧ q < 2^(w+1) ∧
      ∀ h ∈ Icc 1 (K*p), ∀ a : ZMod (p*q), ¬DedekindLagCounts.mixed (h:ZMod (p*q)) a := by
  classical
  obtain ⟨L,patterns⟩ := runs
  let E := K*J
  let H := max L (max J E)
  let s := 2*base H
  let M := ∏ u ∈ Icc 1 E, tag H u
  let r := 2+s*J
  let W := 2^r
  let Q := W*s
  let A := Q*M
  have sp : 0 < s := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  have mp : 0 < M := prod_pos fun u _ => (tag_odd H u).pos
  have wp : 0 < W := pow_pos (by decide) _
  have ap : 0 < A := Nat.mul_pos (Nat.mul_pos wp sp) mp
  have room : 1+s*J < W := (by have := (Nat.lt_two_pow_self : r < 2^r); dsimp [r,W] at *; omega)
  have sm : s.Coprime M := Nat.Coprime.prod_right fun u _ => tag_coprime_base H u
  have s2 : 2 ∣ s := dvd_mul_right ..
  have qm : Q.Coprime M := Nat.coprime_mul_iff_left.mpr
    ⟨(sm.coprime_dvd_left s2).pow_left r,sm⟩
  have eH : E ≤ H := (le_max_right ..).trans (le_max_right ..)
  have jH : J ≤ H := (le_max_left ..).trans (le_max_right ..)
  obtain ⟨x,xc,xsign⟩ := local_data (le_max_left L (max J E)) eH patterns
  let c := Nat.chineseRemainder qm 1 x
  have qa : Q ∣ A := dvd_mul_right ..
  have sa : s ∣ A := (dvd_mul_left s W).trans qa
  have wa : W ∣ A := (dvd_mul_right W s).trans qa
  have wm : c.val ≡ 1 [MOD W] := c.property.1.of_dvd (dvd_mul_right W s)
  have constUnit (i) (hi : i < J) : (c.val+s*i).Coprime A := by
    apply Nat.Coprime.mul_right _ (((c.property.2.add_right (s*i)).gcd_eq).trans (xc i hi))
    apply Nat.coprime_of_dvd
    intro l pr div lq
    have ls : l ∣ s := (pr.dvd_mul.mp lq).elim (fun h => (pr.dvd_of_dvd_pow h).trans s2) id
    have c1 := c.property.1.of_dvd lq
    have sum := c1.add ((ls.trans (dvd_mul_right s i)).modEq_zero_nat)
    exact pr.not_dvd_one ((sum.dvd_iff (dvd_refl _)).mp div)
  have adm := admissible sa (fun l pr lj =>
    (Nat.dvd_factorial pr.pos (show l ≤ 2*H+2 by omega)).trans
      ((dvd_mul_left (base H) 2).trans sa)) constUnit
  refine ⟨s*J,Nat.mul_pos sp jpos,?_⟩
  intro T
  obtain ⟨n,nt,i,j,ij,jj,pp,qp⟩ := cluster A c.val s ap sp adm (max T (max 4 W))
  let o := A*n+c.val
  let p := o+s*i
  let q := o+s*j
  let d := s*(j-i)
  have ii := ij.trans jj
  have pq : p < q := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left ij sp) _
  have gap : q = p+d := by
    have parts : s * (i+(j-i)) = s*j := congrArg (s*·) (show i + (j-i) = j by omega)
    rw [Nat.mul_add] at parts
    dsimp only [q,p,d]
    omega
  have np : n ≤ o := (Nat.le_mul_of_pos_left n ap).trans (Nat.le_add_right ..)
  have nw : W < o := (lt_of_le_of_lt ((le_max_right 4 W).trans (le_max_right ..)) nt).trans_le np
  have oc : o ≡ 1 [MOD W] :=
    (by simpa using ((wa.trans (dvd_mul_right A n)).modEq_zero_nat.add wm))
  obtain ⟨b,hb⟩ := (Nat.modEq_iff_dvd' (show 1 ≤ o by omega)).mp oc.symm
  have origin : o=1+W*b := by omega
  have bp : 0 < b := Nat.pos_of_ne_zero (fun z => by subst b; simp at origin; omega)
  have low : W*b ≤ p := by dsimp [p]; omega
  have high : q < W*(b+1) := by
    dsimp [q]; rw [origin,mul_add,mul_one]
    have := Nat.mul_le_mul_left s jj.le
    omega
  obtain ⟨w,lo,hi⟩ := same_width bp low high
  have tpres := lt_of_le_of_lt (le_max_left ..) nt
  refine ⟨p,q,w,tpres.trans_le (np.trans (Nat.le_add_right ..)),pp,qp,pq,?_,lo,hi,?_⟩
  · rw [gap,Nat.add_sub_cancel_left]
    exact Nat.mul_le_mul_left s (by omega)
  apply exclude_lags pp qp pq gap
  intro k hk
  let u := k*(j-i)
  have uk : u ∈ Icc 1 E := mem_Icc.mpr
    ⟨Nat.mul_pos (mem_Icc.mp hk).1 (Nat.sub_pos_of_lt ij),
      Nat.mul_le_mul (mem_Icc.mp hk).2 (by omega)⟩
  have dr : (k*d)^2+4=4*tag H u := by dsimp [d,s,tag,u]; ring
  have non (a) (aJ : a < J) (pa : (o+s*a).Prime) :
      ¬IsSquare (((k*d:ℕ):ZMod (o+s*a))^2+4) := by
    let t := o+s*a
    have big : 4 < t :=
      (lt_of_le_of_lt ((le_max_left 4 W).trans (le_max_right ..)) nt).trans_le
        (np.trans (Nat.le_add_right ..))
    have tc : t ≡ x+s*a [MOD M] := by
      have zero := ((dvd_mul_left M Q).trans (dvd_mul_right A n)).modEq_zero_nat
      exact (by simpa [t,o] using (zero.add c.property.2).add_right (s*a))
    have agree := jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr (tc.of_dvd (dvd_prod_of_mem _ uk)))
    have od := pa.odd_of_ne_two (by change t≠2; omega)
    have negative : jacobiSym (tag H u:ℤ) t = -1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four (tag_four H u) od]
      exact agree.trans (xsign a aJ u uk)
    have ns := nonsquare_four od negative
    rw [←dr] at ns
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] using ns
  exact ⟨non i ii pp,non j jj qp⟩

/-- For a fixed gap bound, once p exceeds its square the first Fermat midpoint
already gives the true split. The obstruction is specific to the score comparison. -/
theorem first_fermat {p q D : ℕ} (po : Odd p) (qo : Odd q) (pq : p ≤ q)
    (close : q-p ≤ D) (large : D^2 < p) :
    let a := ceilSqrt (p*q)
    let b := (q-p)/2
    a-b=p ∧ a+b=q ∧ a^2=p*q+b^2 := by
  let b := (q-p)/2
  obtain ⟨i,pi⟩ := po
  obtain ⟨j,qj⟩ := qo
  have shape : q=p+2*b := by dsimp [b]; omega
  have bound : b^2 < p := (Nat.pow_le_pow_left (by dsimp [b]; omega : b≤D) 2).trans_lt large
  let a := p+b
  have pos : 0 < a := by dsimp [a]; omega
  have sq : a^2 = p*q+b^2 := by dsimp [a]; rw [shape]; ring
  have prev : (a-1)^2 < p*q := by
    have e : a-1+1=a := by omega
    have square := congrArg (fun x : ℕ => x^2) e
    dsimp only at square
    have pa : p≤a := Nat.le_add_right p b
    nlinarith only [square,e,sq,bound,pa]
  have eq : ceilSqrt (p*q) = a := by
    apply le_antisymm (ceilSqrt_le_iff.mpr (by omega))
    by_contra! h
    exact (not_le_of_gt prev) (ceilSqrt_le_iff.mp (by omega : ceilSqrt (p*q) ≤ a-1))
  change ceilSqrt (p*q)-b=p ∧ ceilSqrt (p*q)+b=q ∧ (ceilSqrt (p*q))^2=p*q+b^2
  rw [eq]
  exact ⟨by dsimp [a]; omega,by dsimp [a]; omega,sq⟩

end PrimeFactors.DedekindBalancedLagAvoidance
