import PrimeFactors.VariableLucasRank
import PrimeFactors.TraceThreeLucasReadout

/-! What two ordinary scalar Lucas readings say about an odd semiprime at
arbitrary integral parameters. The parameter validity tests use the product. -/
namespace PrimeFactors.VariableLucasReadout

open VariableLucasRank CyclotomicPascal
open private PrimeFactors.TraceThreeLucasReadout.saturated from PrimeFactors.TraceThreeLucasReadout

private theorem factor_unit {z : ℤ} {p n : ℕ} (pp : p.Prime) (pn : p∣n) (cop : z.natAbs.Coprime n) :
    (z:ZMod p)≠0 := by
  intro h;apply pp.coprime_iff_not_dvd.mp (cop.symm.coprime_dvd_left pn)
  exact Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h)

/-- A miss at E/r certifies the whole known r-power in both signed prime
neighbors. The gcd checks on Q and the discriminant are product-only. -/
theorem power_common (P Q : ℤ) {p q r k : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : 2<p) (qo : 2<q) (qc : Q.natAbs.Coprime (p*q))
    (dc : (discriminant P Q).natAbs.Coprime (p*q)) (rp : r.Prime)
    (power : r^k∣index (discriminant P Q) (p*q))
    (pass : p*q∣term P Q (index (discriminant P Q) (p*q)))
    (miss : ¬p*q∣term P Q (index (discriminant P Q) (p*q)/r)) :
    r^k∣(index (discriminant P Q) p).gcd (index (discriminant P Q) q) := by
  have pQ:=factor_unit pp (dvd_mul_right ..) qc
  have qQ:=factor_unit qp (dvd_mul_left ..) qc
  have pD:=factor_unit pp (dvd_mul_right ..) dc
  have qD:=factor_unit qp (dvd_mul_left ..) dc
  obtain ⟨u,_,U⟩:=local_rank P Q pp po pQ pD
  obtain ⟨v,_,V⟩:=local_rank P Q qp qo qQ qD
  have tag (j : ℕ) : p*q∣term P Q j ↔ u.lcm v∣j := by
    rw [Nat.lcm_dvd_iff]
    exact ⟨fun h=>⟨(U j).mp ((dvd_mul_right ..).trans h),(V j).mp ((dvd_mul_left ..).trans h)⟩,
      fun h=>((Nat.coprime_primes pp qp).mpr ne).mul_dvd_of_dvd_of_dvd ((U j).mpr h.1) ((V j).mpr h.2)⟩
  exact (PrimeFactors.TraceThreeLucasReadout.saturated rp power ((tag _).mp pass)
    (fun d=>miss ((tag _).mpr d))).trans ((tag _).mp (common_term P Q pp qp ne po qo pQ qQ pD qD pass))

/-- A unit residue at the divisor index certifies the full prime power in
both actual local ranks, as well as in the two signed neighbors. -/
theorem unit_miss_ranks (P Q : ℤ) {p q r k : ℕ} (pp : p.Prime) (qp : q.Prime)
    (po : 2<p) (qo : 2<q) (qc : Q.natAbs.Coprime (p*q))
    (dc : (discriminant P Q).natAbs.Coprime (p*q)) (rp : r.Prime)
    (power : r^k∣index (discriminant P Q) (p*q))
    (pass : p*q∣term P Q (index (discriminant P Q) (p*q)))
    (miss : (term P Q (index (discriminant P Q) (p*q)/r)).Coprime (p*q)) :
    ∃u v : ℕ, (∀j,p∣term P Q j ↔ u∣j) ∧ (∀j,q∣term P Q j ↔ v∣j) ∧ r^k∣u ∧ r^k∣v := by
  have one {s : ℕ} (sp : s.Prime) (so : 2<s) (div : s∣p*q) :
      ∃u : ℕ, (∀j,s∣term P Q j ↔ u∣j) ∧ r^k∣u := by
    obtain ⟨u,_,rank⟩:=local_rank P Q sp so (factor_unit sp div qc) (factor_unit sp div dc)
    refine ⟨u,rank,PrimeFactors.TraceThreeLucasReadout.saturated rp power ((rank _).mp (div.trans pass)) ?_⟩
    exact fun h=>(sp.coprime_iff_not_dvd.mp (miss.symm.coprime_dvd_left div)) ((rank _).mpr h)
  obtain ⟨u,U,R⟩:=one pp po (dvd_mul_right ..)
  obtain ⟨v,V,S⟩:=one qp qo (dvd_mul_left ..)
  exact ⟨u,v,U,V,R,S⟩

/-- The arithmetic statement also works for a composite common divisor. -/
theorem signed (D : ℤ) {p q H : ℕ} (pp : p.Prime) (qp : q.Prime)
    (dc : D.natAbs.Coprime (p*q)) (known : H∣(index D p).gcd (index D q)) :
    (jacobiSym D q)*(p:ℤ)+(jacobiSym D p)*(q:ℤ) ≡ (p:ℤ)*q+jacobiSym D (p*q) [ZMOD (H:ℤ)^2] := by
  letI : Fact p.Prime:=⟨pp⟩;letI : Fact q.Prime:=⟨qp⟩
  have u:=symbol_cases (factor_unit pp (dvd_mul_right ..) dc)
  have v:=symbol_cases (factor_unit qp (dvd_mul_left ..) dc)
  have hp:=known.trans (Nat.gcd_dvd_left ..);have hq:=known.trans (Nat.gcd_dvd_right ..)
  rw [←Int.natCast_dvd_natCast,index_cast pp.pos u] at hp
  rw [←Int.natCast_dvd_natCast,index_cast qp.pos v] at hq
  rw [Int.modEq_iff_dvd,jacobiSym.mul_right' D pp.ne_zero qp.ne_zero,sq]
  convert mul_dvd_mul hp hq using 1;ring

/-- The public Jacobi sign selects the sum or the unsigned gap. -/
theorem readout (P Q : ℤ) {p q r k : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : 2<p) (qo : 2<q) (qc : Q.natAbs.Coprime (p*q))
    (dc : (discriminant P Q).natAbs.Coprime (p*q)) (rp : r.Prime)
    (power : r^k∣index (discriminant P Q) (p*q))
    (pass : p*q∣term P Q (index (discriminant P Q) (p*q)))
    (miss : ¬p*q∣term P Q (index (discriminant P Q) (p*q)/r)) :
    let M:=((r^k:ℕ):ℤ)^2
    (jacobiSym (discriminant P Q) (p*q)=1 →
      (p:ℤ)+q ≡ (p:ℤ)*q+1 [ZMOD M] ∨ -((p:ℤ)+q) ≡ (p:ℤ)*q+1 [ZMOD M]) ∧
    (jacobiSym (discriminant P Q) (p*q)= -1 →
      (q:ℤ)-p ≡ (p:ℤ)*q-1 [ZMOD M] ∨ -((q:ℤ)-p) ≡ (p:ℤ)*q-1 [ZMOD M]) := by
  letI : Fact p.Prime:=⟨pp⟩;letI : Fact q.Prime:=⟨qp⟩
  have h:=signed _ pp qp dc (power_common P Q pp qp ne po qo qc dc rp power pass miss)
  have prod:=jacobiSym.mul_right' (discriminant P Q) pp.ne_zero qp.ne_zero
  rw [prod] at h ⊢
  rcases symbol_cases (factor_unit pp (dvd_mul_right ..) dc) with a|a <;>
    rcases symbol_cases (factor_unit qp (dvd_mul_left ..) dc) with b|b <;>
    simp only [a,b,one_mul,mul_one,neg_one_mul,mul_neg,neg_neg,neg_add_rev,sub_eq_add_neg] at h ⊢ <;>
    simp_all [add_comm,add_left_comm,add_assoc]

private theorem pair_add (P Q : ℤ) (i j : ℕ) :
    let u:=lucasU P Q
    u (i+j)=u i*u (j+1)+(u (i+1)-P*u i)*u j ∧
    u (i+j+1)=u (i+1)*u (j+1)-Q*u i*u j := by
  let u:=lucasU P Q
  change u (i+j)=_ ∧ u (i+j+1)=_
  have rec (t : ℕ) : u (t+2)=P*u (t+1)-Q*u t := rfl
  induction j with
  | zero=>simp [u,lucasU]
  | succ j ih=>
    change u (i+j+1)=u i*u (j+2)+(u (i+1)-P*u i)*u (j+1) ∧
      u (i+j+2)=u (i+1)*u (j+2)-Q*u i*u (j+1)
    change u (i+j)=u i*u (j+1)+(u (i+1)-P*u i)*u j ∧ u (i+j+1)=u (i+1)*u (j+1)-Q*u i*u j at ih
    rw [rec j,rec (i+j),ih.1,ih.2];constructor <;> ring

/-- One step doubles the index and optionally advances it once. -/
private noncomputable def step {R : Type*} [CommRing R] (P Q : R) (bit : Bool) (v : R×R) : R×R :=
  let c:=v.1*(2*v.2-P*v.1)
  let d:=v.2^2-Q*v.1^2
  if bit then (d,P*d-Q*c) else (c,d)

private theorem double_step (P Q : ℤ) (n j : ℕ) (b : Bool) :
    step (P:ZMod n) Q b ((lucasU P Q j:ZMod n),(lucasU P Q (j+1):ZMod n))=
      ((lucasU P Q (Nat.bit b j):ZMod n),(lucasU P Q (Nat.bit b j+1):ZMod n)) := by
  obtain ⟨u,v⟩:=pair_add P Q j j
  have B : (lucasU P Q (j+j):ZMod n)=
      (lucasU P Q j:ZMod n)*(2*(lucasU P Q (j+1):ZMod n)-P*lucasU P Q j):=by
    have z:=congrArg (Int.cast : ℤ→ZMod n) u;push_cast at z;linear_combination z
  have C : (lucasU P Q (j+j+1):ZMod n)=(lucasU P Q (j+1):ZMod n)^2-Q*(lucasU P Q j:ZMod n)^2:=by
    have z:=congrArg (Int.cast : ℤ→ZMod n) v;push_cast at z;linear_combination z
  have D : (lucasU P Q (j+j+2):ZMod n)=P*(lucasU P Q (j+j+1):ZMod n)-Q*(lucasU P Q (j+j):ZMod n):=by
    rw [lucasU,Int.cast_sub,Int.cast_mul,Int.cast_mul]
  cases b <;> simp [step,Nat.bit_val,Nat.two_mul,B,C,D]

/-- Read exactly `bits` binary places of j, reducing both entries modulo n
at each place. The correctness theorem requires j < 2^bits. -/
noncomputable def pair (P Q : ℤ) (n : ℕ) : ℕ → ℕ → ZMod n × ZMod n
  | 0, _ => (0,1)
  | bits+1,j=>step (P:ZMod n) Q (decide (j%2=1)) (pair P Q n bits (j/2))

theorem pair_eq (P Q : ℤ) (n bits j : ℕ) (room : j<2^bits) :
    pair P Q n bits j=((lucasU P Q j:ZMod n),(lucasU P Q (j+1):ZMod n)) := by
  induction bits generalizing j with
  | zero=>
    have z : j=0:=by simpa using room
    subst j;simp [pair,lucasU]
  | succ bits ih=>
    have h : j/2<2^bits:=by rw [pow_succ] at room;omega
    have t : Nat.bit (decide (j%2=1)) (j/2)=j:=by
      rw [Nat.bit_val];by_cases z : j%2=1 <;> simp [z] <;> omega
    rw [pair,ih _ h,double_step,t]

theorem pair_zero (P Q : ℤ) (n bits j : ℕ) (room : j<2^bits) :
    (pair P Q n bits j).1=0 ↔ n∣term P Q j := by
  rw [pair_eq _ _ _ _ _ room,term_dvd_iff]; exact ZMod.intCast_zmod_eq_zero_iff_dvd ..

/-- The measured residue's ordinary gcd-one test is equivalent to the
unit premise about the integral term, including negative values of U_j. -/
theorem pair_coprime (P Q : ℤ) (n bits j : ℕ) [NeZero n] (room : j<2^bits) :
    (pair P Q n bits j).1.val.Coprime n ↔ (term P Q j).Coprime n := by
  rw [←ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val,pair_eq _ _ _ _ _ room,←ZMod.isUnit_iff_coprime]
  change IsUnit ((lucasU P Q j:ℤ):ZMod n) ↔ IsUnit (((lucasU P Q j).natAbs:ℕ):ZMod n)
  cases lucasU P Q j with
  | ofNat a=>change IsUnit (((a:ℕ):ℤ):ZMod n) ↔ IsUnit (a:ZMod n);rw [Int.cast_natCast]
  | negSucc a=>rw [Int.cast_negSucc,Int.natAbs_negSucc,IsUnit.neg_iff]

/-- The selected positive-sign reading at a 24-bit product of two 12-bit primes. -/
theorem sum_readings : index 8 10084177=10084176 ∧ index 5 10084177=10084178 ∧ jacobiSym 8 10084177=1 ∧
    (pair 2 (-1) 10084177 24 10084176).1=0 ∧ (pair 2 (-1) 10084177 22 3361392).1=3761229 ∧
    Nat.gcd 3761229 10084177=1 ∧ (pair 3 1 10084177 24 10084178).1=5279340 ∧ Nat.gcd 5279340 10084177=1 := by
  have j : jacobiSym 8 10084177=1:=by norm_num
  have j' : jacobiSym 5 10084177= -1:=by norm_num
  refine ⟨by simp [index,j],by simp [index,j'],j,?_,?_,by decide,?_,by decide⟩ <;> decide +kernel

/-- The selected mixed-sign reading at a 16-bit product of two 8-bit primes. -/
theorem gap_readings : index 13 37399=37400 ∧ index 5 37399=37398 ∧ jacobiSym 13 37399= -1 ∧
    (pair 1 (-3) 37399 16 37400).1=0 ∧ (pair 1 (-3) 37399 13 7480).1=15741 ∧
    Nat.gcd 15741 37399=1 ∧ (pair 3 1 37399 16 37398).1=31043 ∧ Nat.gcd 31043 37399=1 := by
  have j : jacobiSym 13 37399= -1:=by norm_num
  have j' : jacobiSym 5 37399=1:=by norm_num
  refine ⟨by simp [index,j],by simp [index,j'],j,?_,?_,by decide,?_,by decide⟩ <;> decide +kernel

/-- Even before knowing the primes, the measured sum has a unique lift in
the product/width window. It also satisfies the public residue modulo four. -/
theorem sum_control {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (lt : p<q)
    (lo : 2048≤p) (hi : q<4096) (N : p*q=10084177) : p+q=6482 := by
  obtain ⟨E,_,sign,hit,probe,_,_,_⟩:=sum_readings
  have passed:=(pair_zero 2 (-1) 10084177 24 10084176 (by decide)).mp hit
  have failed : ¬10084177∣term 2 (-1) 3361392:=fun h=>(by decide : (3761229:ZMod 10084177)≠0)
    (probe.symm.trans ((pair_zero 2 (-1) _ 22 _ (by decide)).mpr h))
  have D : discriminant 2 (-1)=8:=by decide
  have h:=readout 2 (-1) (r:=3) (k:=4) pp qp lt.ne (by omega) (by omega)
    (by rw [N];decide) (by rw [N,D];decide) (by decide)
    (by rw [D,N,E];decide) (by simpa only [D,N,E] using passed) (by simpa only [D,N,E] using failed)
  have signs:=h.1 (by rwa [D,N])
  have prod : (p:ℤ)*q=10084177:=by exact_mod_cast N
  rw [prod] at signs
  have px : (p:ℤ)≤4095:=by omega
  have qx : (q:ℤ)≤4095:=by omega
  have cap : (p:ℤ)+q≤6557:=by nlinarith only [mul_nonneg (sub_nonneg.mpr px) (sub_nonneg.mpr qx),prod]
  change ((p:ℤ)+q)%6561=10084178%6561 ∨ (-((p:ℤ)+q))%6561=10084178%6561 at signs
  omega

/-- The measured unsigned gap also has a unique lift for the 8-bit pair. -/
theorem gap_control {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (lt : p<q)
    (lo : 128≤p) (hi : q<256) (N : p*q=37399) : q-p=102 := by
  obtain ⟨E,_,sign,hit,probe,_,_,_⟩:=gap_readings
  have passed:=(pair_zero 1 (-3) 37399 16 37400 (by decide)).mp hit
  have failed : ¬37399∣term 1 (-3) 7480:=fun h=>(by decide : (15741:ZMod 37399)≠0)
    (probe.symm.trans ((pair_zero 1 (-3) _ 13 _ (by decide)).mpr h))
  have D : discriminant 1 (-3)=13:=by decide
  have h:=readout 1 (-3) (r:=5) (k:=2) pp qp lt.ne (by omega) (by omega)
    (by rw [N];decide) (by rw [N,D];decide) (by decide)
    (by rw [D,N,E];decide) (by simpa only [D,N,E] using passed) (by simpa only [D,N,E] using failed)
  have signs:=h.2 (by rwa [D,N])
  have prod : (p:ℤ)*q=37399:=by exact_mod_cast N
  rw [prod] at signs
  change ((q:ℤ)-p)%625=37398%625 ∨ (-((q:ℤ)-p))%625=37398%625 at signs
  omega

/-- Exact sizes of the two product/width/mod-four candidate grids and
of their intersections with the measured sum or gap classes. -/
theorem interval_counts :
    let sums:=(Finset.Icc 6352 6557).filter fun s=>s%4=2
    let gaps:=(Finset.Icc 1 108).filter fun g=>g%4=2
    sums.card=51 ∧ sums.filter (fun s=>s%6561=79 ∨ s%6561=6482)={6482} ∧
    gaps.card=27 ∧ gaps.filter (fun g=>g%625=102 ∨ g%625=523)={102} := by decide +kernel

/-- Independent multiplicative and primality checks for the selected controls. -/
theorem products : Nat.Prime 2593 ∧ Nat.Prime 3889 ∧ 2593*3889=10084177 ∧
    Nat.Prime 149 ∧ Nat.Prime 251 ∧ 149*251=37399 := by norm_num

end PrimeFactors.VariableLucasReadout
