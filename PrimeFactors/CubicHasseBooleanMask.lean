import PrimeFactors.CubicHasseBooleanDifferences
import PrimeFactors.CubicHasseUnitTwists
import PrimeFactors.CubicHasseSeparation
import PrimeFactors.CubicDiscriminantEllipticCM

/-! The Boolean answer to a zero test on the full mixed cubic reading.
Nonzero exceptional translations come in triples over the split prime. -/
noncomputable section
namespace PrimeFactors.CubicHasseBooleanMask
open Finset Polynomial CubicHasseCoefficient CubicHasseSextic CubicHasseUnitTwists
open CubicHasseSeparation CubicHasseBooleanDifferences
open scoped Polynomial Classical
open private local_read from PrimeFactors.CubicHasseSeparation
open private deg survives from PrimeFactors.CubicHasseSextic
open private cubes kernel_card from PrimeFactors.CubicDiscriminantEllipticCM
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

noncomputable def zeroSites (a : ℕ) (b : ZMod q) : Finset (ZMod q) :=
  univ.filter fun t => (shift (model b) (3*a+2)).eval t=0

/-- Attained nonzero cubes at which the compressed polynomial vanishes. -/
noncomputable def cubeRoots (a : ℕ) (b : ZMod q) : Finset (ZMod q) :=
  univ.filter fun y => y≠0 ∧ (∃x : ZMod q,x^3=y) ∧ (compressed a b).eval y=0

noncomputable def zeroAnswer (n : ℕ) (b c : ℤ) : ℤ := if (reading (model b) n c:ZMod n)=0 then 1 else 0

omit [Fact p.Prime] in
theorem cross_eval (a : ℕ) (b t : ZMod q) :
    (shift (model b) (3*a+2)).eval t=t^2*(compressed a b).eval (t^3) := by
  rw [expand_identity,eval_mul,eval_pow,eval_X]
  rw [show expand (ZMod q) 3 (compressed a b)=(compressed a b).comp (X^3) by rfl,
    eval_comp,eval_pow,eval_X]

private theorem cube_fiber {y : ZMod q} (nz : y≠0) (hit : ∃w : ZMod q,w^3=y) (split : q%3=1) :
    (cubes y).card=3 := by
  obtain ⟨w,hw⟩:=hit
  have wn : w≠0 := by intro z; rw [z,zero_pow (by decide : 3≠0)] at hw;exact nz hw.symm
  let e:=Equiv.mulLeft₀ w wn
  have E : (cubes (1:ZMod q)).map e.toEmbedding=cubes y := by
    ext x;obtain ⟨t,rfl⟩:=e.surjective x
    rw [mem_map_equiv,e.symm_apply_apply]
    simp only [cubes,mem_filter,mem_univ,true_and,e,Equiv.mulLeft₀_apply,mul_pow,hw]
    exact ⟨fun h=>by rw [h,mul_one],fun h=>mul_left_cancel₀ nz (h.trans (mul_one y).symm)⟩
  rw [←E,card_map,kernel_card (by omega)]

/-- Every retained cube has three preimages and the distinguished translation
zero contributes exactly once, regardless of the polynomial's multiplicities. -/
theorem cardinal (a : ℕ) (b : ZMod q) (split : q%3=1) :
    (zeroSites a b).card=1+3*(cubeRoots a b).card := by
  let S := (zeroSites a b).erase 0
  let Y := cubeRoots a b
  have zero : 0∈zeroSites a b := by simp [zeroSites,cross_eval]
  have maps : Set.MapsTo (fun x : ZMod q => x^3) (S : Set (ZMod q)) Y := by
    intro x hx
    obtain ⟨nz,h⟩:=mem_erase.mp hx
    have h' := (mem_filter.mp h).2
    rw [cross_eval,mul_eq_zero,or_iff_right (pow_ne_zero _ nz)] at h'
    exact mem_filter.mpr ⟨mem_univ _,pow_ne_zero _ nz,⟨x,rfl⟩,h'⟩
  have sz (y : ZMod q) (hy : y∈Y) : (S.filter fun x => x^3=y).card=3 := by
    obtain ⟨nz,⟨w,hw⟩,root⟩ := (mem_filter.mp hy).2
    have eq : (S.filter fun x => x^3=y)=cubes y := by
      ext x
      simp only [cubes,mem_filter,mem_univ,true_and]
      refine ⟨And.right,fun eq => ⟨?_,eq⟩⟩
      have xn : x≠0 := by intro z; rw [z,zero_pow (by decide : 3≠0)] at eq; exact nz eq.symm
      exact mem_erase.mpr ⟨xn,mem_filter.mpr ⟨mem_univ _,by rw [cross_eval,eq,root,mul_zero]⟩⟩
    rw [eq,cube_fiber nz ⟨w,hw⟩ split]
  have count:=card_eq_sum_card_fiberwise maps
  rw [sum_congr rfl sz,sum_const,nsmul_eq_mul] at count
  have rem := card_erase_add_one zero
  change S.card+1=(zeroSites a b).card at rem
  change (zeroSites a b).card=1+3*Y.card
  change S.card=Y.card*3 at count
  omega

/-- The mask is nonempty and proper for the mixed family throughout the
balanced band `p<2*q`. -/
theorem proper {a : ℕ} (hp : p=6*a+5) (split : q%3=1) (band : 3*a+2<q)
    {b : ZMod q} (unit : b≠0) : (zeroSites a b).Nonempty ∧ (zeroSites a b).card<q := by
  refine ⟨⟨0,by simp [zeroSites,cross_eval]⟩,?_⟩
  have cap : (zeroSites a b).card≤(shift (model b) (3*a+2)).natDegree := by
    apply card_le_degree_of_subset_roots
    intro x hx; exact (mem_roots (cross_nonzero hp split band unit)).mpr (mem_filter.mp hx).2
  exact cap.trans_lt ((degree (deg _) _).trans_lt band)

/-- The 0/1 value is taken after testing equality in the full composite ring. -/
theorem actual {a k : ℕ} (hp : p=6*a+5) (hq : q=2*k+1) (split : q%3=1)
    {b : ℤ} (unit : (b:ZMod q)≠0) (t : ℤ) :
    zeroAnswer (p*q) b t = mask ℤ (zeroSites a (b:ZMod q)) (t:ZMod q) := by
  have half : p=2*(3*a+2)+1 := by omega
  let F:=model b
  have red (r : ℕ) : reduction F r=model (b:ZMod r) := by simp [reduction,F,model]
  have e:=ZMod.chineseRemainder ((Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr
    (show p≠q by omega))
  have equiv (v : ℤ) : (v:ZMod (p*q))=0 ↔ (v:ZMod p)=0 ∧ (v:ZMod q)=0 := by
    rw [←e.injective.eq_iff,map_intCast,map_zero,Prod.ext_iff];rfl
  have left : (reading F (p*q) t:ZMod p)=0 := by
    rw [local_read half hq (deg _),red,CubicHasseSextic.coefficient,if_neg (by omega),zero_mul]
  have non : (((model (b:ZMod q))^k).coeff (2*k))≠0 := (survives (by omega : k<q) unit).mpr (by omega)
  have right : (reading F (p*q) t:ZMod q)=0 ↔ (t:ZMod q)∈zeroSites a (b:ZMod q) := by
    rw [Nat.mul_comm p q,local_read hq half (deg _),red,mul_eq_zero,or_iff_right non]
    simp [zeroSites]
  change (if (reading F (p*q) t:ZMod (p*q))=0 then (1:ℤ) else 0)=_
  simp only [equiv,left,true_and,right,mask]

omit [Fact q.Prime] in
/-- A unit multiplier and arbitrary offset preserve positive differences of a numeric
reading up to the multiplier. Applying a Boolean zero test *after* an offset
nonzero modulo the inert prime can instead erase the entire observation. -/
theorem affine_erases {a k : ℕ} (hp : p=6*a+5) (hq : q=2*k+1) (b c u v : ℤ)
    (offset : (v:ZMod p)≠0) : ¬((u*reading (model b) (p*q) c+v:ℤ):ZMod (p*q))=0 := by
  have half : p=2*(3*a+2)+1 := by omega
  have left : (reading (model b) (p*q) c:ZMod p)=0 := by
    rw [local_read half hq (deg _),show reduction (model b) p=model (b:ZMod p) by simp [reduction,model],
      CubicHasseSextic.coefficient,if_neg (by omega),zero_mul]
  intro zero
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp zero
  have pd : (p:ℤ)∣((p*q:ℕ):ℤ) := by simp
  have res := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (pd.trans z)
  exact offset (by simpa only [Int.cast_add,Int.cast_mul,left,mul_zero,zero_add] using res)

/-- In a black box promised only to have shape `t²P(t³)`, fewer than one
query per nonzero cube orbit cannot certify even whether the only zero is zero.
Both compatible polynomials have degree at most five. -/
theorem missing_orbit (queries : Finset (ZMod q)) (few : 3*queries.card<q-1) :
    ∃u : ZMod q,u≠0 ∧
      (∀t∈queries,(t^2*(t^3-u^3)=0 ↔ t^2=0)) ∧ u^2*(u^3-u^3)=0 ∧ u^2≠0 := by
  have absent : ∃u : ZMod q,u≠0 ∧ ∀t∈queries,t^3≠u^3 := by
    by_contra! all
    have cover : (univ.erase (0:ZMod q))⊆queries.biUnion (fun t => cubes (t^3)) := by
      intro x hx
      obtain ⟨t,ht,eq⟩:=all x (mem_erase.mp hx).1
      exact mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨mem_univ _,eq.symm⟩⟩
    have cap (t : ZMod q) : (cubes (t^3)).card≤3 := by
      let F : (ZMod q)[X] := X^3-C (t^3)
      have degree : F.natDegree=3 := natDegree_X_pow_sub_C
      apply le_trans _ degree.le
      apply card_le_degree_of_subset_roots
      intro x hx
      apply (mem_roots (monic_X_pow_sub_C _ (by decide : 3≠0)).ne_zero).mpr
      simp [F, (mem_filter.mp hx).2]
    have order := (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum (fun t _ => cap t)))
    simp only [card_erase_of_mem (mem_univ _),card_univ,ZMod.card,sum_const,nsmul_eq_mul] at order
    change q-1≤queries.card*3 at order
    omega
  obtain ⟨u,nz,avoid⟩:=absent
  refine ⟨u,nz,?_,by simp,pow_ne_zero _ nz⟩
  intro t ht
  exact mul_eq_zero.trans (or_iff_left (sub_ne_zero.mpr (avoid t ht)))

private theorem transfer {r : ℕ} (f : ℤ→ℤ) (S : Finset (ZMod q)) (agree : ∀ t,f t=mask ℤ S (t:ZMod q))
    (k : ℕ) (step x : ℤ) : (((fwdDiff step)^[k] f x:ℤ):ZMod r)=
      (fwdDiff (step:ZMod q))^[k] (mask (ZMod r) S) (x:ZMod q) := by
  induction k generalizing x with
  | zero => simp [agree,mask]
  | succ k ih => simp only [Function.iterate_succ_apply',fwdDiff,Int.cast_sub,ih,Int.cast_add]

/-- The actual integer bit has a constant top difference modulo q. Modulo p
there is a nonzero starting point at every order, so no finite degree works
for all starts in the composite ring either. -/
theorem observed {a j : ℕ} (hp : p=6*a+5) (hq : q=2*j+1) (split : q%3=1)
    (band : 3*a+2<q) {b : ℤ} (unit : (b:ZMod q)≠0) :
    let S:=zeroSites a (b:ZMod q)
    let f:=zeroAnswer (p*q) b
    (∀x : ℤ,(((fwdDiff (1:ℤ))^[q-1] f x:ℤ):ZMod q)=S.card) ∧
      ∀k : ℕ, ∃x : ℤ, (((fwdDiff (1:ℤ))^[k] f x:ℤ):ZMod p)≠0 := by
  let S:=zeroSites a (b:ZMod q)
  let f:=zeroAnswer (p*q) b
  have tr (r k : ℕ) (x : ℤ) : (((fwdDiff (1:ℤ))^[k] f x:ℤ):ZMod r)=
      (fwdDiff (1:ZMod q))^[k] (mask (ZMod r) S) (x:ZMod q) := by
    simpa only [Int.cast_one] using transfer (r:=r) f S (actual hp hq split unit) k 1 x
  constructor
  · intro x
    exact (tr q _ x).trans (peak S one_ne_zero (x:ZMod q)).1
  · intro k
    by_contra! h
    have van (x : ZMod q) : (fwdDiff (1:ZMod q))^[k] (mask (ZMod p) S) x=0 := by
      simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using (tr p k (x.val:ℤ)).symm.trans (h x.val)
    have nq : (q:ZMod p)≠0 := by
      rw [ne_eq,ZMod.natCast_zmod_eq_zero_iff_dvd,Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : q.Prime)]
      omega
    obtain ⟨mem,low⟩:=proper hp split band unit
    change S.Nonempty at mem
    change S.card<q at low
    obtain ⟨u,hu⟩:=mem
    obtain ⟨v,hv⟩ : ∃ v,v∉S := by
      by_contra! hh
      rw [eq_univ_of_forall hh,card_univ,ZMod.card] at low
      omega
    have c := constant_of_vanishing nq (mask (ZMod p) S) k van
    have equal := (c u).trans (c v).symm
    simp [mask,hu,hv] at equal

/-- Whole-grid equality after an integral lag is equivalent to divisibility by q. -/
theorem periods {a j : ℕ} (hp : p=6*a+5) (hq : q=2*j+1) (split : q%3=1)
    (band : 3*a+2<q) {b : ℤ} (unit : (b:ZMod q)≠0) (lag : ℤ) :
    (∀t,zeroAnswer (p*q) b (t+lag)=zeroAnswer (p*q) b t) ↔ (q:ℤ)∣lag := by
  let S:=zeroSites a (b:ZMod q)
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro all
    by_contra nz
    obtain ⟨occ,properS⟩:=proper hp split band unit
    have low:=support S occ properS nz 1 (Fact.out : q.Prime).one_lt
    have z (x : ZMod q) : (fwdDiff (lag:ZMod q))^[1] (mask (ZMod q) S) x=0 := by
      have tr:=transfer (r:=q) (zeroAnswer (p*q) b) S (actual hp hq split unit) 1 lag (x.val:ℤ)
      simp only [Function.iterate_one,fwdDiff,all,sub_self,Int.cast_zero,Int.cast_natCast,ZMod.natCast_zmod_val] at tr
      exact tr.symm
    simp only [Function.iterate_one] at z low
    simp [z] at low
  · intro e t
    simp only [actual hp hq split unit,Int.cast_add,e,add_zero]

end PrimeFactors.CubicHasseBooleanMask
