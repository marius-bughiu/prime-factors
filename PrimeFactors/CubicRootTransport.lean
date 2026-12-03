import PrimeFactors.CubicFixedSpectra
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Transport joint cubic spectra through a multiplicative isomorphism of
the two prime-to-characteristic root-of-unity groups. -/
namespace PrimeFactors.CubicRootTransport

open CubicIrreducibleFamily CubicFixedSpectra Finset
open scoped Classical

variable {K L : Type*} [Field K] [Field L] {d : ℕ}

private noncomputable def pack (dp : 0<d) (x : K) (h : x^d=1) : rootsOfUnity d K :=
  ⟨Units.mk0 x (by rintro rfl;simp [zero_pow dp.ne'] at h),(mem_rootsOfUnity' ..).mpr h⟩

private def val (u : rootsOfUnity d K) : K := u.val.val

/-- Only the values on d-th roots occur in a transferred spectrum. -/
private noncomputable def send (dp : 0<d) (e : rootsOfUnity d K ≃* rootsOfUnity d L) (x : K) : L :=
  if h : x^d=1 then val (e (pack dp x h)) else 0

private theorem send_val (dp : 0<d) (e : rootsOfUnity d K ≃* rootsOfUnity d L) (u : rootsOfUnity d K) :
    send dp e (val u)=val (e u) := by
  have h : (val u)^d=1:=(mem_rootsOfUnity' ..).mp u.property
  have same : pack dp (val u) h=u:=by ext;rfl
  rw [send,dif_pos h,same]

private theorem send_one (dp : 0<d) (e : rootsOfUnity d K ≃* rootsOfUnity d L) :
    send dp e 1=1 := by
  change send dp e (val (1:rootsOfUnity d K))=1
  rw [send_val,map_one];rfl

private theorem send_pow (dp : 0<d) (e : rootsOfUnity d K ≃* rootsOfUnity d L)
    {x : K} (h : x^d=1) (k : ℕ) : send dp e (x^k)=(send dp e x)^k := by
  let u:=pack dp x h
  change send dp e (val (u^k))=(send dp e (val u))^k
  rw [send_val,send_val,map_pow];rfl

private theorem send_mul (dp : 0<d) (e : rootsOfUnity d K ≃* rootsOfUnity d L)
    {x y : K} (h : x^d=1) (t : y^d=1) : send dp e (x*y)=send dp e x*send dp e y := by
  let u:=pack dp x h;let v:=pack dp y t
  change send dp e (val (u*v))=send dp e (val u)*send dp e (val v)
  rw [send_val,send_val,send_val,map_mul];rfl

private theorem back (dp : 0<d) (e : rootsOfUnity d K ≃* rootsOfUnity d L)
    {x : K} (h : x^d=1) : send dp e.symm (send dp e x)=x := by
  let u:=pack dp x h
  change send dp e.symm (send dp e (val u))=val u
  rw [send_val,send_val,MulEquiv.symm_apply_apply]

private theorem fixed_map (dp : 0<d) (e : rootsOfUnity d K ≃* rootsOfUnity d L)
    {s : Multiset K} (support : ∀u∈s,u^d=1) {k : ℕ} (h : Fixed k s) :
    Fixed k (s.map (send dp e)) := by
  unfold Fixed at h ⊢
  rw [Multiset.map_map]
  calc _ = s.map (fun x=>send dp e (x^k)):=Multiset.map_congr rfl fun x hx=>(send_pow dp e (support x hx) k).symm
       _ = (s.map (·^k)).map (send dp e):=by rw [Multiset.map_map];rfl
       _ = _ :=congrArg (Multiset.map (send dp e)) h

private theorem image_row {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (dp : 0<d)
    (e : rootsOfUnity d (Ext p) ≃* rootsOfUnity d (Ext q))
    {sqfree : Bool} {r : Row p} (h : r∈localRows p q sqfree)
    (support : ∀u∈spectrum r,u^d=1) :
    ∃t∈localRows q p sqfree,spectrum t=(spectrum r).map (send dp e) := by
  let f:=send dp e
  have perm:=fixed_map dp e support (own_fixed r)
  have own:=fixed_map dp e support (mem_filter.mp h).2.1
  obtain ⟨a,b,c,word,_,_,one⟩:=CubicFixedSpectra.triple r
  have sa:=support a (word ▸ (by simp [CubicRootPermutation.roots]))
  have sb:=support b (word ▸ (by simp [CubicRootPermutation.roots]))
  have sc:=support c (word ▸ (by simp [CubicRootPermutation.roots]))
  have ab : (a*b)^d=1:=by rw [mul_pow,sa,sb,one_mul]
  have norm : f a*f b*f c=1:=by
    dsimp only [f];rw [←send_mul dp e sa sb,←send_mul dp e ab sc,one,send_one]
  have mapWord : (spectrum r).map f=CubicRootPermutation.roots (f a) (f b) (f c):=by
    rw [word];simp [CubicRootPermutation.roots]
  obtain ⟨t,tv⟩:=realize norm (mapWord ▸ own)
  have eq:=tv.trans mapWord.symm
  refine ⟨t,mem_filter.mpr ⟨mem_univ _,eq ▸ perm,fun reg=>?_⟩,eq⟩
  rw [eq]
  apply Multiset.Nodup.map_on _ ((mem_filter.mp h).2.2 reg)
  intro x hx y hy same
  exact (back dp e (support x hx)).symm.trans ((congrArg (send dp e.symm) same).trans (back dp e (support y hy)))

/-- The order divides both sixth-power exponents, so their gcd works in
both field characteristics. -/
private def modulus (p q : ℕ) := (p^6-1).gcd (q^6-1)

private theorem support_gcd {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {sqfree : Bool}
    {r : Row p} (h : r∈localRows p q sqfree) : ∀x∈spectrum r,x^(modulus p q)=1 := by
  intro x hx
  exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd (order_dvd (Fact.out : p.Prime).pos (own_fixed r) x hx)
    (order_dvd (Fact.out : q.Prime).pos (mem_filter.mp h).2.1 x hx))

private theorem ndvd {p q : ℕ} [Fact p.Prime] : ¬p∣modulus p q := by
  intro h
  have pp: p.Prime:=Fact.out
  have high : 1≤p^6:=Nat.one_le_pow _ _ pp.pos
  have dv : p∣p^6-1:=h.trans (Nat.gcd_dvd_left ..)
  have pow : p∣p^6:=dvd_pow_self _ (by decide)
  have one:=Nat.dvd_sub pow dv
  rw [show p^6-(p^6-1)=1 by omega] at one
  exact pp.not_dvd_one one

private theorem card_le {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (sqfree : Bool) :
    (localRows p q sqfree).card≤(localRows q p sqfree).card := by
  let D:=modulus p q
  have dp : 0<D:=by
    apply Nat.gcd_pos_of_pos_left
    have grow:=Nat.pow_le_pow_left (Fact.out : p.Prime).two_le 6
    omega
  letI : NeZero D:=⟨dp.ne'⟩
  have nz {s t : ℕ} [Fact s.Prime] : ((modulus s t:ℕ):Ext s)≠0:=by
    have v : ((modulus s t:ℕ):ZMod s)≠0:=fun z=>ndvd ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp z)
    simpa only [map_natCast] using (map_ne_zero (algebraMap (ZMod s) (Ext s))).mpr v
  letI : NeZero (D:Ext p):=⟨nz⟩
  letI : NeZero (D:Ext q):=⟨by simpa only [D,modulus,Nat.gcd_comm] using nz (s:=q) (t:=p)⟩
  let e : rootsOfUnity D (Ext p) ≃* rootsOfUnity D (Ext q):=mulEquivOfCyclicCardEq
    ((HasEnoughRootsOfUnity.natCard_rootsOfUnity (Ext p) D).trans
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity (Ext q) D).symm)
  let A:=localRows p q sqfree
  have existsRow (r : Row p) (h : r∈A):=image_row dp e h (support_gcd h)
  let F (r : Row p):Row q:=if h:r∈A then (existsRow r h).choose else (0,0)
  have spec (r : Row p) (h : r∈A) :
      F r∈localRows q p sqfree ∧ spectrum (F r)=(spectrum r).map (send dp e) := by
    simpa only [F,dif_pos h] using (existsRow r h).choose_spec
  apply card_le_card_of_injOn F
  · intro r hr;exact (spec r hr).1
  · intro r hr t ht same
    have mapped:=(spec r hr).2.symm.trans ((congrArg spectrum same).trans (spec t ht).2)
    have inv (u : Row p) (hu : u∈A) : ((spectrum u).map (send dp e)).map (send dp e.symm)=spectrum u:=by
      rw [Multiset.map_map]
      calc _ = (spectrum u).map (fun x=>x) := Multiset.map_congr rfl fun x hx=>back dp e (support_gcd hu x hx)
           _ = _ := Multiset.map_id' _
    exact spectrum_injective ((inv r hr).symm.trans ((congrArg (Multiset.map (send dp e.symm)) mapped).trans (inv t ht)))

/-- The number of local passing coefficient pairs is invariant under
exchanging the prime characteristic and the partner exponent. This holds
with or without the distinct-root condition for all primes, including 2,3. -/
theorem reciprocity {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (sqfree : Bool) :
    (localRows p q sqfree).card=(localRows q p sqfree).card :=
  le_antisymm (card_le sqfree) (card_le sqfree)

end PrimeFactors.CubicRootTransport
