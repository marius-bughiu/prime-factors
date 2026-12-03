import PrimeFactors.CubicPowerImage

/-! Exact preimage multiplicities of the exceptional A₂ power map. -/
namespace PrimeFactors.CubicPowerImageFibers

open Finset CubicIrreducibleFamily CubicFixedSpectra CubicPowerPermutation CubicPowerImage CubicPowerImageTorus
open CubicIrreducibleFamilyCount
open scoped Classical
open private base_root share nz from PrimeFactors.CubicPermutationTypeCoverage
open private base_free from PrimeFactors.CubicIrreducibleFamily
open private PrimeFactors.CubicRegularCoefficientCount.coefficients from PrimeFactors.CubicRegularCoefficientCount
open private counted diff from PrimeFactors.CubicIrreducibleFamilyCount
open private inverse_exponent from PrimeFactors.CubicPowerImage

variable {p q : ℕ} [Fact p.Prime]

def Triple (r : Row p) : Prop := ∃x : Ext p,spectrum r=CubicRootPermutation.roots x x x

private theorem mem_fiber {s r : Row p} : s∈fiber q r ↔ powerRow q s=r:=by simp [fiber]

/-- Every surviving irreducible output has q distinct coefficient preimages. -/
theorem irreducible_fiber (qp : q.Prime) (qm : q∣M p) {r : Row p}
    (hit : r∈subsetRows p (M p/q)) : (fiber q r).card=q := by
  let S:=fiber q r
  let Z:=fun x : Ext p=>Polynomial.nthRootsFinset q x
  have ir := (mem_filter.mp hit).1
  have sub : S⊆family p:=by
    intro s hs
    by_contra no
    have eq:=(mem_fiber.mp hs)
    exact preserves_reducible no q (eq ▸ ir)
  have both : S.biUnion roots=(roots r).biUnion Z:=by
    ext y;rw [mem_biUnion,mem_biUnion]
    constructor
    · rintro ⟨s,hs,sy⟩
      have out : y^q∈roots r:=by rw [←mem_fiber.mp hs,roots_power];exact mem_image_of_mem _ sy
      exact ⟨_,out,(Polynomial.mem_nthRootsFinset qp.pos _).mpr rfl⟩
    · rintro ⟨x,hx,yx⟩
      have eq := (Polynomial.mem_nthRootsFinset qp.pos _).mp yx
      have ym : y^(M p)=1:=by rw [←Nat.mul_div_cancel' qm,pow_mul,eq];exact all_orders hit hx
      have non : y^p≠y:=by intro fix;apply base_free ir hx;rw [←eq,←pow_mul,Nat.mul_comm,pow_mul,fix]
      obtain ⟨s,_,sy⟩:=realization ym non
      have out : x∈roots (powerRow q s):=by rw [roots_power];exact mem_image.mpr ⟨_,sy,eq⟩
      exact ⟨s,mem_fiber.mpr (share out hx (base_free ir hx)),sy⟩
  have ds : (roots r:Set (Ext p)).PairwiseDisjoint Z:=by
    intro x _ y _ ne;apply disjoint_left.mpr
    intro u ux uy
    exact ne (((Polynomial.mem_nthRootsFinset qp.pos _).mp ux).symm.trans ((Polynomial.mem_nthRootsFinset qp.pos _).mp uy))
  have every (x) (hx : x∈roots r) : (Z x).card=q:=roots_of_power qm (nz hx)
  have eq:=congrArg card both
  rw [counted sub,card_biUnion ds,sum_congr rfl every,sum_const,Nat.nsmul_eq_mul,three ir] at eq
  change S.card=q
  omega

private theorem collapsed {s : Row p} (ir : s∈family p) {x y : Ext p} (sy : y∈roots s)
    (yx : y^q=x) (fix : x^p=x) :
    spectrum (powerRow q s)=CubicRootPermutation.roots x x x := by
  have same (w : Ext p) (hw : w∈roots s) : w^q=x:=by
    rw [(orbit ir sy).1] at hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · exact yx
    · rw [←pow_mul,Nat.mul_comm,pow_mul,yx,fix]
    · have h : (y^p)^q=x:=by rw [←pow_mul,Nat.mul_comm,pow_mul,yx,fix]
      rw [←pow_mul,Nat.mul_comm,pow_mul,h,fix]
  obtain ⟨a,b,c,h,_,_,_⟩:=CubicFixedSpectra.triple s
  have values (u : Ext p) (hu : u∈CubicRootPermutation.roots a b c) : u^q=x:=
    same u (by change u∈(spectrum s).toFinset;exact Multiset.mem_toFinset.mpr (h.symm ▸ hu))
  rw [spectrum_power,h]
  simp only [CubicRootPermutation.roots,Multiset.map_add,Multiset.map_singleton]
  rw [values a (by simp [CubicRootPermutation.roots]),values b (by simp [CubicRootPermutation.roots]),
    values c (by simp [CubicRootPermutation.roots])]

private theorem triple_of_reducible_image {s : Row p} (ir : s∈family p) (red : powerRow q s∉family p) :
    Triple (powerRow q s) := by
  obtain ⟨x,hx,fix⟩:=base_root red
  rw [roots_power] at hx
  obtain ⟨y,sy,yx⟩:=mem_image.mp hx
  exact ⟨x,collapsed ir sy yx fix⟩

private theorem red_card (co : q.Coprime (p^2-1)) {r : Row p} (red : r∉family p) :
    ((fiber q r).filter (·∉family p)).card=1 := by
  obtain ⟨s,⟨hs,hi⟩,unique⟩:=one_reducible co red
  apply card_eq_one.mpr;refine ⟨s,?_⟩
  ext t;rw [mem_filter,mem_fiber,mem_singleton]
  exact ⟨fun h=>unique t h.symm,fun eq=>eq ▸ ⟨hi,hs⟩⟩

/-- All other reducible outputs have a singleton fiber. -/
theorem ordinary_fiber (co : q.Coprime (p^2-1)) {r : Row p} (red : r∉family p) (nt : ¬ Triple r) :
    (fiber q r).card=1 := by
  rw [←red_card co red]
  congr 1;symm
  exact filter_true_of_mem fun s hs ir=>nt ((mem_fiber.mp hs) ▸ triple_of_reducible_image ir ((mem_fiber.mp hs) ▸ red))

private theorem scalar_restore {a b : ℕ} (eq : a*b ≡ 1 [MOD p^2-1]) {x : Ext p}
    (nz : x≠0) (fix : x^p=x) : (x^a)^b=x := by
  let pp : p.Prime:=Fact.out
  have poweq : x^(p-1)=1:=(diff nz pp.one_lt.le).mpr (by simpa using fix)
  have dvd : p-1∣p^2-1:=by
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero pp.ne_zero
    refine ⟨k+2,?_⟩
    simp only [Nat.succ_sub_one];apply Nat.sub_eq_of_eq_add;simp only [Nat.succ_eq_add_one];ring
  have m:=eq.of_dvd ((orderOf_dvd_iff_pow_eq_one.mpr poweq).trans dvd)
  rw [←pow_mul]
  calc x^(a*b)=x^((a*b)%orderOf x):=(pow_mod_orderOf ..).symm
       _ = x^(1%orderOf x):=congrArg (fun t=>x^t) m
       _ = x:=by rw [pow_mod_orderOf,pow_one]

/-- At each scalar cube root the input rows comprise exactly one
reducible row and (q−1)/3 irreducible rows. -/
theorem triple_fiber (qp : q.Prime) (large : 3<q) (qm : q∣M p) (co : q.Coprime (p^2-1))
    {r : Row p} (tr : Triple r) :
    (fiber q r).card=(q+2)/3 ∧ ((fiber q r).filter (·∈family p)).card=(q-1)/3 := by
  obtain ⟨x,rx⟩:=tr
  have hx : x∈roots r:=by
    change x∈(spectrum r).toFinset;rw [rx,Multiset.mem_toFinset];simp [CubicRootPermutation.roots]
  have fixed:=own_fixed r
  have xf : x^p=x:=by
    have mem : x^p∈(spectrum r).map (·^p):=Multiset.mem_map.mpr ⟨x,Multiset.mem_toFinset.mp hx,rfl⟩
    change (spectrum r).map (·^p)=spectrum r at fixed
    rw [fixed,rx] at mem
    simpa only [CubicRootPermutation.roots,Multiset.mem_add,Multiset.mem_singleton,or_self] using mem
  have red : r∉family p:=fun hr=>base_free hr hx xf
  have xn:=nz hx
  have norm : x^(M p)=1:=by
    have C:=(PrimeFactors.CubicRegularCoefficientCount.coefficients rx).2.2
    rw [show M p=1+p+p*p by unfold M;ring,pow_add,pow_add,pow_one,pow_mul,xf,xf]
    exact C
  have d:=base_div_quotient qp large qm
  have xd : x^(M p/q)=1:=by obtain ⟨v,hv⟩:=d;rw [hv,pow_mul,divides_scalar norm xf,one_pow]
  obtain ⟨v,inv⟩:=inverse_exponent co
  let y0:=x^v
  have reach : y0^q=x:=scalar_restore (Nat.mul_comm q v ▸ inv) xn xf
  have yb : y0^p=y0:=by dsimp only [y0];rw [←pow_mul,Nat.mul_comm,pow_mul,xf]
  let Z:=Polynomial.nthRootsFinset q x
  have mem0 : y0∈Z:=(Polynomial.mem_nthRootsFinset qp.pos _).mpr reach
  let I:=(fiber q r).filter (·∈family p)
  have sub : I⊆family p:=fun _ h=>(mem_filter.mp h).2
  have eq : I.biUnion roots=Z.erase y0:=by
    ext y;rw [mem_biUnion,mem_erase]
    constructor
    · rintro ⟨s,hs,hy⟩
      obtain ⟨hs,ir⟩:=mem_filter.mp hs
      have out : y^q∈roots r:=by rw [←mem_fiber.mp hs,roots_power];exact mem_image_of_mem _ hy
      have toX : y^q=x:=by
        have h:=Multiset.mem_toFinset.mp out
        change y^q∈spectrum r at h
        simpa only [rx,CubicRootPermutation.roots,Multiset.mem_add,Multiset.mem_singleton,or_self] using h
      exact ⟨fun h=>base_free ir hy (h ▸ yb),(Polynomial.mem_nthRootsFinset qp.pos _).mpr toX⟩
    · rintro ⟨ne,mem⟩
      have yx := (Polynomial.mem_nthRootsFinset qp.pos _).mp mem
      have ym : y^(M p)=1:=by rw [←Nat.mul_div_cancel' qm,pow_mul,yx,xd]
      have non : y^p≠y:=by
        intro fix
        have yn : y≠0:=by intro zero;rw [zero,zero_pow qp.ne_zero] at yx;exact xn yx.symm
        exact ne ((scalar_restore inv yn fix).symm.trans (congrArg (·^v) yx))
      obtain ⟨s,ir,hy⟩:=realization ym non
      have hit : powerRow q s=r:=spectrum_injective ((collapsed ir hy yx xf).trans rx.symm)
      exact ⟨s,mem_filter.mpr ⟨mem_fiber.mpr hit,ir⟩,hy⟩
  have count:=congrArg card eq
  rw [counted sub,card_erase_of_mem mem0] at count
  have size : Z.card=q:=roots_of_power qm xn
  have one:=red_card co red
  have add:=filter_card_add_filter_neg_card_eq_card (s:=fiber q r) (·∈family p)
  change I.card+_= _ at add
  change _ ∧ I.card=_ 
  omega

end PrimeFactors.CubicPowerImageFibers
