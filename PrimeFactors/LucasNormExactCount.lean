import PrimeFactors.LucasNormPolynomial
import Mathlib.FieldTheory.Finite.GaloisField

/-! Exact norm-parameter population for a Lucas index dividing p−1 or p+1. -/
namespace PrimeFactors.LucasNormExactCount

open Polynomial Finset LucasNormPolynomial CyclotomicPascal
open scoped Classical

abbrev Ext (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

variable {p : ℕ} [Fact p.Prime]

private theorem descent (z : Ext p) (h : z^p=z) : ∃x : ZMod p,algebraMap (ZMod p) (Ext p) x=z := by
  let f:=algebraMap (ZMod p) (Ext p)
  let F:= (X^p-X : (ZMod p)[X])
  have split : Splits (RingHom.id _) F:=GaloisField.splits_zmod_X_pow_sub_X p
  have actual : z∈(F.map f).roots := by
    apply mem_roots'.mpr
    refine ⟨Polynomial.map_ne_zero (FiniteField.X_pow_card_sub_X_ne_zero _ (Fact.out : p.Prime).one_lt),?_⟩
    simp [F,IsRoot,h]
  rw [roots_map f split] at actual
  obtain ⟨x,_,eq⟩:=Multiset.mem_map.mp actual;exact ⟨x,eq⟩

private theorem cyclic_size {g : ℕ} (nd : ¬p∣g) :
    (nthRootsFinset g (1:Ext p)).card=g := by
  let F : (Ext p)[X]:=X^g-C 1
  have sep : F.Separable:=separable_X_pow_sub_C' p g _ nd one_ne_zero
  have split : F.Splits (RingHom.id (Ext p)):=IsAlgClosed.splits_domain F
  change F.roots.toFinset.card=g
  rw [Multiset.toFinset_card_of_nodup (nodup_roots sep)]
  have card:=natDegree_eq_card_roots' split;rw [map_id] at card
  exact card.symm.trans natDegree_X_pow_sub_C

private noncomputable def norm {K : Type*} [Field K] (a w : K) := a^2*w/(1+w)^2
private noncomputable def gap {K : Type*} [Field K] (a w : K) := a*(w-1)/(1+w)

private theorem formulas {K : Type*} [Field K] {a w : K} (an : a≠0) (wn : w≠0) (pos : w≠1) (neg : w≠ -1) :
    norm a w≠0 ∧ gap a w≠0 ∧ (gap a w)^2=a^2-4*norm a w ∧
      norm a w⁻¹=norm a w ∧ gap a w⁻¹= -gap a w := by
  have dn : 1+w≠0:=by intro e;apply neg;linear_combination e
  have den : 1+w⁻¹=(1+w)/w:=by apply (eq_div_iff wn).mpr;field_simp [wn];ring
  have num : w⁻¹-1=(1-w)/w:=by apply (eq_div_iff wn).mpr;field_simp [wn]
  refine ⟨div_ne_zero (mul_ne_zero (pow_ne_zero _ an) wn) (pow_ne_zero _ dn),
    div_ne_zero (mul_ne_zero an (sub_ne_zero.mpr pos)) dn,?_,?_,?_⟩
  · dsimp only [norm,gap];field_simp [dn];ring
  · dsimp only [norm];rw [den,div_pow,div_div_eq_mul_div];field_simp [wn,dn];ring
  · dsimp only [gap];rw [num,den,div_div_eq_mul_div];field_simp [wn,dn];ring

private theorem fiber {K : Type*} [Field K] {a v w : K} (an : a≠0) (vn : v≠0)
    (vneg : v≠ -1) (wneg : w≠ -1) (eq : norm a w=norm a v) : w=v ∨ w=v⁻¹ := by
  have dv : 1+v≠0:=by intro e;apply vneg;linear_combination e
  have dw : 1+w≠0:=by intro e;apply wneg;linear_combination e
  unfold norm at eq;field_simp [dv,dw] at eq
  have prod : a^2*((w-v)*(1-w*v))=0:=by linear_combination eq
  rcases mul_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (pow_ne_zero _ an)) with h|h
  · exact Or.inl (sub_eq_zero.mp h)
  · right;rw [←one_div];apply (eq_div_iff vn).mpr;linear_combination -h

private theorem power {K : Type*} [Field K] {w : K} {g j : ℕ} (root : w^g=1) (div : g∣j) : w^j=1 := by
  obtain ⟨u,rfl⟩:=div;rw [pow_mul,root,one_pow]

private theorem frobBase (a : ZMod p) : (algebraMap (ZMod p) (Ext p) a)^p=algebraMap (ZMod p) (Ext p) a := by
  rw [←map_pow,ZMod.pow_card]

private theorem root_choice {a q : ZMod p} {w : Ext p} {g : ℕ} (gp : 0<g) (an : a≠0)
    (pos : w≠1) (neg : w≠ -1) (root : w^g=1)
    (eq : algebraMap (ZMod p) (Ext p) q=norm (algebraMap (ZMod p) (Ext p) a) w) : q∈choices a g := by
  let f:=algebraMap (ZMod p) (Ext p)
  let A:=f a
  let v:=A/(1+w)
  let u:=w*v
  have dn : 1+w≠0:=by intro e;apply neg;linear_combination e
  have vn : v≠0:=div_ne_zero ((map_ne_zero f).mpr an) dn
  have separate : u-v≠0:=by change w*v-v≠0;rw [←sub_one_mul];exact mul_ne_zero (sub_ne_zero.mpr pos) vn
  have val (t : ZMod p) : ((t.val:ℤ):Ext p)=f t:=by
    calc _ = f (t.val:ZMod p) := by rw [map_natCast,Int.cast_natCast]
         _ = _ := congrArg f (ZMod.natCast_zmod_val t)
  have tr : ((a.val:ℤ):Ext p)=u+v:=by
    have e : ((a.val:ℤ):Ext p)=A:=val a
    rw [e];dsimp only [u,v];field_simp [dn];ring
  have nm : ((q.val:ℤ):Ext p)=u*v := by
    have e : ((q.val:ℤ):Ext p)=f q:=val q
    rw [e,eq];dsimp only [norm,u,v,A,f];field_simp [dn];ring
  have vanish:=lucasU_identity u v tr nm g
  rw [show u^g=v^g by dsimp only [u];rw [mul_pow,root,one_mul],sub_self] at vanish
  have zero:=(mul_eq_zero.mp vanish).resolve_left separate
  have base : ((lucasU a.val q.val g:ℤ):ZMod p)=0:=by
    apply f.injective;simpa only [map_intCast,map_zero] using zero
  rw [choice_iff,←ZMod.natCast_zmod_val a,←ZMod.natCast_zmod_val q]
  simpa only [Int.cast_natCast] using (at_norm (K:=ZMod p) (a.val:ℤ) (q.val:ℤ) (g-1)).trans (by simpa only [Nat.sub_add_cancel gp] using base)

/-- The expected local Euler sign at each norm in this branch. -/
def RegularSign (side : Bool) (a q : ZMod p) :=
  q≠0 ∧ a^2-4*q≠0 ∧ (a^2-4*q)^(p/2)=if side then 1 else -1

private theorem landing (side : Bool) (po : 2<p) {a : ZMod p} (an : a≠0) {g : ℕ} (gp : 0<g)
    (div : g∣(if side then p-1 else p+1)) {w : Ext p} (root : w^g=1) (pos : w≠1) (neg : w≠ -1) :
    ∃q∈choices a g, RegularSign side a q ∧ algebraMap (ZMod p) (Ext p) q=norm (algebraMap (ZMod p) (Ext p) a) w := by
  let f:=algebraMap (ZMod p) (Ext p)
  let A:=f a
  let b:=gap A w
  let z:=norm A w
  have wn : w≠0:=by rintro rfl;simp [zero_pow gp.ne'] at root
  have ⟨zn,bn,d2,invz,invb⟩:=formulas ((map_ne_zero f).mpr an) wn pos neg
  let F:=frobenius (Ext p) p
  have AF : F A=A:=frobBase a
  have normF : z^p=norm A (w^p):=by
    change F (norm A w)=norm A (F w)
    simp only [norm,map_div₀,map_pow,map_mul,map_add,map_one,AF]
  have gapF : b^p=gap A (w^p):=by
    change F (gap A w)=gap A (F w)
    simp only [gap,map_div₀,map_pow,map_mul,map_sub,map_add,map_one,AF]
  have state : z^p=z ∧ b^p=if side then b else -b := by
    cases side with
    | false=>
      have eq:=power root div
      change w^(p+1)=1 at eq
      have flip : w^p=w⁻¹:=by rw [←one_div];exact (eq_div_iff wn).mpr (by simpa only [pow_succ] using eq)
      rw [normF,gapF,flip];exact ⟨invz,invb⟩
    | true=>
      have eq:=power root div
      change w^(p-1)=1 at eq
      have stay : w^p=w:=by simpa only [Nat.sub_add_cancel (show 1≤p by omega),one_mul] using (pow_succ w (p-1)).trans (by rw [eq,one_mul])
      rw [normF,gapF,stay];exact ⟨rfl,rfl⟩
  change b≠0 at bn;change b^2=A^2-4*z at d2
  obtain ⟨q,hq⟩:=descent z state.1
  refine ⟨q,root_choice gp an pos neg root hq,⟨?_,?_,?_⟩,hq⟩
  · intro v;apply zn;change z=0;rw [←hq,v,map_zero]
  · intro v;apply bn;apply pow_eq_zero (n:=2);rw [d2,←hq]
    change (f a)^2-4*f q=0
    simpa only [map_sub,map_pow,map_mul,map_ofNat,map_zero] using congrArg f v
  · apply f.injective
    have mapped : f (a^2-4*q)=b^2:=by rw [map_sub,map_pow,map_mul,map_ofNat,hq];exact d2.symm
    have odd:=Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
    have ex : 2*(p/2)+1=p:=by omega
    have ratio : f ((a^2-4*q)^(p/2))*b=b^p:=by rw [map_pow,mapped,←pow_mul,←pow_succ,ex]
    apply mul_right_cancel₀ bn
    rw [ratio,state.2];cases side <;> simp

/-- The degree upper bound is attained for every positive divisor of either
signed neighbor of p, and *all* the choices are regular with the given sign. -/
theorem exact_count (side : Bool) (po : 2<p) {a : ZMod p} (an : a≠0) {g : ℕ} (gp : 0<g)
    (div : g∣(if side then p-1 else p+1)) :
    (choices a g).card=(g-1)/2 ∧ ∀q∈choices a g, RegularSign side a q := by
  let f:=algebraMap (ZMod p) (Ext p)
  let A:=f a
  let roots:=nthRootsFinset g (1:Ext p)
  let S:=roots \ {1,-1}
  let I:=S.image (norm A)
  let B:=(choices a g).filter (RegularSign side a)
  have nd : ¬p∣g:=by
    intro eq
    apply (Fact.out : p.Prime).not_dvd_one
    cases side with
    | true=>
      change g∣p-1 at div
      have h:=Nat.dvd_sub (dvd_refl p) (eq.trans div)
      simpa only [show p-(p-1)=1 by omega] using h
    | false=> simpa using Nat.dvd_sub (eq.trans div) (dvd_refl p)
  have countRoots : roots.card=g:=cyclic_size nd
  have almost : g≤S.card+2:=by
    have bound : roots.card≤S.card+({1,-1}:Finset (Ext p)).card:=card_le_card_sdiff_add_card
    rw [countRoots] at bound;exact bound.trans (Nat.add_le_add_left card_le_two _)
  have props (w : Ext p) (hw : w∈S) : w^g=1 ∧ w≠1 ∧ w≠ -1 := by
    obtain ⟨pos,neg⟩:=mem_sdiff.mp hw
    exact ⟨(mem_nthRootsFinset gp _).mp pos,fun eq=>neg (by simp [eq]),fun eq=>neg (by simp [eq])⟩
  have cov : I⊆B.image f := by
    intro z hz;obtain ⟨w,hw,rfl⟩:=mem_image.mp hz;obtain ⟨r,n,m⟩:=props w hw
    obtain ⟨q,hq,ok,eq⟩:=landing side po an gp div r n m
    exact mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,ok⟩,eq⟩
  have size (z : Ext p) (hz : z∈I) : (S.filter fun w=>norm A w=z).card≤2 := by
    obtain ⟨v,hv,rfl⟩:=mem_image.mp hz;obtain ⟨vr,_,vn⟩:=props v hv
    have vz : v≠0:=by rintro rfl;simp [zero_pow gp.ne'] at vr
    refine le_trans (card_le_card (t:={v,v⁻¹}) ?_) card_le_two
    intro w hw;obtain ⟨ws,eq⟩:=mem_filter.mp hw
    simpa only [mem_insert,mem_singleton] using fiber ((map_ne_zero f).mpr an) vz vn (props w ws).2.2 eq
  have two : S.card≤I.card*2:=calc
    _ = ∑ z∈I,(S.filter fun w=>norm A w=z).card := card_eq_sum_card_image ..
    _ ≤ ∑ _z∈I,2 := sum_le_sum size
    _ = _ := by simp
  have img : I.card≤B.card:=(card_le_card cov).trans card_image_le
  have upper:=LucasNormPolynomial.count an g
  have lower : (g-1)/2≤B.card:=by omega
  have sub : B⊆choices a g:=filter_subset ..
  have eq:=Finset.eq_of_subset_of_card_le sub (upper.trans lower)
  exact ⟨le_antisymm upper (lower.trans (card_le_card sub)),fun q h=>(mem_filter.mp (eq ▸ h : q∈B)).2⟩

end PrimeFactors.LucasNormExactCount
