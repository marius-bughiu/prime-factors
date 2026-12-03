import PrimeFactors.CubicStationaryTranspositionSeeds
import PrimeFactors.CubicRootTransport

/-! Exact number of stationary coefficient pairs whose product-power action
exchanges two distinct roots and fixes the third. -/
namespace PrimeFactors.CubicStationaryTransposition

open Finset CubicFixedSpectra CubicIrreducibleFamily CubicStationaryTranspositionSeeds
open CubicRootPermutation
open scoped Classical
open private PrimeFactors.CubicRegularCoefficientCount.coefficients from PrimeFactors.CubicRegularCoefficientCount

variable {K : Type*} [Field K]

/-- At exponent j the displayed roots undergo a genuine two-cycle. -/
def Transposes (j : ℕ) (s : Multiset K) : Prop :=
  ∃ x y z, x≠y ∧ x≠z ∧ y≠z ∧ s=CubicRootPermutation.roots x y z ∧ x^j=y ∧ y^j=x ∧ z^j=z

noncomputable def rows (p q : ℕ) [Fact p.Prime] :=
  (localRows p q true).filter (fun r => Transposes (p*q) (spectrum r))

private theorem commute (x : K) (j k : ℕ) : (x^j)^k=(x^k)^j:=by rw [←pow_mul,←pow_mul,Nat.mul_comm]

private theorem preserve {a : ℕ} {x y z : K} (keep : x^a=x ∧ y^a=y ∨ x^a=y ∧ y^a=x)
    (last : z^a=z) : Fixed a (CubicRootPermutation.roots x y z) := by
  rcases keep with ⟨A,B⟩|⟨A,B⟩ <;> simp only [Fixed,CubicRootPermutation.roots,Multiset.map_add,
    Multiset.map_singleton,A,B,last,add_comm,add_assoc,add_left_comm]

private theorem swap_at {a b : ℕ} {x : K} (m : Moves a b x) :
    let y:=x^(a*b)
    let z:=(x*y)⁻¹
    x≠y ∧ x≠z ∧ y≠z ∧ x*y*z=1 ∧ y^(a*b)=x ∧ z^(a*b)=z ∧
      Fixed a (CubicRootPermutation.roots x y z) ∧ Fixed b (CubicRootPermutation.roots x y z) := by
  obtain ⟨nz,af,back,diff⟩:=m
  let y:=x^b
  let z:=(x*y)⁻¹
  have act : x^(a*b)=y:=by rw [pow_mul,af]
  have ya : y^a=y:=by dsimp only [y];rw [commute,af]
  have yb : y^b=x:=back
  have za : z^a=z:=by dsimp only [z];rw [inv_pow,mul_pow,af,ya]
  have zb : z^b=z:=by dsimp only [z];rw [inv_pow,mul_pow,yb,mul_comm]
  have notXY : x≠y:=diff.symm
  have notXZ : x≠z:=by intro h;exact diff ((congrArg (·^b) h).trans (zb.trans h.symm))
  have notYZ : y≠z:=by intro h;exact notXZ (yb.symm.trans ((congrArg (·^b) h).trans zb))
  dsimp only;rw [act]
  exact ⟨notXY,notXZ,notYZ,mul_inv_cancel₀ (mul_ne_zero nz (pow_ne_zero _ nz)),by rw [pow_mul,ya,yb],
    by rw [pow_mul,za,zb],preserve (Or.inl ⟨af,ya⟩) za,preserve (Or.inr ⟨rfl,yb⟩) zb⟩

private theorem fixed_action {a j : ℕ} {x y z : K} (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (f : Fixed a (CubicRootPermutation.roots x y z)) (turn : x^j=y) (back : y^j=x) (last : z^j=z) :
    (x^a=x ∧ y^a=y) ∨ (x^a=y ∧ y^a=x) := by
  have yact : y^a=(x^a)^j:=by rw [←turn,commute]
  have inc : x^a∈CubicRootPermutation.roots x y z:=by
    rw [←f];exact Multiset.mem_map.mpr ⟨x,by simp [CubicRootPermutation.roots],rfl⟩
  have nd : (CubicRootPermutation.roots x y z).Nodup:=by simp [CubicRootPermutation.roots,xy,xz,yz]
  have distinct : x^a≠y^a:=by
    rw [←f] at nd
    intro eq
    simp [CubicRootPermutation.roots,eq] at nd
  simp only [CubicRootPermutation.roots,Multiset.mem_add,Multiset.mem_singleton] at inc
  rcases inc with (h|h)|h
  · exact Or.inl ⟨h,by rw [yact,h,turn]⟩
  · exact Or.inr ⟨h,by rw [yact,h,back]⟩
  · exact False.elim (distinct (h.trans (by rw [yact,h,last])))

private theorem from_transposition {a b : ℕ} {x y z : K} (nz : x≠0) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (fa : Fixed a (CubicRootPermutation.roots x y z)) (fb : Fixed b (CubicRootPermutation.roots x y z))
    (turn : x^(a*b)=y) (back : y^(a*b)=x) (last : z^(a*b)=z) : Moves a b x ∨ Moves b a x := by
  have A:=fixed_action xy xz yz fa turn back last
  have B:=fixed_action xy xz yz fb turn back last
  rw [pow_mul] at turn
  rcases A with ⟨ax,_⟩|⟨ax,ay⟩ <;> rcases B with ⟨bx,_⟩|⟨bx,by'⟩
  · exact False.elim (xy ((ax ▸ turn).symm.trans bx).symm)
  · exact Or.inl ⟨nz,ax,by rw [bx,by'],by rw [bx];exact xy.symm⟩
  · exact Or.inr ⟨nz,bx,by rw [ax,ay],by rw [ax];exact xy.symm⟩
  · rw [ax,by'] at turn;exact False.elim (xy turn)

variable {p q : ℕ} [Fact p.Prime]

noncomputable def moved (j : ℕ) (r : Row p) :=
  (spectrum r).toFinset.filter (fun x => x^j≠x)

private theorem moved_pair {r : Row p} {j : ℕ} {x y z : Ext p} (xy : x≠y)
    (shape : spectrum r=CubicRootPermutation.roots x y z) (turn : x^j=y) (back : y^j=x) (last : z^j=z) :
    moved j r={x,y} := by
  ext u
  simp only [moved,mem_filter,Multiset.mem_toFinset,shape,CubicRootPermutation.roots,Multiset.mem_add,
    Multiset.mem_singleton,mem_insert,mem_singleton]
  constructor
  · rintro ⟨(rfl|rfl)|rfl,h⟩ <;> tauto
  · rintro (rfl|rfl) <;> simp [turn,back,xy,xy.symm]

private theorem orient {r : Row p} {x : Ext p} {j : ℕ} (h : Transposes j (spectrum r)) (mem : x∈moved j r) :
    ∃y z, x≠y ∧ x≠z ∧ y≠z ∧ spectrum r=CubicRootPermutation.roots x y z ∧ x^j=y ∧ y^j=x ∧ z^j=z := by
  obtain ⟨a,b,c,ab,ac,bc,shape,turn,back,last⟩:=h
  rw [moved_pair ab shape turn back last] at mem
  rcases mem_insert.mp mem with rfl|e
  · exact ⟨b,c,ab,ac,bc,shape,turn,back,last⟩
  · obtain rfl:=mem_singleton.mp e
    exact ⟨a,c,ab.symm,bc,ac,shape.trans (by simp [CubicRootPermutation.roots,add_comm]),back,turn,last⟩

private theorem unique_row {r s : Row p} {j : ℕ} {x : Ext p}
    (rt : Transposes j (spectrum r)) (st : Transposes j (spectrum s)) (hr : x∈moved j r) (hs : x∈moved j s) : r=s := by
  obtain ⟨y,z,_,_,_,R,turn,_,_⟩:=orient rt hr
  obtain ⟨v,w,_,_,_,S,back,_,_⟩:=orient st hs
  have ve : v=y:=back.symm.trans turn
  rw [ve] at S
  have u:=(PrimeFactors.CubicRegularCoefficientCount.coefficients R).2.2
  have v:=(PrimeFactors.CubicRegularCoefficientCount.coefficients S).2.2
  have nz : x*y≠0:=by intro zero;rw [zero,zero_mul] at u;exact zero_ne_one u
  exact spectrum_injective (R.trans ((congrArg (CubicRootPermutation.roots x y) (mul_left_cancel₀ nz (u.trans v.symm))).trans S.symm))

theorem twice_count (qp : 1<q) :
    2*(rows p q).card+2*common p q=period p q+period q p := by
  let J:=p*q
  let S:=rows p q
  have pp:=(Fact.out : p.Prime).one_lt
  have cover : S.biUnion (moved J)=seeds p q:=by
    ext x;rw [mem_biUnion,seeds,mem_union,side_iff pp qp,side_iff qp pp]
    constructor
    · rintro ⟨r,rr,mem⟩
      obtain ⟨reg,tr⟩:=mem_filter.mp rr
      obtain ⟨y,z,xy,xz,yz,shape,turn,back,last⟩:=orient tr mem
      have nz : x≠0:=by intro h;have eq:=(PrimeFactors.CubicRegularCoefficientCount.coefficients shape).2.2;rw [h,zero_mul,zero_mul] at eq;exact zero_ne_one eq
      exact from_transposition nz xy xz yz (shape ▸ own_fixed r) (shape ▸ (mem_filter.mp reg).2.1) turn back last
    · intro possible
      have data:=possible.elim (fun h=>swap_at h) (fun h=>by
        have v:=swap_at h
        rw [Nat.mul_comm q p] at v
        exact ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2.1,v.2.2.2.2.2.2.2,v.2.2.2.2.2.2.1⟩)
      let y:=x^J
      let z:=(x*y)⁻¹
      change x≠y ∧ x≠z ∧ y≠z ∧ x*y*z=1 ∧ y^J=x ∧ z^J=z ∧
        Fixed p (CubicRootPermutation.roots x y z) ∧ Fixed q (CubicRootPermutation.roots x y z) at data
      obtain ⟨xy,xz,yz,norm,back,last,first,second⟩:=data
      obtain ⟨r,shape⟩:=realize norm first
      have nd : (spectrum r).Nodup:=by rw [shape];simp [CubicRootPermutation.roots,xy,xz,yz]
      have reg : r∈localRows p q true:=mem_filter.mpr ⟨mem_univ _,shape ▸ second,fun _=>nd⟩
      have tr : Transposes J (spectrum r):=⟨x,y,z,xy,xz,yz,shape,rfl,back,last⟩
      exact ⟨r,mem_filter.mpr ⟨reg,tr⟩,by rw [moved_pair xy shape rfl back last];simp⟩
  have dis : (S:Set (Row p)).PairwiseDisjoint (moved J):=by
    intro r hr s hs ne
    apply disjoint_left.mpr
    intro x hx hy
    exact ne (unique_row (mem_filter.mp hr).2 (mem_filter.mp hs).2 hx hy)
  have size (r : Row p) (hr : r∈S) : (moved J r).card=2:=by
    obtain ⟨x,y,z,xy,_,_,shape,turn,back,last⟩:=(mem_filter.mp hr).2
    rw [moved_pair xy shape turn back last,card_pair xy]
  have eq:=congrArg card cover
  rw [card_biUnion dis,sum_congr rfl size,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at eq
  change 2*S.card+2*common p q=_
  rw [eq]
  exact CubicStationaryTranspositionSeeds.count (p:=p) qp

/-- Exact count at a prime characteristic and any partner exponent above one. -/
theorem count (qp : 1<q) :
    (rows p q).card = ((p-1).gcd (q^2-1)+(p^2-1).gcd (q-1)-2*((p-1).gcd (q-1)))/2 := by
  have two:=twice_count (p:=p) qp
  unfold common period at two
  rw [Nat.gcd_comm (p^2-1) (q-1)]
  omega

end PrimeFactors.CubicStationaryTransposition
