import PrimeFactors.CubicDiscriminantElliptic

/-! All smooth trace rows of the supplied prime product give the same reading
modulo three, via elementary cubic root counts. -/
namespace PrimeFactors.CubicDiscriminantEllipticThird

open Finset CubicDiscriminantElliptic CubicDiscriminantGate CubicIrreducibleFamily
open scoped Classical
open private monic degree from PrimeFactors.CubicIrreducibleFamily
open private base_of_reducible normalize from PrimeFactors.CubicDiscriminantGate
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

noncomputable def base (r : Row p) := univ.filter (BaseRoot r)
private noncomputable def quad (b c : ZMod p) := univ.filter (fun x=>x^2-b*x+c=0)

private theorem quadratic_size (op : p≠2) (b c : ZMod p) :
    ((quad b c).card:ℤ)=quadraticChar (ZMod p) (b^2-4*c)+1 := by
  let e:=(Equiv.mulLeft₀ (2:ZMod p) (two_ne op)).trans (Equiv.subRight b)
  have E : (quad b c).map e.toEmbedding=univ.filter fun y=>y^2=b^2-4*c:=by
    ext z;obtain ⟨x,rfl⟩:=e.surjective z
    rw [mem_map_equiv,e.symm_apply_apply]
    change x∈quad b c ↔ 2*x-b∈_
    simp only [quad,mem_filter,mem_univ,true_and]
    constructor
    · intro h;linear_combination 4*h
    · intro h
      have z : 2^2*(x^2-b*x+c)=0:=by linear_combination h
      exact (mul_eq_zero.mp z).resolve_left (pow_ne_zero _ (two_ne op))
  have C:=quadraticChar_card_sqrts (F:=ZMod p) (by rwa [ZMod.ringChar_zmod_n]) (b^2-4*c)
  have val : ((univ.filter fun y : ZMod p=>y^2=b^2-4*c).card:ℤ)=quadraticChar (ZMod p) (b^2-4*c)+1:=by
    simpa only [Set.toFinset_card,Fintype.card_subtype,Set.mem_setOf_eq] using C
  rwa [←E,card_map] at val

/-- Local exact counting identity, with the irreducible row singled out. -/
theorem root_identity (op : p≠2) (r : Row p) (good : r.1^3≠27) :
    quadraticChar (ZMod p) (disc r.1 r.2)=(if r∈family p then 3 else 0)+(base r).card-2 := by
  by_cases roots:(base r).Nonempty
  · obtain ⟨x,hx⟩:=roots
    have atBase : (poly r).IsRoot x:=by simpa only [poly,Polynomial.IsRoot.def,Polynomial.eval_sub,
      Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_one] using (mem_filter.mp hx).2
    have no : r∉family p:=by
      intro irr
      have empty:=((monic r).irreducible_iff_roots_eq_zero_of_degree_le_three
        (by rw [degree];decide) (by rw [degree])).mp (mem_filter.mp irr).2
      have present:=(Polynomial.mem_roots (monic r).ne_zero).mpr atBase
      simp [empty] at present
    rw [if_neg no]
    obtain ⟨nz,eq⟩:=normalize (mem_filter.mp hx).2
    let b:=r.1-x;let c:=x⁻¹
    have cn:c≠0:=inv_ne_zero nz
    have eq':make b c=r:=eq
    have a:c⁻¹=x:=inv_inv x
    have E : base r=insert x (quad b c):=by
      ext t;simp only [base,mem_filter,mem_univ,true_and,←eq',root_make cn,a,mem_insert,quad]
    have C:=quadratic_size op b c
    have discEq:=disc_make (b:=b) cn
    rw [eq',a] at discEq
    rw [discEq,map_mul,E]
    by_cases inQ : x∈quad b c
    · have h:=(mem_filter.mp inQ).2
      have bv : (2*x-b)^2=b^2-4*c:=by linear_combination 4*h
      have dif : 2*x-b≠0:=by
        intro z;apply good
        have bx:b=2*x:=by linear_combination -z
        have cx:c=x^2:=by rw [bx] at h;linear_combination h
        have one:x*c=1:=mul_inv_cancel₀ nz
        have rx:r.1=3*x:=by change r.1-x=2*x at bx;linear_combination bx
        rw [cx] at one;rw [rx];linear_combination 27*one
      rw [←bv,quadraticChar_sq_one' dif] at C
      rw [insert_eq_of_mem inQ,h,zero_pow (by decide : 2≠0),quadraticChar_zero,mul_zero]
      omega
    · have h : x^2-b*x+c≠0:=fun eq=>inQ (mem_filter.mpr ⟨mem_univ _,eq⟩)
      rw [quadraticChar_sq_one' h,mul_one,card_insert_of_not_mem inQ,Nat.cast_add,Nat.cast_one]
      omega
  · have no : ¬∃a,BaseRoot r a:=by rintro ⟨a,h⟩;exact roots ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    have irr : r∈family p:=Classical.byContradiction (fun h=>no (base_of_reducible h))
    have nz:=(regular_iff r).mp (mem_filter.mpr ⟨mem_univ _,CubicIrreducibleFamily.three irr⟩)
    rw [not_nonempty_iff_eq_empty.mp roots,card_empty,Nat.cast_zero,
      (quadraticChar_one_iff_isSquare nz).mpr (irreducible_square irr),if_pos irr]
    norm_num

private theorem incidences (r : ZMod p) : ∑s : ZMod p,(base (r,s)).card=p-1 := by
  let A:=(univ:Finset (ZMod p)).erase 0
  let f (x:ZMod p):=r*x-x^2+1/x
  have E (s : ZMod p) : A.filter (fun x=>f x=s)=base (r,s):=by
    ext x
    simp only [A,base,mem_filter,mem_erase,mem_univ,and_true,true_and,BaseRoot]
    constructor
    · rintro ⟨nx,eq⟩;dsimp only [f] at eq;field_simp at eq;linear_combination -eq
    · intro h
      have nx:x≠0:=by rintro rfl;simp at h
      refine ⟨nx,?_⟩;unfold f;field_simp;linear_combination -h
  have card:=@sum_card_fiberwise_eq_card_filter _ _ _ A univ f
  simpa only [E,mem_univ,filter_True,A,card_erase_of_mem,card_univ,ZMod.card] using card

/-- The projective point count equals three times the number of irreducible
cubics with the prescribed trace and norm one. -/
theorem point_count_three (op : p≠2) (r : ZMod p) (good : r^3≠27) :
    points r=3*(univ.filter fun s : ZMod p=>(r,s)∈family p).card := by
  let I:=(univ.filter fun s : ZMod p=>(r,s)∈family p)
  have terms (s : ZMod p) : quadraticChar (ZMod p) (disc r s)=
      3*(if (r,s)∈family p then (1:ℤ) else 0)+(base (r,s)).card-2:=by
    rw [root_identity op (r,s) good];split_ifs <;> ring
  have H:=point_count op r
  simp only [bias,terms,sum_sub_distrib,sum_add_distrib,←mul_sum,sum_boole,←Nat.cast_sum,incidences,
    Nat.cast_sub (Fact.out : p.Prime).one_le,Nat.cast_one,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at H
  exact_mod_cast (show (points r:ℤ)=3*I.card by dsimp only [I];linear_combination H)

theorem third (op : p≠2) (r : ZMod p) (good : r^3≠27) : bias r ≡ -(p+1:ℤ) [ZMOD 3] := by
  have c:=point_count op r
  rw [point_count_three op r good,Nat.cast_mul,Nat.cast_ofNat] at c
  rw [Int.modEq_iff_dvd];omega

/-- The good-fiber residue is the same at every smooth trace, also when the
product alone does not determine it. -/
theorem product_third (co : p.Coprime q) (op : p≠2) (oq : q≠2) (r : ℤ)
    (gp : (r:ZMod p)^3≠27) (gq : (r:ZMod q)^3≠27) :
    reading p q r ≡ ((p:ℤ)+1)*(q+1) [ZMOD 3] := by
  rw [product co]
  simpa only [neg_mul_neg] using (third op (r:ZMod p) gp).mul (third oq (r:ZMod q) gq)

end PrimeFactors.CubicDiscriminantEllipticThird
