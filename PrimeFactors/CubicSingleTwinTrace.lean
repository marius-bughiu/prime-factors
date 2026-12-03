import PrimeFactors.CubicSingleTrace
import PrimeFactors.CubicPartnerExamples

/-! At the smaller prime in a twin pair, one actual powered trace of an
irreducible norm-one cubic determines the other. The sum and product of
the two powered traces are symmetric polynomials in the two input
coefficients. The single-forward-match locus has at most three rows for
each prescribed ordinary trace. -/
namespace PrimeFactors.CubicSingleTwinTrace

open Polynomial Finset CubicIrreducibleFamily CubicPartnerReadings
open scoped Classical
open private pairs from PrimeFactors.CubicRootPermutation

/-- The two cyclic orientations are interchanged by a transposition of
the conjugates. Their sum and product are symmetric even in small
characteristics. -/
theorem cyclic {K : Type*} [Field K] {u v w : K} (one : u*v*w=1) :
    let A:=u+v+w
    let B:=u*v+u*w+v*w
    let L:=u^2*v+v^2*w+w^2*u
    let R:=u*v^2+v*w^2+w*u^2
    L+R=A*B-3 ∧ L*R=A^3+B^3-6*A*B+9 ∧
      (u^2*v)⁻¹+(v^2*w)⁻¹+(w^2*u)⁻¹=R := by
  dsimp only
  constructor
  · linear_combination -3*one
  constructor
  · have eq : (u^2*v+v^2*w+w^2*u)*(u*v^2+v*w^2+w*u^2)=
        (u*v*w)*(u+v+w)^3+(u*v+u*w+v*w)^3-6*(u*v*w)*(u+v+w)*(u*v+u*w+v*w)+9*(u*v*w)^2 := by ring
    rw [eq,one];ring
  · have norm : (u^2*v)*(v^2*w)*(w^2*u)=1:=by rw [show (u^2*v)*(v^2*w)*(w^2*u)=(u*v*w)^3 by ring,one,one_pow]
    rw [pairs norm]
    linear_combination (u*v^2+v*w^2+w*u^2)*one

variable {p : ℕ} [Fact p.Prime]

noncomputable def read (r : Row p) (j : ℕ) : ZMod p := moment r.1.val r.2.val j

theorem read_roots {r : Row p} (hr : r∈family p) {u : Ext p} (hu : u∈roots r) :
    let v:=u^p
    let w:=v^p
    algebraMap (ZMod p) (Ext p) (read r (p+2))=u^2*v+v^2*w+w^2*u ∧
    algebraMap (ZMod p) (Ext p) (read r.swap (p+2))=u*v^2+v*w^2+w*u^2 := by
  let v:=u^p
  let w:=v^p
  have back : w^p=u:=(orbit hr hu).2.1
  obtain ⟨A,B,norm⟩:=parameters hr hu
  have one : u*v*w=1:=by
    change u*u^p*(u^p)^p=1
    rwa [show M p=1+p+p*p by unfold M;ring,pow_add,pow_add,pow_one,pow_mul] at norm
  let f:=algebraMap (ZMod p) (Ext p)
  have atBase (a : ZMod p) : ((a.val:ℕ):Ext p)=f a := by
    exact (map_natCast f a.val).symm.trans (congrArg f (ZMod.natCast_zmod_val a))
  have aa : ((r.1.val:ℤ):Ext p)=u+v+w := by simpa only [Int.cast_natCast,atBase] using A
  have bb : ((r.2.val:ℤ):Ext p)=u*v+u*w+v*w := by simpa only [Int.cast_natCast,atBase] using B
  have x : f (read r (p+2))=u^2*v+v^2*w+w^2*u := by
    rw [read,map_intCast,from_roots u v w _ _ aa bb one,pow_add,pow_add,pow_add,back]
    change v*u^2+w*v^2+u*w^2=_;ring
  have y : f (read r.swap (p+2))=u*v^2+v*w^2+w*u^2 := by
    simp only [read,map_intCast,Prod.snd_swap,Prod.fst_swap]
    rw [CubicPartnerExamples.inverse_moment u v w _ _ aa bb one]
    simp only [inv_pow,pow_add,back,←mul_inv]
    change (v*u^2)⁻¹+(w*v^2)⁻¹+(u*w^2)⁻¹=_
    simpa only [mul_comm v (u^2),mul_comm w (v^2),mul_comm u (w^2)] using (cyclic one).2.2
  exact ⟨x,y⟩

private theorem partner_values {r : Row p} (hr : r∈family p) :
    read r (p+2)+read r.swap (p+2)=r.1*r.2-3 ∧
    read r (p+2)*read r.swap (p+2)=r.1^3+r.2^3-6*r.1*r.2+9 := by
  obtain ⟨u,hu⟩:=card_pos.mp (by rw [three hr];decide)
  obtain ⟨A,B,norm⟩:=parameters hr hu
  obtain ⟨x,y⟩:=read_roots hr hu
  have one : u*u^p*(u^p)^p=1:=by
    rwa [show M p=1+p+p*p by unfold M;ring,pow_add,pow_add,pow_one,pow_mul] at norm
  let f:=algebraMap (ZMod p) (Ext p)
  obtain ⟨sum,prod,_⟩:=cyclic one
  exact ⟨f.injective (by simpa only [map_add,map_sub,map_mul,map_ofNat,f,x,y,A,B] using sum),
    f.injective (by simpa only [map_pow,map_sub,map_mul,map_add,map_ofNat,f,x,y,A,B] using prod)⟩

private theorem local_read (r : Row p) :
    read r (p*(p+2))=read r (p+2) := by
  apply (ZMod.intCast_eq_intCast_iff ..).mpr
  simpa only [Nat.mul_one] using local_index r.1.val r.2.val (Fact.out : p.Prime) (p+2) 1

/-- Both actual product-index matrix traces, reduced at the smaller
prime. The partner p+2 need not be prime for these identities. -/
theorem public_values {r : Row p} (hr : r∈family p) :
    read r (p*(p+2))+read r.swap (p*(p+2))=r.1*r.2-3 ∧
    read r (p*(p+2))*read r.swap (p*(p+2))=r.1^3+r.2^3-6*r.1*r.2+9 := by
  rw [local_read r,local_read r.swap];exact partner_values hr

/-- If the supplied first trace agrees with A, the reciprocal trace
agrees with B precisely on this coefficient curve. -/
theorem reciprocal_iff {r : Row p} (hr : r∈family p) (h : read r (p*(p+2))=r.1) :
    read r.swap (p*(p+2))=r.2 ↔ (r.1-1)*(r.2-1)=4 := by
  have e:=(public_values hr).1;rw [h] at e
  constructor <;> intro k
  · linear_combination -e+k
  · linear_combination e+k

/-- The forward and reciprocal readings are the two roots of the same
quadratic. Hence the coefficient locus below means that at least one of
them equals A. It need not specify the orientation. -/
theorem locus {r : Row p} (hr : r∈family p) :
    (read r (p*(p+2))=r.1 ∨ read r.swap (p*(p+2))=r.1) ↔
      r.2^3-r.1^2*r.2+r.1^3+r.1^2-6*r.1*r.2+3*r.1+9=0 := by
  obtain ⟨s,t⟩:=public_values hr
  have eq : (read r (p*(p+2))-r.1)*(read r.swap (p*(p+2))-r.1)=
      r.2^3-r.1^2*r.2+r.1^3+r.1^2-6*r.1*r.2+3*r.1+9 := by linear_combination t-r.1*s
  rw [←eq,mul_eq_zero,sub_eq_zero,sub_eq_zero]

noncomputable def eligibleTrace (p : ℕ) [Fact p.Prime] := (family p).filter fun r=>
  read r (p*(p+2))=r.1 ∨ read r.swap (p*(p+2))=r.1

/-- At most three coefficients B for any A. The larger set counted here
allows either orientation of the powered readings to equal the original A. -/
theorem count : (eligibleTrace p).card≤3*p := by
  let F (a : ZMod p) : (ZMod p)[X] := X^3-C (a^2)*X+C (a^3+a^2)-C (6*a)*X+C (3*a+9)
  have degree (a : ZMod p) : (F a).natDegree=3:=by unfold F;compute_degree <;> norm_num
  have size (a : ZMod p) (_ : a∈(univ : Finset (ZMod p))) :
      ((eligibleTrace p).filter fun r=>r.1=a).card≤3 := by
    let S:=((eligibleTrace p).filter fun r=>r.1=a)
    have inj : Set.InjOn (fun r : Row p=>r.2) (S : Set (Row p)):=by
      intro r hr t ht e
      exact Prod.ext ((mem_filter.mp hr).2.trans (mem_filter.mp ht).2.symm) e
    have root : (S.image Prod.snd).val⊆(F a).roots:=by
      intro b hb
      obtain ⟨r,hr,rfl⟩:=mem_image.mp (show b∈S.image Prod.snd from hb)
      obtain ⟨hm,ha⟩:=mem_filter.mp hr
      obtain ⟨ok,test⟩:=mem_filter.mp hm
      have nz : F a≠0:=fun eq=>by simpa [eq] using degree a
      rw [mem_roots nz,IsRoot.def]
      have h:=(locus ok).mp test
      rw [ha] at h
      simpa only [F,eval_add,eval_sub,eval_pow,eval_X,eval_mul,eval_C] using
        (show r.2^3-a^2*r.2+(a^3+a^2)-(6*a)*r.2+(3*a+9)=0 by linear_combination h)
    have hi:=card_le_degree_of_subset_roots root
    rwa [card_image_of_injOn inj,degree] at hi
  rw [card_eq_sum_card_fiberwise (s:=eligibleTrace p) (t:=univ) (f:=Prod.fst) (fun _ _=>mem_univ _)]
  simpa only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] using sum_le_sum size

end PrimeFactors.CubicSingleTwinTrace
