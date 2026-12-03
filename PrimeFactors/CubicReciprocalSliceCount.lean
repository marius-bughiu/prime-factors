import PrimeFactors.CubicReciprocalSlice

/-! Exact local count, with both repeated-root endpoints included. -/
namespace PrimeFactors.CubicReciprocalSliceCount

open Polynomial Finset CubicReciprocalSlice LucasNormPolynomial
open scoped Classical
open private two_ne param_data from PrimeFactors.CubicReciprocalSlice
open private local_data repeated from PrimeFactors.LucasNormAllIndices

variable {p : ℕ} [Fact p.Prime]

def K (p q : ℕ) := 2+((p-1).gcd (q-1)-1)/2+((p+1).gcd (q-1)-1)/2+
  ((p-1).gcd (q+1)-1)/2+((p+1).gcd (q+1)-1)/2

theorem symmetric (p q : ℕ) : K p q=K q p := by
  unfold K;rw [Nat.gcd_comm (p-1) (q-1),Nat.gcd_comm (p-1) (q+1),
    Nat.gcd_comm (p+1) (q-1),Nat.gcd_comm (p+1) (q+1)];omega

/-- Four-gcd form of the local Chebyshev count with the two repeated
endpoints restored. The displayed equality avoids integer division. -/
theorem four_gcd {p q : ℕ} (po : Odd p) (qo : Odd q) (pl : 1<p) (ql : 1<q) :
    2*K p q+4=(p-1).gcd (q-1)+(p+1).gcd (q-1)+(p-1).gcd (q+1)+(p+1).gcd (q+1) := by
  have pm:=Nat.odd_iff.mp po;have qm:=Nat.odd_iff.mp qo
  have even (a b : ℕ) (ap : 0<a) (ad : 2∣a) (bd : 2∣b) :
      2*((a.gcd b-1)/2)+2=a.gcd b:=by
    have :=Nat.gcd_pos_of_pos_left b ap
    have :=Nat.dvd_gcd ad bd
    omega
  have t:=even (p-1) (q-1) (by omega) (by omega) (by omega)
  have u:=even (p+1) (q-1) (by omega) (by omega) (by omega)
  have v:=even (p-1) (q+1) (by omega) (by omega) (by omega)
  have w:=even (p+1) (q+1) (by omega) (by omega) (by omega)
  unfold K;omega

noncomputable def regularHits (n j : ℕ) [NeZero n] :=
  (hits n j).filter fun a=>a+1≠0 ∧ a-3≠0

private noncomputable def norms (p : ℕ) [Fact p.Prime] (j : ℕ) :=
  (choices (1:ZMod p) j).filter fun Q=>1-4*Q≠0

private theorem norm_count (po : 2<p) {j : ℕ} (jp : 0<j) :
    (norms p j).card=((p-1).gcd j-1)/2+((p+1).gcd j-1)/2 := by
  let b:=(2:ZMod p)⁻¹
  have bn : b≠0:=inv_ne_zero (two_ne po)
  have twice : 2*b=1:=mul_inv_cancel₀ (two_ne po)
  have dz : 1-4*b^2=0:=by linear_combination -(2*b+1)*twice
  have only (Q : ZMod p) : 1-4*Q=0 ↔ Q=b^2 := by
    refine ⟨fun h=>?_,fun h=>h ▸ dz⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 (two_ne po));linear_combination dz-h
  have ram : b^2∈choices 1 j ↔ p∣j := by
    rw [choice_iff,←twice,repeated,Nat.sub_add_cancel jp,mul_eq_zero,or_iff_left (pow_ne_zero _ bn)]
    exact ZMod.natCast_zmod_eq_zero_iff_dvd ..
  have del : norms p j=(choices 1 j).erase (b^2) := by
    ext Q;simp only [norms,mem_filter,mem_erase,and_comm];exact and_congr_left (fun _=>not_congr (only Q))
  have c:=LucasNormAllIndices.exact_count po (a:=1) one_ne_zero jp
  rw [Nat.gcd_comm j (p-1),Nat.gcd_comm j (p+1)] at c
  rw [del]
  by_cases d : p∣j
  · rw [card_erase_of_mem (ram.mpr d)];rw [if_pos d] at c;omega
  · rw [erase_eq_of_not_mem (fun h=>d (ram.mp h))];simpa only [if_neg d,Nat.add_zero] using c

private theorem norms_nonzero {Q : ZMod p} {j : ℕ} (m : Q∈norms p j) : Q≠0 := by
  rintro rfl
  have atZero:=choice_iff.mp (mem_filter.mp m).1
  exact one_ne_zero (by simpa only [at_zero,one_pow] using atZero)

private theorem separate (po : 2<p) {j : ℕ} (jp : 1<j) :
    Disjoint (norms p (j-1)) (norms p (j+1)) := by
  apply disjoint_left.mpr
  intro Q a b
  have nz:=norms_nonzero a
  have dn:=(mem_filter.mp a).2
  obtain ⟨r,_,rank⟩:=local_data (a:=1) po nz (by simpa only [one_pow] using dn)
  have l:=(rank (j-1) (by omega)).mp (mem_filter.mp a).1
  have h:=(rank (j+1) (by omega)).mp (mem_filter.mp b).1
  have d2 : r∣2:=by simpa only [show j+1-(j-1)=2 by omega] using Nat.dvd_sub h l
  have impossible:=choice_iff.mp ((rank 2 (by decide)).mpr d2)
  simp [poly] at impossible

theorem regular_count (po : 2<p) {j : ℕ} (jp : 1<j) :
    (regularHits p j).card=K p j-2 := by
  let B:=norms p (j-1) ∪ norms p (j+1)
  have bij : (regularHits p j).card=B.card := by
    apply card_bij (fun a _=>(a+1)⁻¹)
    · intro a ha
      obtain ⟨hm,ap,am⟩:=mem_filter.mp ha
      obtain ⟨_,dn,row⟩:=param_data po (fun h=>ap (by rw [h];ring)) (sub_ne_zero.mp am)
      rcases (row j jp).mp (mem_filter.mp hm).2 with one|two
      · exact mem_union_left _ (mem_filter.mpr ⟨one,dn⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨two,dn⟩)
    · intro a _ b _ eq
      exact add_right_cancel (inv_injective eq)
    · intro Q hQ
      have qn : Q≠0:= (mem_union.mp hQ).elim norms_nonzero norms_nonzero
      have dn : 1-4*Q≠0:= (mem_union.mp hQ).elim (fun h=>(mem_filter.mp h).2) (fun h=>(mem_filter.mp h).2)
      let a:=Q⁻¹-1
      have av : a+1=Q⁻¹:=sub_add_cancel .. 
      have ap : a+1≠0:=av ▸ inv_ne_zero qn
      have aq : (a+1)⁻¹=Q:=by rw [av,inv_inv]
      have an : a≠3:=by
        intro e;apply dn
        have key : (a+1)*Q=1:=by rw [av,inv_mul_cancel₀ qn]
        rw [e] at key;linear_combination -key
      obtain ⟨_,_,test⟩:=param_data po (fun h=>ap (by rw [h];ring)) an
      refine ⟨a,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(test j jp).mpr ?_⟩,ap,sub_ne_zero.mpr an⟩,aq⟩
      rw [aq]
      exact (mem_union.mp hQ).elim (fun h=>Or.inl (mem_filter.mp h).1) (fun h=>Or.inr (mem_filter.mp h).1)
  rw [bij,show B=norms p (j-1) ∪ norms p (j+1) from rfl,card_union_of_disjoint (separate po jp),
    norm_count po (by omega),norm_count po (by omega),K]
  omega

private theorem end_hits {j : ℕ} (odd : Odd j) :
    (3:ZMod p)∈hits p j ∧ (-1:ZMod p)∈hits p j := by
  have plus:=dickson_one_one_eval_add_inv (1:ZMod p) 1 (by simp) j
  have minus:=dickson_one_one_eval_add_inv (-1:ZMod p) (-1) (by simp) j
  have a : (3:ZMod p)-1=1+1:=by ring
  have b : (-1:ZMod p)-1= -1+-1:=by ring
  simp only [hits,mem_filter,mem_univ,true_and,reading,a,b,plus,minus,one_pow,odd.neg_one_pow];constructor <;> ring

theorem local_count (po : 2<p) {j : ℕ} (jp : 1<j) (odd : Odd j) :
    (hits p j).card=K p j := by
  obtain ⟨a,b⟩:=end_hits (p:=p) odd
  have neg : (-1:ZMod p)≠3:=by
    intro e;apply pow_ne_zero 2 (two_ne po);linear_combination -e
  have del : regularHits p j=((hits p j).erase 3).erase (-1) := by
    ext r
    simp only [regularHits,mem_filter,mem_erase,sub_ne_zero]
    have eq : r+1≠0 ↔ r≠ -1:=by constructor <;> intro h k <;> apply h <;> linear_combination k
    rw [eq];tauto
  have cc:=regular_count po jp
  rw [del,card_erase_of_mem (mem_erase.mpr ⟨neg,b⟩),card_erase_of_mem a] at cc
  have two : 2≤(hits p j).card:=by
    have sub : ({-1,3}:Finset (ZMod p))⊆hits p j:=by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro b a
    simpa only [card_pair neg] using card_le_card sub
  have k : 2≤K p j:=by unfold K;omega
  omega

end PrimeFactors.CubicReciprocalSliceCount
