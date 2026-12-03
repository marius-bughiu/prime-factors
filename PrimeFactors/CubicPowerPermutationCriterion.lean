import PrimeFactors.CubicPowerPermutation

/-! The inverse exponent suffices on the coefficient plane. In the converse
direction, each prime factor of a bad exponent supplies a nontrivial
Frobenius-stable triple which collapses to (1,1,1). -/
namespace PrimeFactors.CubicPowerPermutation

open CubicIrreducibleFamily CubicFixedSpectra CubicRootOrderSharpness
open private cyclic_size from PrimeFactors.LucasNormExactCount
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

theorem trivial_spectrum : spectrum ((3,3):Row p)=CubicRootPermutation.roots 1 1 1 := by
  obtain ⟨a,b,c,h,A,B,one⟩:=CubicFixedSpectra.triple ((3,3):Row p)
  rw [h];apply (CubicRootPermutation.coefficients_iff (by norm_num : (1:Ext p)*1*1=1) one).mp
  simp only [map_ofNat] at A B
  exact ⟨by linear_combination -A,by simpa only [inv_one] using (show a⁻¹+b⁻¹+c⁻¹=1+1+1 by linear_combination -B)⟩

private theorem powers {K : Type*} [Field K] {u : K} {i j : ℕ} (ui : u^i=1) (div : i∣j) :
    u^j=1:=orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one ui).trans div)

private theorem next_power {K : Type*} [Field K] {u : K} {s : ℕ} (pos : 0<s) (h : u^(s-1)=1) : u^s=u := by
  calc u^s=u^(s-1+1):=by rw [Nat.sub_add_cancel pos]
       _=u:=by rw [pow_succ,h,one_mul]

private theorem collapse {u v w : Ext p} {j : ℕ} (ne : u≠1) (norm : u*v*w=1)
    (fix : Fixed p (CubicRootPermutation.roots u v w)) (uj : u^j=1) (vj : v^j=1) (wj : w^j=1) :
    ∃r : Row p,r≠(3,3) ∧ powerRow j r=powerRow j (3,3) := by
  obtain ⟨r,R⟩:=realize norm fix
  refine ⟨r,?_,spectrum_injective ?_⟩
  · intro e;rw [e,trivial_spectrum] at R
    have mem : u∈CubicRootPermutation.roots u v w:=by simp [CubicRootPermutation.roots]
    rw [←R] at mem;exact ne (by simpa [CubicRootPermutation.roots] using mem)
  · rw [spectrum_power,spectrum_power,R,trivial_spectrum]
    simp only [CubicRootPermutation.roots,Multiset.map_add,Multiset.map_singleton,uj,vj,wj,one_pow]

/-- Every prime dividing both the exponent and a root-order branch gives
a distinct row colliding with the triple-one row. -/
theorem collision {j l : ℕ} (lp : l.Prime) (lj : l∣j) (branch : l∣p^2-1 ∨ l∣M p) :
    ∃r : Row p,r≠(3,3) ∧ powerRow j r=powerRow j (3,3) := by
  have pp:=(Fact.out : p.Prime)
  have notP : ¬p∣l:=by
    intro pl;apply pp.not_dvd_one
    rcases branch with two|three
    · have a:=Nat.dvd_sub (dvd_pow_self p (by decide : 2≠0)) (pl.trans two)
      simpa only [show p^2-(p^2-1)=1 by have :=Nat.one_le_pow 2 p pp.pos;omega] using a
    · have base : p∣p^2+p:=dvd_add (dvd_pow_self p (by decide)) dvd_rfl
      exact (Nat.dvd_add_right base).mp (pl.trans three)
  let S:=Polynomial.nthRootsFinset l (1:Ext p)
  have size : 1<S.card:=by rw [show S.card=l from cyclic_size notP];exact lp.one_lt
  obtain ⟨u,mem,ne⟩:=Finset.exists_mem_ne size (1:Ext p)
  have ul:=(Polynomial.mem_nthRootsFinset lp.pos (1:Ext p)).mp mem
  have un : u≠0:=by rintro rfl;simp [zero_pow lp.ne_zero] at ul
  have uj:=powers ul lj
  let v:=u^p
  have vj : v^j=1:=by dsimp only [v];rw [←pow_mul,Nat.mul_comm,pow_mul,uj,one_pow]
  rcases branch with two|three
  · let w:=(u*v)⁻¹
    have vn : v≠0:=pow_ne_zero _ un
    have back : v^p=u:=by change (u^p)^p=u;rw [←pow_mul,←sq];exact next_power (pow_pos pp.pos _) (powers ul two)
    have stay : w^p=w:=by dsimp only [w];rw [inv_pow,mul_pow,back,show u^p=v from rfl,mul_comm]
    have norm : u*v*w=1:=mul_inv_cancel₀ (mul_ne_zero un vn)
    apply collapse ne norm ((fixed_iff norm p).mpr ?_) uj vj
    · dsimp only [w];rw [inv_pow,mul_pow,uj,vj,one_mul,inv_one]
    · change v+v^p+w^p=u+v+w ∧ v⁻¹+(v^p)⁻¹+(w^p)⁻¹=u⁻¹+v⁻¹+w⁻¹
      rw [back,stay];constructor <;> ring
  · let w:=v^p
    have norm : u*v*w=1:=by
      have h:=powers ul three
      rw [show M p=1+p+p*p by unfold M;ring,pow_add,pow_add,pow_one,pow_mul] at h;exact h
    have wj : w^j=1:=by dsimp only [w];rw [←pow_mul,Nat.mul_comm,pow_mul,vj,one_pow]
    have back : w^p=u:=by
      apply mul_left_cancel₀ (show v*w≠0 from mul_ne_zero (pow_ne_zero _ un) (pow_ne_zero _ (pow_ne_zero _ un)))
      have same:=congrArg (fun z : Ext p=>z^p) norm
      simp only [mul_pow,one_pow] at same
      change v*w*w^p=1 at same
      linear_combination same-norm
    apply collapse ne norm ((fixed_iff norm p).mpr ?_) uj vj wj
    change v+w+w^p=u+v+w ∧ v⁻¹+w⁻¹+(w^p)⁻¹=u⁻¹+v⁻¹+w⁻¹
    rw [back];constructor <;> ring

/-- Complete characteristic-p coefficient-plane criterion, at arbitrary
natural exponent (including zero). -/
theorem criterion (j : ℕ) :
    Function.Bijective (powerRow (p:=p) j) ↔ j.Coprime (envelope p) := by
  refine ⟨fun bij=>?_,bijective_of_coprime⟩
  by_contra no
  obtain ⟨l,lp,lj,le⟩:=Nat.Prime.not_coprime_iff_dvd.mp no
  have branch:=lp.dvd_mul.mp (le.trans (Nat.lcm_dvd_mul (p^2-1) (M p)))
  obtain ⟨r,ne,eq⟩:=collision lp lj branch
  exact ne (bij.1 eq)

private theorem two_factor : p^2-1=(p-1)*(p+1) := by
  obtain ⟨k,e⟩:=Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
  have f : p^2=(p-1)*(p+1)+1:=by rw [e];simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel];ring
  omega

/-- Excluding both signed linear neighbors leaves only the norm-one
cyclotomic cubic obstruction. -/
theorem prime_criterion {q : ℕ} [Fact q.Prime] (off : ¬q∣p-1 ∧ ¬q∣p+1) :
    Function.Bijective (powerRow (p:=p) q) ↔ ¬q∣M p := by
  rw [criterion,(Fact.out : q.Prime).coprime_iff_not_dvd]
  constructor
  · exact fun h k=>h (k.trans (Nat.dvd_lcm_right ..))
  · intro no e
    have two : ¬q∣p^2-1:=by rw [two_factor,(Fact.out : q.Prime).dvd_mul];tauto
    exact ((Fact.out : q.Prime).dvd_mul.mp (e.trans (Nat.lcm_dvd_mul (p^2-1) (M p)))).elim two no

/-- Both directions when the two odd primes lie strictly within the
doubling boundary, with neither signed neighbor reaching twice p. -/
theorem balanced {q : ℕ} [Fact q.Prime] (po : 2<p) (lt : p<q) (gap : q+1<2*p) :
    (Function.Bijective (powerRow (p:=p) q) ↔ ¬q∣M p) ∧
    (Function.Bijective (powerRow (p:=q) p) ↔ ¬p∣M q) := by
  have hp:=Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  have hq:=Nat.odd_iff.mp ((Fact.out : q.Prime).odd_of_ne_two (by omega))
  constructor
  · apply prime_criterion
    exact ⟨Nat.not_dvd_of_pos_of_lt (by omega) (by omega),Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
  · apply prime_criterion;constructor
    · intro d;obtain ⟨k,e⟩:=d
      have b : 2≤k:=by by_contra! no;interval_cases k <;> simp_all <;> omega
      have :=Nat.mul_le_mul_left p b;omega
    · intro d;obtain ⟨k,e⟩:=d
      have b : 2≤k:=by by_contra! no;interval_cases k <;> simp_all;omega
      have :=Nat.mul_le_mul_left p b;omega

end PrimeFactors.CubicPowerPermutation
