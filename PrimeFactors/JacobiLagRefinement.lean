import PrimeFactors.JacobiRationalLagSlopes
import PrimeFactors.CyclicReciprocalChordMass

/-! # Exact change of level for rational Jacobi-prefix energy slopes

The four periodic degree-one Bernoulli terms in the slope obey a finite
distribution relation. Coprimality is required for the refinement factor,
and may be tested on the product. -/

namespace PrimeFactors.JacobiLagRefinement

open Finset JacobiRationalLagSlopes

noncomputable def reading (N : ℕ) [NeZero N] (d j : ℕ) : ℤ := slope N (j*N/d)

private def atom (d j : ℕ) : ℤ := d-2*(j%d:ℕ)

private theorem affine_sum {k : ℕ} (kp : 0<k) (c m : ℕ) (cop : m.Coprime k) :
    2*(∑a∈range k,((c+a*m)%k:ℕ):ℤ)=k*((k:ℤ)-1) := by
  letI : NeZero k:=⟨kp.ne'⟩
  obtain ⟨u,eu⟩:=(ZMod.isUnit_iff_coprime m k).mpr cop
  let e:=u.mulLeft.trans (Equiv.addLeft (c:ZMod k))
  have ev (x : ZMod k) : e x=(c:ZMod k)+x*(m:ZMod k):=by
    change (c:ZMod k)+u.val*x=_
    rw [eu,mul_comm]
  have sums:=Equiv.sum_comp e (fun x : ZMod k=>(x.val:ℤ))
  have cast (x : ZMod k) : (e x).val=(c+x.val*m)%k:=by
    rw [ev,←ZMod.val_natCast (n:=k) (c+x.val*m)]
    simp [Nat.cast_mul,Nat.cast_add,ZMod.natCast_zmod_val]
  simp_rw [cast] at sums
  have f (i : ℕ): 2*(∑a∈range i,(a:ℤ))=(i:ℤ)*(i-1):=by
    induction i with
    | zero=>norm_num
    | succ i ih=>rw [sum_range_succ]; push_cast; linear_combination ih
  have l:=CyclicReciprocalChordMass.sum_val (N:=k) (fun a : ℕ=>(((c+a*m)%k:ℕ):ℤ))
  have r:=CyclicReciprocalChordMass.sum_val (N:=k) (fun a : ℕ=>(a:ℤ))
  rw [←l,sums,r]
  exact f k

private theorem atom_lifts {d k : ℕ} (dp : 0<d) (kp : 0<k) (m j : ℕ) (cop : m.Coprime k) :
    ∑a∈range k,atom (d*k) ((j+a*d)*m)=(k:ℤ)*atom d (j*m) := by
  let c:=j*m/d
  have rep (a : ℕ) : ((j+a*d)*m)%(d*k)=(j*m)%d+d*((c+a*m)%k):=by
    rw [Nat.mod_mul,show (j+a*d)*m=j*m+(a*m)*d by ring,Nat.add_mul_mod_self_right,
      Nat.add_mul_div_right _ _ dp]
  have expr (a : ℕ) : atom (d*k) ((j+a*d)*m)=d*(k:ℤ)-2*((j*m)%d:ℕ)-2*d*((c+a*m)%k:ℕ) := by
    simp only [atom,rep,Nat.cast_mul,Nat.cast_add]; ring
  simp_rw [expr]
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum]
  have both:=congrArg (fun z : ℤ=>(d:ℤ)*z) (affine_sum kp c m cop)
  dsimp only at both
  unfold atom
  linear_combination -both

private theorem model {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [NeZero (p*q)]
    (ne : p≠q) (op : p≠2) (oq : q≠2) {d : ℕ} (dp : 0<d) (j : ℕ) :
    (d:ℤ)*reading (p*q) d j=atom d (j*1)*((p:ℤ)*q)-atom d (j*q)*p-atom d (j*p)*q+atom d (j*(p*q)) := by
  have eq:=rational ne op oq j d dp
  simp only [reading,atom,mul_one]
  linear_combination eq

/-- Summing all k fine lifts gives one coarse slope with coefficient one.
The numerator j can be arbitrary, including zero and unreduced fractions. -/
theorem refine_grid {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [NeZero (p*q)]
    (ne : p≠q) (op : p≠2) (oq : q≠2) {d k : ℕ} (dp : 0<d) (kp : 0<k)
    (cop : (p*q).Coprime k) (j : ℕ) :
    (∑a∈range k,reading (p*q) (d*k) (j+a*d))=reading (p*q) d j := by
  let N:=p*q
  have cp:=Nat.coprime_mul_iff_left.mp cop
  have comb : ((d:ℤ)*k)*(∑a∈range k,reading N (d*k) (j+a*d))=
      ∑a∈range k,(atom (d*k) ((j+a*d)*1)*((p:ℤ)*q)-atom (d*k) ((j+a*d)*q)*p-
        atom (d*k) ((j+a*d)*p)*q+atom (d*k) ((j+a*d)*N)) := by
    rw [mul_sum]
    exact sum_congr rfl (fun a _=>by simpa only [Nat.cast_mul] using model ne op oq (Nat.mul_pos dp kp) (j+a*d))
  simp only [sum_add_distrib,sum_sub_distrib,←sum_mul] at comb
  rw [atom_lifts dp kp 1 j (Nat.coprime_one_left k),atom_lifts dp kp q j cp.2,
    atom_lifts dp kp p j cp.1,atom_lifts dp kp N j cop] at comb
  have both:=congrArg (fun a : ℤ=>(k:ℤ)*a) (model ne op oq dp j)
  apply mul_left_cancel₀ (a:=((d:ℤ)*k)) (by exact_mod_cast (Nat.mul_pos dp kp).ne')
  change _*(∑a∈range k,reading N (d*k) (j+a*d))=_
  dsimp only at both
  linear_combination comb-both

private theorem atom_neg {d j m : ℕ} (pos : 0<j) (lt : j<d) (cop : m.Coprime d) :
    atom d ((d-j)*m)= -atom d (j*m) := by
  have nd : ¬d∣j*m:=by
    intro hit
    have :=cop.symm.dvd_of_dvd_mul_right hit
    exact (not_le_of_gt lt) (Nat.le_of_dvd pos this)
  letI : NeZero d:=⟨(pos.trans lt).ne'⟩
  have nz : ((j*m:ℕ):ZMod d)≠0 := (ZMod.natCast_zmod_eq_zero_iff_dvd ..).not.mpr nd
  letI : NeZero ((j*m:ℕ):ZMod d):=⟨nz⟩
  have eqz : (((d-j)*m:ℕ):ZMod d)= -((j*m:ℕ):ZMod d) := by
    push_cast [Nat.cast_sub lt.le]; simp
  have eq:=congrArg ZMod.val eqz
  rw [ZMod.val_neg_of_ne_zero,ZMod.val_natCast,ZMod.val_natCast] at eq
  unfold atom
  rw [eq,Nat.cast_sub (Nat.mod_lt _ (pos.trans lt)).le]
  ring

/-- Proper complementary numerators have opposite slopes, provided the
whole width is coprime to the product. The zero numerator is excluded. -/
theorem reflect_grid {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [NeZero (p*q)]
    (ne : p≠q) (op : p≠2) (oq : q≠2) {d j : ℕ} (pos : 0<j) (lt : j<d) (cop : (p*q).Coprime d) :
    reading (p*q) d (d-j)= -reading (p*q) d j := by
  have cp:=Nat.coprime_mul_iff_left.mp cop
  have dp:=pos.trans lt
  have eq:=model ne op oq dp (d-j)
  simp only [atom_neg pos lt (Nat.coprime_one_left d),atom_neg pos lt cp.2,atom_neg pos lt cp.1,
    atom_neg pos lt cop] at eq
  have orig:=model ne op oq dp j
  apply mul_left_cancel₀ (a:=(d:ℤ)) (by exact_mod_cast dp.ne')
  linear_combination eq+orig

end PrimeFactors.JacobiLagRefinement
