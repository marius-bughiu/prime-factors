import PrimeFactors.OddPrefixRationalPeriods

/-! # Denominator parity from an initially silent rational-slope word -/

namespace PrimeFactors.OddPrefixRationalBaseline

open Finset OddPrefixRationalWrap OddPrefixRationalPeriods OddPrefixFirstWrap OddPrefixShiftKernel
open private PrimeFactors.ThirdGridFlatProfiles.negative from PrimeFactors.ThirdGridFlatProfiles
open private PrimeFactors.OddPrefixRationalWrap.height_edges from PrimeFactors.OddPrefixRationalWrap

private theorem phase_site {s d : ℕ} (sp : 0<s) (t : ℕ) :
    ∃ j : ℕ, 0<j ∧ j≤2*s ∧ j≡d*t [MOD 2*s] := by
  let r:=d*t%(2*s)
  have bound : r<2*s := Nat.mod_lt _ (by omega)
  by_cases z : r=0
  · exact ⟨2*s,by omega,by omega,by simpa only [Nat.ModEq,Nat.mod_self] using z.symm⟩
  · exact ⟨r,by omega,by omega,by simp [Nat.ModEq,r]⟩

private theorem signed_wave {d s : ℕ} [Fact d.Prime] (odd : Odd d) (cop : s.Coprime d)
    {x : U d} {f : Fraction} (info : Fits s x f) :
    ∃ h : Bit, ∀ {j t : ℕ}, 0<j → j<d → j*f.num<d → j≡d*t [MOD 2*s] →
      column x (j:ZMod d)=wave f.num f.den t + h := by
  obtain ⟨y,repr,sign⟩:=info.lift
  have base {j t : ℕ} (lo:j*f.num<d) (ph:j≡d*t [MOD 2*s]) :
      column y (j:ZMod d)=wave f.num f.den t := by
    have eq:=lane odd info.positive (cop.coprime_dvd_left info.divides) y repr
      (ph.of_dvd (Nat.mul_dvd_mul_left 2 info.divides)) (by omega : j*f.num<2*d)
    simpa only [wave,Nat.not_le.mpr lo,false_and,if_false,add_zero] using eq
  rcases sign with rfl|rfl
  · exact ⟨0,fun {_ _} _ _ lo ph=>by rw [add_zero]; exact base lo ph⟩
  · refine ⟨1,fun {j _} jp jd lo ph=>?_⟩
    have nz : (j:ZMod d)≠0 := fun h=>Nat.not_dvd_of_pos_of_lt jp jd
      ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h)
    rw [PrimeFactors.ThirdGridFlatProfiles.negative odd y nz,base lo ph,add_comm]

/-- Every residue phase has a representative in the first 2s sites. When these
sites lie below all thresholds, their common zero sum implies a zero sum of
the rational ceiling parities at every integral phase. -/
theorem waves_zero {ι : Type*} [Fintype ι] {d s : ℕ} [Fact d.Prime]
    (odd : Odd d) (sp : 0<s) (cop : s.Coprime d) (inside : 2*s<d)
    (xs : ι→U d) (labels : ι→Fraction) (fits : ∀ i,Fits s (xs i) (labels i))
    (small : ∀ i,2*s*(labels i).num<d)
    (zero : ∀ j : ℕ, 0<j → j≤2*s → ∑ i,column (xs i) (j:ZMod d)=0) (t : ℕ) :
    ∑ i,wave (labels i).num (labels i).den t=0 := by
  classical
  choose h offset using fun i=>signed_wave odd cop (fits i)
  have all_phases (n : ℕ) :
      (∑ i,wave (labels i).num (labels i).den n)+(∑ i,h i)=0 := by
    obtain ⟨j,jp,le,ph⟩:=phase_site (d:=d) sp n
    rw [←sum_add_distrib]
    refine Eq.trans (sum_congr rfl fun i _=>?_) (zero j jp le)
    exact (offset i jp (by omega) ((Nat.mul_le_mul_right _ le).trans_lt (small i)) ph).symm
  have start (i : ι) : wave (labels i).num (labels i).den 0=0 := by
    have vp:=(fits i).positive
    simp only [wave,height,zero_mul,zero_add,Nat.div_eq_of_lt (by omega : (labels i).den-1<(labels i).den),Nat.cast_zero]
  have z:=all_phases 0
  simp only [start,sum_const_zero,zero_add] at z
  simpa only [z,add_zero] using all_phases t

/-- Two agreeing candidate rows give the four-column zero relation for all
canonical fractions, provided their first 2s sites precede every wrap. -/
theorem canonical_waves {d s : ℕ} [prime : Fact d.Prime] (odd : Odd d) (sp : 0<s)
    (cop : s.Coprime d) {a b c e : U d} (sites : 2*s≤ThirdGridFlatProfiles.cutoff d)
    (small : ∀ i : Fin 4,2*s*(canonical s (![a,b,c,e] i)).num<d)
    (read : ∀ j : ℕ, 0<j → j≤ThirdGridFlatProfiles.cutoff d → Agrees a b c e j)
    (t : ℕ) :
    ∑ i : Fin 4, wave (canonical s (![a,b,c,e] i)).num (canonical s (![a,b,c,e] i)).den t=0 := by
  let xs : Fin 4→U d:=![a,b,c,e]
  have dp := prime.out.one_lt
  have inside : 2*s<d := by dsimp [ThirdGridFlatProfiles.cutoff] at sites; omega
  apply waves_zero odd sp cop inside xs (fun i=>canonical s (xs i)) (fun _=>canonical_fits sp cop _) small _ t
  intro j jp le
  have agree:=read j jp (le.trans sites)
  simp only [xs,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.sum_univ_zero,
    add_zero,Matrix.cons_val_fin_one]
  change column a j + (column b j+(column c j+column e j))=0
  rw [←add_assoc,show column a j+column b j=column c j+column e j from agree,CharTwo.add_self_eq_zero]

/-- At opposite phases, ceiling parities sum to the complement of the
indicator that the reduced denominator divides the phase. -/
theorem reflect_wave {s u v t : ℕ} (vp : 0<v) (dv : v∣s) (red : u.Coprime v) (le : t≤2*s) :
    wave u v t+wave u v (2*s-t) = if v∣t then 0 else 1 := by
  obtain ⟨w,rfl⟩:=dv
  let A:=height u v t
  let B:=height u v (2*(v*w)-t)
  let S:=2*(w*u)
  obtain ⟨al,ah⟩:=PrimeFactors.OddPrefixRationalWrap.height_edges (u:=u) (t:=t) vp
  obtain ⟨bl,bh⟩:=PrimeFactors.OddPrefixRationalWrap.height_edges (u:=u) (t:=2*(v*w)-t) vp
  change t*u≤A*v at al
  change A*v<t*u+v at ah
  change (2*(v*w)-t)*u≤B*v at bl
  change B*v<(2*(v*w)-t)*u+v at bh
  have whole : t*u+(2*(v*w)-t)*u=S*v := by
    rw [←Nat.add_mul,Nat.add_sub_of_le le]; dsimp [S]; ring
  have low : S≤A+B := Nat.le_of_mul_le_mul_right (show S*v≤(A+B)*v by nlinarith only [al,bl,whole]) vp
  have high : A+B<S+2 := Nat.lt_of_mul_lt_mul_right (show (A+B)*v<(S+2)*v by nlinarith only [ah,bh,whole])
  have parity : (S:Bit)=0 := by change ((2*(w*u):ℕ):Bit)=0; push_cast; rw [show (2:Bit)=0 by decide,zero_mul]
  change (A:Bit)+(B:Bit)=_
  rw [←Nat.cast_add]
  by_cases divides : v∣t
  · obtain ⟨q,hq⟩:=show v∣t from divides
    have exactA : A*v=t*u := by
      have ex : t*u=(q*u)*v := by rw [hq]; ring
      have bound : A<q*u+1 := Nat.lt_of_mul_lt_mul_right (show A*v<(q*u+1)*v by nlinarith only [ah,ex])
      have bound' : q*u≤A := Nat.le_of_mul_le_mul_right (show q*u*v≤A*v by omega) vp
      rw [show A=q*u by omega,ex]
    have close : A+B<S+1 := Nat.lt_of_mul_lt_mul_right (show (A+B)*v<(S+1)*v by nlinarith only [bh,exactA,whole])
    rw [if_pos divides,show A+B=S by omega,parity]
  · have neq : A*v≠t*u := by
      intro eq
      exact divides (red.symm.dvd_of_dvd_mul_right (show v∣t*u from ⟨A,by rw [←eq]; ring⟩))
    have strong : S<A+B := Nat.lt_of_mul_lt_mul_right (show S*v<(A+B)*v by
      nlinarith only [lt_of_le_of_ne al (Ne.symm neq),bl,whole])
    rw [if_neg divides,show A+B=S+1 by omega,Nat.cast_add,parity,Nat.cast_one,zero_add]

/-- A zero relation with an even number of reduced waves contains an even
number of terms at each exact denominator. The conclusion has no bound on
the numerators or the number of terms. -/
theorem even_fibers {ι : Type*} [Fintype ι] {d s : ℕ} [Fact d.Prime] (sp : 0<s)
    (xs : ι→U d) (labels : ι→Fraction) (fits : ∀ i,Fits s (xs i) (labels i))
    (evenN : Even (Fintype.card ι)) (zero : ∀ t,∑ i,wave (labels i).num (labels i).den t=0)
    (v : ℕ) : Even ((univ.filter fun i=>(labels i).den=v).card) := by
  classical
  let den i:=(labels i).den
  let D:=univ.image den
  let count n:=(univ.filter fun i=>den i=n).card
  have maps (i : ι) (_ : i∈univ) : den i∈D := mem_image_of_mem _ (mem_univ i)
  have grouped (n : ℕ) (bound:n≤2*s) :
      ∑ v∈D, (if v∣n then (count v:Bit) else 0)=0 := by
    have opposite : ∑ i, (if den i∣n then (0:Bit) else 1)=0 := by
      calc _ = ∑ i, (wave (labels i).num (den i) n + wave (labels i).num (den i) (2*s-n)) :=
             sum_congr rfl fun i _=>(reflect_wave (fits i).positive (fits i).divides (fits i).reduced bound).symm
           _ = _ := by rw [sum_add_distrib,zero,zero,add_zero]
    have flip (i : ι) : (if den i∣n then (1:Bit) else 0)=1+(if den i∣n then 0 else 1) := by
      by_cases h : den i∣n <;> simp [h,show (1:Bit)+1=0 by decide]
    have total : ((Fintype.card ι:ℕ):Bit)=0 :=
      (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr (even_iff_two_dvd.mp evenN)
    have sum := sum_fiberwise_of_maps_to' maps (fun v=>if v∣n then (1:Bit) else 0)
    simp only [sum_const,nsmul_eq_mul,mul_ite,mul_one,mul_zero] at sum
    calc _ = ∑ i, (if den i∣n then (1:Bit) else 0) := sum
         _ = _ := by simp only [flip,sum_add_distrib,opposite,sum_const,card_univ,nsmul_eq_mul,mul_one,total,add_zero]
  have clear (n : ℕ) : n∈D → (count n:Bit)=0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      obtain ⟨i,_,hi⟩:=mem_image.mp hn
      have positive : 0<n := hi ▸ (fits i).positive
      have bound : n≤s := hi ▸ Nat.le_of_dvd sp (fits i).divides
      have eq:=sum_eq_single (s:=D) (f:=fun v=>if v∣n then (count v:Bit) else 0) n
        (fun m hm diff=>by
          by_cases dv : m∣n
          · simpa only [if_pos dv] using ih m (lt_of_le_of_ne (Nat.le_of_dvd positive dv) diff) hm
          · simp [dv]) (fun h=>False.elim (h hn))
      simpa only [dvd_refl,if_true] using eq.symm.trans (grouped n (by omega))
  apply even_iff_two_dvd.mpr
  apply (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp
  by_cases hv : v∈D
  · exact clear v hv
  · have empty : (univ.filter fun i=>den i=v)=∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro i hi
      apply hv
      rw [←(mem_filter.mp hi).2]
      exact maps i (mem_univ i)
    change (((univ.filter fun i=>den i=v).card:ℕ):Bit)=0
    rw [empty,card_empty,Nat.cast_zero]

end PrimeFactors.OddPrefixRationalBaseline
