import PrimeFactors.JacobiPrefixVariance

/-! # The finite probability law of the missing Jacobi-prefix spectral mass

The public grid carries reciprocal squared chord weights, with weight zero
at the origin. Conditioning this law on unit frequencies gives the true
normalized spectrum with its mean removed. The full defect is also the
frequency of one rational predicate on pairs of residues. -/

namespace PrimeFactors.JacobiChordQuadrature

open Finset JacobiPrefixMeanSquare
open scoped Classical

/-- Proportion of the unconditioned mass that is missing from the unit grid. -/
noncomputable def defect (p q : ℕ) : ℚ := ((p:ℚ)^2+q^2-2)/(((p:ℚ)*q)^2-1)

noncomputable def mass {N : ℕ} [NeZero N] (T : Finset (ZMod N)) : ℝ :=
  ∑k∈T,chordWeight k

noncomputable def units (N : ℕ) [NeZero N] : Finset (ZMod N) := univ.filter IsUnit

/-- Normalized weighted reading of any real function on a specified support. -/
noncomputable def average {N : ℕ} [NeZero N] (T : Finset (ZMod N)) (f : ZMod N→ℝ) : ℝ :=
  (∑k∈T,chordWeight k*f k)/mass T

private theorem grid_mass {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [NeZero (p*q)] (ne : p≠q) :
    let U:=units (p*q)
    12*mass (univ : Finset (ZMod (p*q)))=((p:ℝ)*q)^2-1 ∧
    12*mass U=((p:ℝ)^2-1)*((q:ℝ)^2-1) ∧
    12*mass Uᶜ=(p:ℝ)^2+q^2-2 := by
  let U:=units (p*q)
  have full:=CyclicReciprocalChordMass.total (N:=p*q)
  push_cast at full
  have kept:=JacobiPrefixVariance.unit_mass ne
  rw [←sum_filter] at kept
  change 12*(∑k∈U,chordWeight k)=_ at kept
  have split:=sum_add_sum_compl U (f:=chordWeight)
  exact ⟨full,kept,by change 12*(∑k∈Uᶜ,chordWeight k)=_; nlinarith only [full,kept,split]⟩

private theorem positive {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [NeZero (p*q)] (ne : p≠q) :
    0<mass (univ : Finset (ZMod (p*q))) ∧ 0<mass (units (p*q)) ∧ 0<mass (units (p*q))ᶜ := by
  obtain ⟨full,keep,missing⟩:=grid_mass ne
  have a : (1:ℝ)<p:=by exact_mod_cast hp.out.one_lt
  have b : (1:ℝ)<q:=by exact_mod_cast hq.out.one_lt
  have ax:=one_lt_pow₀ a (by decide : 2≠0)
  have bx:=one_lt_pow₀ b (by decide : 2≠0)
  have both:=one_lt_mul_of_lt_of_le a b.le
  exact ⟨by linarith only [full,one_lt_pow₀ both (by decide : 2≠0)],
    by linarith only [keep,mul_pos (sub_pos.mpr ax) (sub_pos.mpr bx)],
    by linarith only [missing,ax,bx]⟩

theorem missing_fraction {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [NeZero (p*q)] (ne : p≠q) :
    mass (units (p*q))ᶜ/mass (univ : Finset (ZMod (p*q)))=(defect p q:ℝ) := by
  obtain ⟨full,_,missing⟩:=grid_mass ne
  have pos:=(positive ne).1
  unfold defect; push_cast
  rw [←missing,←full]
  field_simp [pos.ne']; ring

/-- The nonunit indicator attains the largest discrepancy of a reading
taking values in [0,1] between the public and conditioned laws. -/
theorem sharp_discrepancy {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [NeZero (p*q)] (ne : p≠q) :
    (∀f : ZMod (p*q)→ℝ, (∀k,0≤f k ∧ f k≤1) →
      |average univ f-average (units (p*q)) f|≤(defect p q:ℝ)) ∧
    let flag:=fun k : ZMod (p*q)=>if IsUnit k then (0:ℝ) else 1
    average univ flag-average (units (p*q)) flag=(defect p q:ℝ) := by
  let U:=units (p*q)
  obtain ⟨pos,up,cp⟩:=positive ne
  change 0<mass U at up
  change 0<mass Uᶜ at cp
  rw [←missing_fraction ne]
  have split : mass U+mass Uᶜ=mass univ:=sum_add_sum_compl ..
  constructor
  · intro f rangeF
    let raw (T : Finset (ZMod (p*q))):=∑k∈T,chordWeight k*f k
    have a (T : Finset (ZMod (p*q))) : 0≤raw T ∧ raw T≤mass T:=by
      constructor
      · exact sum_nonneg (fun k _=>mul_nonneg (by dsimp [chordWeight]; positivity) (rangeF k).1)
      · exact sum_le_sum (fun k _=>mul_le_of_le_one_right (by dsimp [chordWeight]; positivity) (rangeF k).2)
    have mix : raw U+raw Uᶜ=raw univ:=sum_add_sum_compl ..
    have bound : 0≤average U f ∧ average U f≤1:=⟨div_nonneg (a U).1 up.le,(div_le_one up).mpr (a U).2⟩
    have identity : mass (N:=p*q) univ*(average univ f-average U f)=raw Uᶜ-mass Uᶜ*average U f := by
      have u : mass U*average U f=raw U:=by unfold average; field_simp [up.ne']; rfl
      have b : mass (N:=p*q) univ*average univ f=raw univ:=by unfold average; field_simp [pos.ne']; rfl
      rw [mul_sub,b,←split,add_mul,u]; linarith only [mix]
    change |average univ f-average U f|≤mass Uᶜ/mass (N:=p*q) univ
    rw [le_div_iff₀ pos,mul_comm,←abs_of_pos pos,←abs_mul,identity,abs_le]
    constructor
    · linarith only [(a Uᶜ).1,mul_le_of_le_one_right cp.le bound.2]
    · linarith only [(a Uᶜ).2,mul_nonneg cp.le bound.1]
  · dsimp only
    unfold average
    have u : ∑k∈U,chordWeight k*(if IsUnit k then (0:ℝ) else 1)=0:=
      sum_eq_zero (fun k hk=>by simp [(mem_filter.mp hk).2])
    have c : ∑k∈Uᶜ,chordWeight k*(if IsUnit k then (0:ℝ) else 1)=mass Uᶜ:=
      sum_congr rfl (fun k hk=>by simp [show ¬IsUnit k by intro a; exact mem_compl.mp hk (by simp [U,units,a])])
    change _-(∑k∈U,_)/mass U=_
    rw [←sum_add_sum_compl U (fun k=>chordWeight k*(if IsUnit k then (0:ℝ) else 1)),u,c]
    simp [U]

/-- Residue representatives 1…N, excluding the ordered pair (N,N). -/
noncomputable def board (N : ℕ) : Finset (ℕ×ℕ) := ((Ioc 0 N) ×ˢ (Ioc 0 N)).erase (N,N)

/-- The only measured bit tests whether the two residues have a common
nontrivial divisor with the public modulus. -/
noncomputable def hits (N : ℕ) := (board N).filter (fun z=>¬(z.1.gcd z.2).Coprime N)

theorem board_size {N : ℕ} (np : 0<N) : (board N).card+1=N^2 := by
  have mem : (N,N)∈(Ioc 0 N) ×ˢ (Ioc 0 N):=by simp [np]
  simpa [board,card_product,pow_two] using card_erase_add_one mem

theorem hit_count {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) :
    (hits (p*q)).card+2=p^2+q^2 := by
  let N:=p*q
  let M (d : ℕ):=(Ioc 0 N).filter (d∣·)
  let A:=M p ×ˢ M p
  let B:=M q ×ˢ M q
  have np:=Nat.mul_pos pp.pos qp.pos
  have cpq:=(Nat.coprime_primes pp qp).mpr ne
  have ax : (M p).card=q:=by simp [M,N,Nat.Ioc_filter_dvd_card_eq_div,Nat.mul_div_cancel_left _ pp.pos]
  have bx : (M q).card=p:=by simp [M,N,Nat.Ioc_filter_dvd_card_eq_div,Nat.mul_div_cancel _ qp.pos]
  have both {i : ℕ} (a : i∈M p) (b : i∈M q) : i=N := by
    have size:=mem_Ioc.mp (mem_filter.mp a).1
    exact size.2.antisymm (Nat.le_of_dvd size.1 (cpq.mul_dvd_of_dvd_of_dvd (mem_filter.mp a).2 (mem_filter.mp b).2))
  have inA : (N,N)∈A := by simp [A,M,N,pp.pos,qp.pos]
  have inB : (N,N)∈B := by simp [B,M,N,pp.pos,qp.pos]
  have single : A∩B={(N,N)} := by
    ext z; rcases z with ⟨i,j⟩
    constructor
    · intro h
      obtain ⟨a,b⟩:=mem_inter.mp h
      exact mem_singleton.mpr (Prod.ext (both (mem_product.mp a).1 (mem_product.mp b).1)
        (both (mem_product.mp a).2 (mem_product.mp b).2))
    · intro h; rw [mem_singleton.mp h]; exact mem_inter.mpr ⟨inA,inB⟩
  have join : hits N=(A∪B).erase (N,N) := by
    ext z
    have pa : (z.1.gcd z.2).Coprime p ↔ ¬p∣z.1.gcd z.2:=Nat.coprime_comm.trans pp.coprime_iff_not_dvd
    have qb : (z.1.gcd z.2).Coprime q ↔ ¬q∣z.1.gcd z.2:=Nat.coprime_comm.trans qp.coprime_iff_not_dvd
    simp only [hits,board,M,A,B,mem_erase,mem_filter,mem_product,mem_union,N,Nat.coprime_mul_iff_right,
      pa,qb,Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨nz,x,y⟩,h⟩
      refine ⟨nz,?_⟩
      by_cases left : p∣z.1 ∧ p∣z.2
      · exact Or.inl ⟨⟨x,left.1⟩,y,left.2⟩
      · have right : q∣z.1 ∧ q∣z.2:=Classical.byContradiction (fun neg=>h ⟨left,neg⟩)
        exact Or.inr ⟨⟨x,right.1⟩,y,right.2⟩
    · rintro ⟨nz,⟨⟨x,i⟩,y,j⟩|⟨⟨x,i⟩,y,j⟩⟩
      · exact ⟨⟨nz,x,y⟩,fun h=>h.1 ⟨i,j⟩⟩
      · exact ⟨⟨nz,x,y⟩,fun h=>h.2 ⟨i,j⟩⟩
  have card1:=card_union_add_card_inter A B
  rw [single,card_singleton] at card1
  have aa : A.card=q^2:=by simp [A,ax,pow_two]
  have bb : B.card=p^2:=by simp [B,bx,pow_two]
  have card2:=card_erase_add_one (mem_union_left B inA)
  change (hits N).card+2=_
  rw [aa,bb] at card1
  rw [join]; omega

end PrimeFactors.JacobiChordQuadrature
