import PrimeFactors.WedgeSecondOrder

/-! # A two-prime power sum for the next strict-wedge bit

Distinct split primes are taken in increasing order. At positive exponents
i and j the remaining square or twice-square has cutoff D/(p^i q^j).
The prime pairs, exponent ranges and integer square roots are determined
by D. The shell factorization proves the equality of the two finite sums.
-/

namespace PrimeFactors.WedgePairPowerPrefix
open Finset DivisorPrefixModFour WedgeParitySupport WedgeSecondOrder
open scoped Classical
open private PrimeFactors.WedgeSecondOrder.layer from PrimeFactors.WedgeSecondOrder
open private PrimeFactors.WedgeParitySupport.unmarked PrimeFactors.WedgeParitySupport.kernel_mem
  PrimeFactors.WedgeParitySupport.exponent_count PrimeFactors.WedgeParitySupport.outside_value
  PrimeFactors.WedgeParitySupport.prefix_per_power PrimeFactors.WedgeParitySupport.axisPrefix
  from PrimeFactors.WedgeParitySupport

/-- Each unordered pair from S is represented exactly once. -/
noncomputable def increasingPairs (S : Finset ℕ) : Finset (ℕ×ℕ) :=
  (S ×ˢ S).filter fun z => z.1<z.2

private theorem mem_increasing {S : Finset ℕ} {p q : ℕ} :
    (p,q)∈increasingPairs S ↔ p∈S ∧ q∈S ∧ p<q := by
  simp only [increasingPairs,mem_filter,mem_product]
  tauto

private theorem sum_over_pairs (S : Finset ℕ) (f : Finset ℕ → ℕ) :
    (∑ t ∈ S.powersetCard 2, f t) = ∑ z∈increasingPairs S, f {z.1,z.2} := by
  let pair := fun z : ℕ×ℕ => ({z.1,z.2} : Finset ℕ)
  have cover : (increasingPairs S).image pair = S.powersetCard 2 := by
    ext T
    constructor
    · rintro ht
      obtain ⟨⟨p,q⟩,mem,rfl⟩ := mem_image.mp ht
      obtain ⟨hp,hq,lt⟩ := mem_increasing.mp mem
      refine mem_powersetCard.mpr ⟨?_,card_pair lt.ne⟩
      intro r hr
      rcases (by simpa [pair] using hr : r=p ∨ r=q) with rfl | rfl
      · exact hp
      · exact hq
    · intro ht
      obtain ⟨sub,card⟩ := mem_powersetCard.mp ht
      obtain ⟨p,q,ne,rfl⟩ := card_eq_two.mp card
      have hp := sub (mem_insert_self ..)
      have hq := sub (mem_insert_of_mem (mem_singleton_self _))
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact mem_image.mpr ⟨(p,q),mem_increasing.mpr ⟨hp,hq,lt⟩,rfl⟩
      · exact mem_image.mpr ⟨(q,p),mem_increasing.mpr ⟨hq,hp,gt⟩,pair_comm ..⟩
  rw [←cover,sum_image]
  rintro ⟨p,q⟩ h ⟨r,s⟩ k eq
  obtain ⟨_,_,pq⟩ := mem_increasing.mp h
  obtain ⟨_,_,rs⟩ := mem_increasing.mp k
  change ({p,q}:Finset ℕ)={r,s} at eq
  have pp : p∈({r,s}:Finset ℕ) := eq ▸ mem_insert_self ..
  have qq : q∈({r,s}:Finset ℕ) := eq ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert,mem_singleton] at pp qq
  exact Prod.ext (by omega) (by omega)

private noncomputable def localPair (n p q : ℕ) : ℕ :=
  coefficient p (n.factorization p)*coefficient q (n.factorization q)*
    ∏ r∈n.primeFactors \ {p,q}, gate r (n.factorization r)

private theorem raw_pairs (n : ℕ) :
    pairSupport n = ∑ z∈increasingPairs n.primeFactors, localPair n z.1 z.2 := by
  rw [pairSupport,PrimeFactors.WedgeSecondOrder.layer,sum_over_pairs]
  apply sum_congr rfl
  rintro ⟨p,q⟩ h
  simp only [localPair,prod_pair (mem_increasing.mp h).2.2.ne]

private theorem pair_gates (n p q : ℕ) :
    (∏ r∈n.primeFactors \ {p,q}, gate r (n.factorization r)) =
      if oddKernel n ⊆ {p,q} then 1 else 0 := by
  simp only [gate,prod_boole]
  congr 1
  apply propext
  constructor
  · intro h t ht
    obtain ⟨mem,ne,v⟩ := mem_filter.mp ht
    by_contra no
    have := h t (mem_sdiff.mpr ⟨mem,no⟩)
    omega
  · intro h t ht
    obtain ⟨mem,out⟩ := mem_sdiff.mp ht
    by_contra! no
    exact out (h (mem_filter.mpr ⟨mem,no.1,by omega⟩))

private theorem quotient_kernel {n p q i j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pn : p≠2) (qn : q≠2) (ne : p≠q) (div : p^i*q^j∣n) :
    oddKernel (n/(p^i*q^j))=∅ ↔ oddKernel n ⊆ {p,q} ∧
      (n.factorization p-i)%2=0 ∧ (n.factorization q-j)%2=0 := by
  rw [PrimeFactors.WedgeParitySupport.unmarked,Nat.factorization_div div,
    Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
    hp.factorization_pow,hq.factorization_pow]
  simp only [Finsupp.tsub_apply,Finsupp.add_apply]
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro r hr
      by_contra no
      simp only [mem_insert,mem_singleton,not_or] at no
      obtain ⟨rn,v⟩ := PrimeFactors.WedgeParitySupport.kernel_mem.mp hr
      have odd := h r rn
      simp only [Finsupp.single_eq_of_ne (Ne.symm no.1),Finsupp.single_eq_of_ne (Ne.symm no.2),
        add_zero,Nat.sub_zero] at odd
      omega
    · simpa [Finsupp.single_eq_of_ne ne.symm] using h p pn
    · simpa [Finsupp.single_eq_of_ne ne] using h q qn
  · rintro ⟨rest,ep,eq⟩ r rn
    rcases eq_or_ne r p with rfl | rp
    · simpa [Finsupp.single_eq_of_ne ne.symm] using ep
    rcases eq_or_ne r q with rfl | rq
    · simpa [Finsupp.single_eq_of_ne ne] using eq
    simp only [Finsupp.single_eq_of_ne (Ne.symm rp),Finsupp.single_eq_of_ne (Ne.symm rq),
      add_zero,Nat.sub_zero]
    by_contra! bad
    have mem := rest (PrimeFactors.WedgeParitySupport.kernel_mem.mpr ⟨rn,by omega⟩)
    simp [rp,rq] at mem

/-- Independent positive prime-power levels for this unordered pair. -/
private theorem pair_levels {n p q J : ℕ} (pos : 0<n) (hp : p.Prime) (hq : q.Prime)
    (ps : p%4=1) (qs : q%4=1) (ne : p≠q) (vp : n.factorization p≤J) (vq : n.factorization q≤J) :
    (∑ i∈Icc 1 J, ∑ j∈Icc 1 J, powerTerm n (p^i*q^j) 1) = localPair n p q := by
  let b := fun (e i : ℕ) => if i≤e ∧ (e-i)%2=0 then 1 else 0
  let clean := oddKernel n ⊆ {p,q}
  have eq (i j : ℕ) :
      powerTerm n (p^i*q^j) 1 = b (n.factorization p) i * b (n.factorization q) j *
        (if clean then 1 else 0) := by
    have cop := (((Nat.coprime_primes hp hq).mpr ne).pow_left i).pow_right j
    have div : p^i*q^j∣n ↔ i≤n.factorization p ∧ j≤n.factorization q := by
      rw [←hp.pow_dvd_iff_le_factorization pos.ne',←hq.pow_dvd_iff_le_factorization pos.ne']
      exact ⟨fun h => ⟨(dvd_mul_right ..).trans h,(dvd_mul_left ..).trans h⟩,
        fun ⟨h,k⟩ => cop.mul_dvd_of_dvd_of_dvd h k⟩
    have criterion : p^i*q^j∣n ∧ oddKernel (n/(p^i*q^j))=∅ ↔
        (i≤n.factorization p ∧ (n.factorization p-i)%2=0) ∧
        (j≤n.factorization q ∧ (n.factorization q-j)%2=0) ∧ clean := by
      constructor
      · rintro ⟨d,k⟩
        obtain ⟨c,e,f⟩ := (quotient_kernel hp hq (by omega) (by omega) ne d).mp k
        exact ⟨⟨(div.mp d).1,e⟩,⟨(div.mp d).2,f⟩,c⟩
      · rintro ⟨⟨di,e⟩,⟨dj,f⟩,c⟩
        have d := div.mpr ⟨di,dj⟩
        exact ⟨d,(quotient_kernel hp hq (by omega) (by omega) ne d).mpr ⟨c,e,f⟩⟩
    simp only [powerTerm,pow_one,criterion,b]
    by_cases a : i≤n.factorization p ∧ (n.factorization p-i)%2=0 <;>
      by_cases b : j≤n.factorization q ∧ (n.factorization q-j)%2=0 <;>
      by_cases c : clean <;> simp [a,b,c]
  simp_rw [eq,←sum_mul,←mul_sum]
  rw [localPair,pair_gates,coefficient,coefficient,if_pos ps,if_pos qs]
  change (∑ i∈Icc 1 J, b _ i * (∑ j∈Icc 1 J,b _ j)) * _ = _
  rw [←sum_mul]
  simp only [b,PrimeFactors.WedgeParitySupport.exponent_count vp,PrimeFactors.WedgeParitySupport.exponent_count vq,clean]


private theorem coefficient_mem {n D p : ℕ} (pos : 0<n) (within : n≤D)
    (nz : coefficient p (n.factorization p)≠0) :
    p∈n.primeFactors ∧ p∈splitPrimes D := by
  have split : p%4=1 := by
    by_contra h
    exact nz (by simp [coefficient,h])
  have divisor : p∈n.primeFactors := by
    by_contra h
    exact nz (by simp [PrimeFactors.WedgeParitySupport.outside_value h,coefficient,split])
  obtain ⟨hp,d,_⟩ := Nat.mem_primeFactors.mp divisor
  exact ⟨divisor,mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hp.pos,(Nat.le_of_dvd pos d).trans within⟩,hp,split⟩⟩

/-- Exact local expansion at a positive boundary, using the same public
prime-base and exponent ranges for every n up to D. -/
theorem shell_as_pair_powers {n D : ℕ} (pos : 0<n) (within : n≤D) :
    pairSupport n = ∑ z∈increasingPairs (splitPrimes D),
      ∑ i∈Icc 1 (Nat.log 2 D), ∑ j∈Icc 1 (Nat.log 2 D), powerTerm n (z.1^i*z.2^j) 1 := by
  let A := increasingPairs n.primeFactors
  let B := increasingPairs (splitPrimes D)
  let f := fun z : ℕ×ℕ => localPair n z.1 z.2
  have active (z : ℕ×ℕ) (mem : z ∈ A∪B) (nz : f z≠0) : z∈A ∧ z∈B := by
    obtain ⟨p,q⟩ := z
    have n1 : coefficient p (n.factorization p)≠0 := fun h => nz (by simp [f,localPair,h])
    have n2 : coefficient q (n.factorization q)≠0 := fun h => nz (by simp [f,localPair,h])
    obtain ⟨a,b⟩ := coefficient_mem pos within n1
    obtain ⟨c,d⟩ := coefficient_mem pos within n2
    have lt : p<q := (mem_union.mp mem).elim (fun h => (mem_increasing.mp h).2.2)
      (fun h => (mem_increasing.mp h).2.2)
    exact ⟨mem_increasing.mpr ⟨a,c,lt⟩,mem_increasing.mpr ⟨b,d,lt⟩⟩
  have shift : (∑ z∈A,f z) = ∑ z∈B,f z := calc
    _ = ∑ z∈A∪B,f z := sum_subset subset_union_left (fun z hz out =>
      by by_contra ne; exact out (active z hz ne).1)
    _ = _ := (sum_subset subset_union_right (fun z hz out =>
      by by_contra ne; exact out (active z hz ne).2)).symm
  rw [raw_pairs,shift]
  apply sum_congr rfl
  rintro ⟨p,q⟩ mem
  obtain ⟨pm,qm,lt⟩ := mem_increasing.mp mem
  obtain ⟨_,hp,sp⟩ := mem_filter.mp pm
  obtain ⟨_,hq,sq⟩ := mem_filter.mp qm
  have cap (r : ℕ) (prime : r.Prime) : n.factorization r ≤ Nat.log 2 D := by
    apply Nat.le_log_of_pow_le (by decide)
    exact (Nat.pow_le_pow_left prime.two_le _).trans
      ((Nat.le_of_dvd pos (prime.pow_dvd_iff_le_factorization pos.ne' |>.mpr le_rfl)).trans within)
  exact (pair_levels pos hp hq sp sq lt.ne (cap p hp) (cap q hq)).symm

/-- Exact first-order integer prefix. -/
noncomputable def firstPrefix (D : ℕ) : ℕ :=
  ∑ p∈splitPrimes D, ∑ i∈Icc 1 (Nat.log 2 D),
    ((D/p^i).sqrt+((D/p^i)/2).sqrt)

/-- The two-prime prefix counts square and twice-square cofactors at
each scaled cutoff. The strict base order removes double counting. -/
noncomputable def pairPrefix (D : ℕ) : ℕ :=
  ∑ z∈increasingPairs (splitPrimes D), ∑ i∈Icc 1 (Nat.log 2 D),
    ∑ j∈Icc 1 (Nat.log 2 D),
      ((D/(z.1^i*z.2^j)).sqrt+((D/(z.1^i*z.2^j))/2).sqrt)

theorem first_exact (D : ℕ) : (∑ n∈Icc 1 D,shellSupport n) = firstPrefix D := by
  rw [firstPrefix,sum_congr rfl (fun n hn => shell_as_powers (mem_Icc.mp hn).1 (mem_Icc.mp hn).2),sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact PrimeFactors.WedgeParitySupport.prefix_per_power p i D

theorem pair_exact (D : ℕ) : (∑ n∈Icc 1 D,pairSupport n) = pairPrefix D := by
  rw [pairPrefix,sum_congr rfl (fun n hn => shell_as_pair_powers (mem_Icc.mp hn).1 (mem_Icc.mp hn).2),
    sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simpa only [PrimeFactors.WedgeParitySupport.axisPrefix,pow_one] using
    PrimeFactors.WedgeParitySupport.prefix_per_power (z.1^i*z.2^j) 1 D

/-- The full integer gap is a nonnegative multiple of four. Its quotient is
the contribution from subsets of at least three distinct split primes. -/
theorem exact_remainder (jacobi : JacobiTwoSquares) (D : ℕ) :
    ∃ t : ℕ, (wedge D).card = firstPrefix D + 2*pairPrefix D + 4*t := by
  rw [←first_exact,←pair_exact]
  exact prefix_layers jacobi D

/-- Two bits of the wedge count from the single-prime and two-prime prefixes. -/
theorem wedge_mod_four (jacobi : JacobiTwoSquares) (D : ℕ) :
    (wedge D).card ≡ firstPrefix D+2*pairPrefix D [MOD 4] := by
  obtain ⟨t,eq⟩ := exact_remainder jacobi D
  unfold Nat.ModEq
  omega

end PrimeFactors.WedgePairPowerPrefix
