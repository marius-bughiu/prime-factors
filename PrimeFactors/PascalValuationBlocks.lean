import PrimeFactors.PascalPeakWitness

/-! A complete prime-valuation histogram in Pascal row pq−1 repeats each
valuation in the shorter row q−1 exactly p times. -/
namespace PrimeFactors.PascalValuationBlocks

open Finset
open private valuation_choose_factorials from PrimeFactors.PascalProjection

/-- Removing the free lowest digit preserves the exact valuation at every column. -/
theorem valuation {p q k : ℕ} (hp : p.Prime) (hq : 0<q) (valid : k<p*q) :
    padicValNat p ((p*q-1).choose k) = padicValNat p ((q-1).choose (k/p)) := by
  letI : Fact p.Prime := ⟨hp⟩
  have ps := hp.pos
  have big := Nat.le_mul_of_pos_right p hq
  have low : k%p<p := Nat.mod_lt _ ps
  have div : k/p<q := (Nat.div_lt_iff_lt_mul ps).mpr (by simpa [Nat.mul_comm] using valid)
  have cut : p*q-1=(p-1)+p*(q-1) := by rw [Nat.mul_sub,Nat.mul_one];omega
  have row : (p*q-1)/p=q-1 := by
    rw [cut,Nat.add_mul_div_left _ _ ps,Nat.div_eq_of_lt (by omega),zero_add]
  have rem : p*q-1-k=(p-1-k%p)+p*(q-1-k/p) := by
    have parts := Nat.mod_add_div k p
    have hi := Nat.mul_le_mul_left p (show k/p≤q-1 by omega)
    rw [Nat.mul_sub]
    omega
  have complement : (p*q-1-k)/p=q-1-k/p := by
    rw [rem,Nat.add_mul_div_left _ _ ps,Nat.div_eq_of_lt (by omega),zero_add]
  have fac (v : ℕ) : padicValNat p v.factorial = padicValNat p (v/p).factorial + v/p :=
    (padicValNat_mul_div_factorial _).symm.trans (padicValNat_factorial_mul _)
  have down := valuation_choose_factorials (ell:=p) (show k/p≤q-1 by omega)
  have up := valuation_choose_factorials (ell:=p) (show k≤p*q-1 by omega)
  rw [fac k,fac (p*q-1-k),fac (p*q-1),complement,row] at up
  omega

/-- Every admissible quotient in the range [0,p*q) has exactly p possible remainders. -/
private theorem repeated {p q : ℕ} (pos : 0<p) (P : ℕ → Prop) [DecidablePred P] :
    ((range (p*q)).filter (fun k => P (k/p))).card = ((range q).filter P).card*p := by
  conv_rhs => rw [← card_range p,←card_product]
  apply card_bij (fun k _ => (k/p,k%p))
  · intro k hk
    obtain ⟨bound,ok⟩ := mem_filter.mp hk
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul pos).mpr
      (by simpa only [Nat.mul_comm] using mem_range.mp bound)),ok⟩,mem_range.mpr (Nat.mod_lt _ pos)⟩
  · intro a _ b _ eq
    have h₁ := congrArg Prod.fst eq
    have h₂ := congrArg Prod.snd eq
    change a/p=b/p at h₁
    change a%p=b%p at h₂
    simpa only [←h₁,←h₂,Nat.mod_add_div] using (Nat.mod_add_div b p)
  · rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    obtain ⟨bound,ok⟩ := mem_filter.mp hi
    have js := mem_range.mp hj
    have dy : (j+p*i)/p=i := by rw [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt js,zero_add]
    have my : (j+p*i)%p=j := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt js]
    have bh := Nat.mul_le_mul_left p (show i+1≤q from mem_range.mp bound)
    rw [Nat.mul_add,Nat.mul_one] at bh
    exact ⟨j+p*i,mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [dy]; exact ok⟩,Prod.ext dy my⟩

/-- The selected valuations may consist of any set of histogram bins. -/
noncomputable def bins (n p : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (range n).filter (fun k => padicValNat p ((n-1).choose k)∈S)

theorem histogram {p q : ℕ} (hp : p.Prime) (hq : 0<q) (S : Finset ℕ) :
    (bins (p*q) p S).card=(bins q p S).card*p := by
  unfold bins
  rw [←repeated hp.pos (fun i => padicValNat p ((q-1).choose i)∈S)]
  congr 1
  apply filter_congr
  intro k hk
  rw [valuation hp hq (mem_range.mp hk)]

/-- Knowing the size of any nonempty proper group of bins determines p by gcd. -/
theorem histogram_gcd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (S : Finset ℕ)
    (some : 0<(bins (p*q) p S).card) (proper : (bins (p*q) p S).card<p*q) :
    (bins (p*q) p S).card.gcd (p*q)=p := by
  rw [histogram hp hq.pos] at some proper ⊢
  rw [Nat.mul_comm p q] at proper ⊢
  have lt := Nat.lt_of_mul_lt_mul_right proper
  have pos : 0<(bins q p S).card := Nat.pos_of_mul_pos_right some
  have unit := (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos lt)).symm
  rw [Nat.gcd_mul_right,unit.gcd_eq_one]
  simp


private theorem lucas_digit {p q i a r : ℕ} (hp : p.Prime) (rep : q=p*a+r)
    (rs : 0<r) (rp : r<p) (upper : ¬p∣a.choose (i/p)) :
    p∣(q-1).choose i ↔ r ≤ (i % p) := by
  letI : Fact p.Prime := ⟨hp⟩
  have qr : q-1=(r-1)+p*a := by omega
  have high : (q-1)/p=a := by
    rw [qr,Nat.add_mul_div_left _ _ hp.pos,Nat.div_eq_of_lt (by omega),zero_add]
  have low : (q-1)%p=r-1 := by rw [qr,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have lc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=q-1) (k:=i) (p:=p)
  rw [low,high] at lc
  rw [lc.dvd_iff (dvd_refl _),hp.dvd_mul,or_iff_left upper]
  by_cases hit : r ≤ (i % p)
  · rw [Nat.choose_eq_zero_of_lt (by omega : r-1 < (i % p))]
    exact iff_of_true (dvd_zero _) hit
  · exact iff_of_false (ShortPascalRow.prime_above_row hp (by omega) (by omega)) hit

/-- At every ratio the first nonunit lies at column p*r, where r is
the nonzero remainder of q modulo p. -/
theorem first {p q a r : ℕ} (hp : p.Prime) (lt : p<q) (rep : q=p*a+r)
    (rs : 0<r) (rp : r<p) :
    p*r<p*q ∧ p∣(p*q-1).choose (p*r) ∧ ∀ k<p*r, ¬p∣(p*q-1).choose k := by
  refine ⟨Nat.mul_lt_mul_of_pos_left (rp.trans lt) hp.pos,?_⟩
  have digit (k : ℕ) (short : k/p<p) :
      p∣(p*q-1).choose k ↔ r≤k/p := by
    rw [NodalPascalSpectrum.digit hp (by omega),
      lucas_digit hp rep rs rp (i:=k/p) (by
        rw [Nat.div_eq_of_lt short,Nat.choose_zero_right];exact hp.not_dvd_one),
      Nat.mod_eq_of_lt short]
  constructor
  · have eq : p*r/p=r := Nat.mul_div_cancel_left _ hp.pos
    exact (digit (p*r) (by rwa [eq])).mpr (by omega)
  · intro k hk
    have d : k/p<r := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa only [Nat.mul_comm] using hk)
    exact (digit _ (d.trans rp)).not.mpr (by omega)

/-- A column can be classified as a unit just with respect to the public product. -/
noncomputable def units (n : ℕ) : Finset ℕ :=
  (range n).filter (fun k => ((n-1).choose k).Coprime n)

private theorem units_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) :
    units (p*q)=bins (p*q) p {0} := by
  letI : Fact p.Prime := ⟨hp⟩
  unfold units bins
  apply filter_congr
  intro k hk
  have valid := mem_range.mp hk
  have miss := NodalPascalSpectrum.larger_misses hq hp.pos lt valid
  have qp := (hq.coprime_iff_not_dvd.mpr miss).symm
  simp only [Nat.coprime_mul_iff_right,mem_singleton]
  constructor
  · intro cp
    exact padicValNat.eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp cp.1.symm)
  · intro zero
    refine ⟨?_,qp⟩
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro cut
    have := one_le_padicValNat_of_dvd (Nat.choose_pos (show k≤p*q-1 by omega)) cut
    omega

/-- A supplied unit count gives the smaller prime for any distinct primes,
including pairs without a factor-ratio promise. -/
theorem unit_count_gcd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) :
    (units (p*q)).card.gcd (p*q)=p := by
  have npos := Nat.mul_pos hp.pos hq.pos
  have nonempty : 0<(units (p*q)).card := card_pos.mpr
    ⟨0,mem_filter.mpr ⟨mem_range.mpr npos,by simp⟩⟩
  have rs : 0<q%p := Nat.pos_of_ne_zero (fun e =>
    ((Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero e)).not_lt lt)
  have rp := Nat.mod_lt q hp.pos
  have rep : q=p*(q/p)+q%p := by rw [Nat.add_comm,Nat.mod_add_div]
  have hit := (first hp lt rep rs rp).2.1
  have valid := Nat.mul_lt_mul_of_pos_left (rp.trans lt) hp.pos
  have no : ¬((p*q-1).choose (p*(q%p))).Coprime (p*q) := by
    intro unit
    exact hp.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mp unit).1.symm hit
  have proper : (units (p*q)).card<p*q := by
    simpa only [card_range] using
      card_lt_card (filter_ssubset.mpr ⟨p*(q%p),mem_range.mpr valid,no⟩)
  rw [units_eq hp hq lt] at nonempty proper ⊢
  exact histogram_gcd hp hq _ nonempty proper

/-- For q<p², the quotient falls in a row below p. The hits are exactly
the upper p−r residues in every complete p-digit block. -/
theorem stripes {p q a r k : ℕ} (hp : p.Prime) (rep : q=p*a+r)
    (rs : 0<r) (rp : r<p) (ap : a<p) (valid : k<p*q) :
    p∣(p*q-1).choose k ↔ r≤(k/p)%p := by
  have ps := hp.pos
  have short : k/p<q := (Nat.div_lt_iff_lt_mul ps).mpr (by simpa only [Nat.mul_comm] using valid)
  have cut : q<p*(a+1) := by rw [Nat.mul_add,Nat.mul_one];omega
  have high : k/p/p<a+1 := (Nat.div_lt_iff_lt_mul ps).mpr (by
    simpa only [Nat.mul_comm] using short.trans cut)
  rw [NodalPascalSpectrum.digit hp (by omega)]
  exact lucas_digit (i:=k/p) hp rep rs rp (ShortPascalRow.prime_above_row hp ap (by omega))

private theorem stripe_count {p q a r : ℕ} (rep : q=p*a+r) (rp : r<p) :
    ((range q).filter (fun i => r ≤ (i % p))).card = a*(p-r) := by
  let T := (range a) ×ˢ (Ico r p)
  have size : T.card = a*(p-r) := by simp [T]
  rw [←size]
  have ps : 0<p := by omega
  apply card_bij (fun i _ => (i/p,i % p))
  · intro i hi
    obtain ⟨bound,ok⟩ := mem_filter.mp hi
    have parts := Nat.mod_add_div i p
    have small := mem_range.mp bound
    have ai : i/p<a := by
      by_contra! h
      have := Nat.mul_le_mul_left p h
      omega
    exact mem_product.mpr ⟨mem_range.mpr ai,mem_Ico.mpr ⟨ok,Nat.mod_lt _ ps⟩⟩
  · intro i _ j _ eq
    have hi := congrArg Prod.fst eq
    have hj := congrArg Prod.snd eq
    change i/p=j/p at hi
    change i%p=j%p at hj
    simpa only [←hi,←hj,Nat.mod_add_div] using Nat.mod_add_div j p
  · rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    obtain ⟨jl,ju⟩ := mem_Ico.mp hj
    have bound := Nat.mul_le_mul_left p (show i+1≤a from mem_range.mp hi)
    rw [Nat.mul_add,Nat.mul_one] at bound
    have div : (j+p*i)/p=i := by rw [Nat.add_mul_div_left _ _ ps,Nat.div_eq_of_lt ju,zero_add]
    have rem : (j+p*i)%p=j := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ju]
    exact ⟨j+p*i,mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [rem]⟩,Prod.ext div rem⟩

/-- Count the nonunit columns from the a complete residue blocks. -/
theorem hit_count {p q a r : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (rep : q=p*a+r) (rs : 0<r) (rp : r<p) (ap : a<p) :
    (NodalPascalSpectrum.hits (p*q)).card=a*(p-r)*p := by
  have eq : NodalPascalSpectrum.hits (p*q)=
      (range (p*q)).filter (fun k => r≤(k/p)%p) := by
    apply filter_congr
    intro k hk
    have valid := mem_range.mp hk
    have qmiss := NodalPascalSpectrum.larger_misses hq hp.pos lt valid
    have cut := stripes hp rep rs rp ap valid
    by_cases h : r≤(k/p)%p
    · have value := NormBatchGCD.one_batch hq (cut.mpr h) qmiss
      exact iff_of_true (show 1<NodalPascalSpectrum.rowGCD _ k by rw [NodalPascalSpectrum.rowGCD,value];exact hp.one_lt) h
    · have miss := cut.not.mpr h
      have unit := Nat.coprime_mul_iff_right.mpr
        ⟨(hp.coprime_iff_not_dvd.mpr miss).symm,(hq.coprime_iff_not_dvd.mpr qmiss).symm⟩
      exact iff_of_false (show ¬1<NodalPascalSpectrum.rowGCD _ k by rw [NodalPascalSpectrum.rowGCD,unit.gcd_eq_one];omega) h
  rw [eq,repeated hp.pos (fun i => r ≤ (i % p)),stripe_count rep rp]

/-- Number of coprime entries strictly before the public endpoint L. -/
noncomputable def prefixUnits (n L : ℕ) :=
  ((range L).filter (fun k => ((n-1).choose k).Coprime n)).card

private theorem prefix_split {p s t : ℕ} (ps : 0<p) (short : t<p)
    (P : ℕ → Prop) [DecidablePred P] :
    ((range (p*s+t)).filter (fun k => P (k/p))).card =
      ((range s).filter P).card*p + if P s then t else 0 := by
  rw [card_filter,sum_range_add,←card_filter,repeated ps]
  congr 1
  calc
    _ = ∑ _j ∈ range t, (if P s then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro j hj
      have js := (mem_range.mp hj).trans short
      rw [Nat.add_comm (p*s),Nat.add_mul_div_left _ _ ps,Nat.div_eq_of_lt js,zero_add]
    _ = _ := by split_ifs <;> simp

private theorem prefix_mod {p L : ℕ} (ps : 0<p) (P : ℕ → Prop) [DecidablePred P] :
    let C := ((range L).filter (fun k => P (k/p))).card
    p∣C ∨ p∣L-C := by
  let s := L/p
  let t := L%p
  have rep : p*s+t=L := by dsimp [s,t];rw [Nat.add_comm,Nat.mod_add_div]
  have count := prefix_split (s:=s) (t:=t) ps (Nat.mod_lt _ ps) P
  rw [rep] at count
  dsimp only
  by_cases tail : P s
  · right
    rw [count,if_pos tail,←rep,Nat.add_sub_add_right,Nat.mul_comm p s,←Nat.sub_mul]
    exact dvd_mul_left _ _
  · left
    rw [count,if_neg tail,add_zero]
    exact dvd_mul_left _ _

private theorem gcd_multiple {p q C : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pos : 0<C) (short : C<p*q) (mult : p∣C) : C.gcd (p*q)=p := by
  obtain ⟨d,rfl⟩ := mult
  have ds := Nat.pos_of_mul_pos_left pos
  have low := (Nat.mul_lt_mul_left hp.pos).mp short
  have unit := (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ds low)).symm
  rw [Nat.gcd_mul_left,unit.gcd_eq_one,Nat.mul_one]

/-- At most one of the two label counts ends in a partial p-column block.
For any mixed prefix, at least one gcd returns p. -/
theorem mixed_prefix {p q L : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (valid : L≤p*q) (some : 0<prefixUnits (p*q) L) (mixed : prefixUnits (p*q) L<L) :
    (prefixUnits (p*q) L).gcd (p*q)=p ∨ (L-prefixUnits (p*q) L).gcd (p*q)=p := by
  let P := fun i => ¬p∣(q-1).choose i
  have eq : prefixUnits (p*q) L=((range L).filter (fun k => P (k/p))).card := by
    unfold prefixUnits
    congr 1
    apply filter_congr
    intro k hk
    have miss := NodalPascalSpectrum.larger_misses hq hp.pos lt ((mem_range.mp hk).trans_le valid)
    have digit := NodalPascalSpectrum.digit hp hq.pos k
    rw [Nat.coprime_mul_iff_right]
    change _ ↔ ¬p∣(q-1).choose (k/p)
    constructor
    · intro h
      exact digit.not.mp (hp.coprime_iff_not_dvd.mp h.1.symm)
    · intro h
      exact ⟨(hp.coprime_iff_not_dvd.mpr (digit.not.mpr h)).symm,(hq.coprime_iff_not_dvd.mpr miss).symm⟩
  have alt := prefix_mod (L:=L) hp.pos P
  rw [←eq] at alt
  rcases alt with a|b
  · exact Or.inl (gcd_multiple hp hq some (mixed.trans_le valid) a)
  · exact Or.inr (gcd_multiple hp hq (by omega) (by omega) b)

/-- The count first records a nonunit just after the index p*(q mod p). -/
theorem prefix_threshold {p q a r L : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (rep : q=p*a+r) (rs : 0<r) (rp : r<p) (valid : L≤p*q) :
    prefixUnits (p*q) L<L ↔ p*r<L := by
  obtain ⟨_,hit,earlier⟩ := first hp lt rep rs rp
  constructor
  · intro mixed
    by_contra! before
    have all : (range L).filter (fun k => ((p*q-1).choose k).Coprime (p*q))=range L := by
      apply filter_true_of_mem
      intro k hk
      have small := mem_range.mp hk
      exact Nat.coprime_mul_iff_right.mpr
        ⟨(hp.coprime_iff_not_dvd.mpr (earlier _ (by omega))).symm,
         (hq.coprime_iff_not_dvd.mpr (NodalPascalSpectrum.larger_misses hq hp.pos lt (small.trans_le valid))).symm⟩
    simp only [prefixUnits,all,card_range,lt_self_iff_false] at mixed
  · intro crossed
    have no : ¬((p*q-1).choose (p*r)).Coprime (p*q) := by
      intro both
      exact hp.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mp both).1.symm hit
    simpa only [card_range] using
      card_lt_card (filter_ssubset.mpr ⟨p*r,mem_range.mpr crossed,no⟩)

/-- The first half of the row includes both label types at every factor ratio. -/
theorem half_prefix {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) :
    let N := p*q
    let C := prefixUnits N (N/2)
    C.gcd N = p ∨ (N/2-C).gcd N = p := by
  have ps := hp.pos
  have two := hp.two_le
  have prod := Nat.mul_pos ps hq.pos
  have rs : 0<q%p := Nat.pos_of_ne_zero (fun e =>
    ((Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero e)).not_lt lt)
  have rp := Nat.mod_lt q ps
  have rep : q=p*(q/p)+q%p := by rw [Nat.add_comm,Nat.mod_add_div]
  have mr := Nat.le_mul_of_pos_right p (Nat.div_pos lt.le ps)
  have gap := Nat.mul_le_mul_left p (show 2*(q%p)+1≤q by omega)
  rw [Nat.mul_add,Nat.mul_one,show p*(2*(q%p))=2*(p*(q%p)) by ring] at gap
  have cut : p*(q%p)<p*q/2 := by omega
  have valid := Nat.div_le_self (p*q) 2
  have mixed := (prefix_threshold hp hq lt rep rs rp valid).mpr cut
  have pos : 0<prefixUnits (p*q) (p*q/2) := card_pos.mpr
    ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),by simp⟩⟩
  exact mixed_prefix hp hq lt valid pos mixed

end PrimeFactors.PascalValuationBlocks
