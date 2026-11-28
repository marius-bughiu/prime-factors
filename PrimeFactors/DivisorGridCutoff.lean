import PrimeFactors.DivisorGridControls

/-!
# Removing all small-coordinate contributions to a Fourier bin

A single modular congruence per folded row accounts for both orientations of
every proper factor pair whose smaller coordinate is at most the cutoff. At a
product of primes larger than the cutoff, the coefficient of the target degree
is preserved. Other degrees in the bin can still contribute to the mean.
-/

namespace PrimeFactors.DivisorGridCutoff

open Finset DivisorAliasInterval DivisorGridControls

/-- Row indices for the correction at degree bound D. -/
noncomputable def rows (D L : ℕ) := Icc 2 (min D.sqrt L)

/-- The ordered factor pairs removed from the bin. -/
noncomputable def small (N m M s L : ℕ) :=
  (keptPairs N m M s).filter fun x => min x.1 x.2≤L

/-- Total removed weight in the ordered-pair representation. -/
noncomputable def bulk (N m M s L : ℕ) := ∑ x∈small N m M s L,x.1

private theorem mem_small {N m M s L : ℕ} {x : ℕ×ℕ} :
    x∈small N m M s L ↔ (2≤x.1 ∧ 2≤x.2 ∧ x.1*x.2≤m*N) ∧
      M∣x.1*x.2+s ∧ min x.1 x.2≤L := by
  simp only [small,keptPairs,mem_filter,DivisorFourierSupport.mem_support,and_assoc]

/-- Subtracting the bulk sum leaves exactly the pairs with both coordinates above L. -/
theorem remaining_mean {N m M s L : ℕ} (mp : 0<M) {ω : ℂ} (root : IsPrimitiveRoot ω M) :
    (∑ j∈range M,(ω^j)^s*gridPolynomial N m (ω^j))/M-(bulk N m M s L:ℂ) =
      ∑ x∈(keptPairs N m M s).filter (fun x => L<min x.1 x.2),(x.1:ℂ) := by
  rw [exact_pairs mp root,bulk,Nat.cast_sum,sub_eq_iff_eq_add]
  have cut := (keptPairs N m M s).sum_filter_add_sum_filter_not
    (fun x => min x.1 x.2≤L) (fun x => (x.1:ℂ))
  simpa only [small,not_le,add_comm] using cut.symm

/-- At most L−1 folded rows, even when the degree bound ends earlier. -/
theorem row_count (D L : ℕ) : (rows D L).card≤L-1 := by
  rw [rows,Nat.card_Icc]
  omega

private noncomputable def upperRow (D M s a : ℕ) :=
  ((range (D/a-a)).filter fun t => M∣a*(a+1+t)+s).image (fun t => (a,a+1+t))

private theorem mem_upperRow {D M s a : ℕ} {x : ℕ×ℕ} :
    x∈upperRow D M s a ↔ x.1=a ∧ a<x.2 ∧ x.2≤D/a ∧ M∣a*x.2+s := by
  constructor
  · intro h
    obtain ⟨t,tm,rfl⟩ := mem_image.mp h
    obtain ⟨low,gate⟩ := mem_filter.mp tm
    have bound := mem_range.mp low
    exact ⟨rfl,by dsimp; omega,by dsimp; omega,gate⟩
  · rcases x with ⟨u,v⟩
    rintro ⟨rfl,lt,hi,gate⟩
    have eq : u+1+(v-(u+1))=v := by omega
    exact mem_image.mpr ⟨v-(u+1),mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [eq]; exact gate⟩,
      Prod.ext rfl eq⟩

/-- Direct row total, including its diagonal once. -/
noncomputable def row (D M s a : ℕ) :=
  (if M∣a*a+s then a else 0) +
  ∑ t∈range (D/a-a), if M∣a*(a+1+t)+s then a+(a+1+t) else 0

/-- The bulk correction is the sum of the specified folded rows. This equality
includes both orientations of off-diagonal pairs and only one diagonal weight. -/
theorem bulk_rows (N m M s L : ℕ) : bulk N m M s L = ∑ a∈rows (m*N) L, row (m*N) M s a := by
  let D := m*N
  let R := rows D L
  let A := small N m M s L
  have sym (x : ℕ×ℕ) (xm : x∈A) : x.swap∈A := by
    obtain ⟨⟨a,b,hi⟩,gate,cut⟩ := mem_small.mp xm
    exact mem_small.mpr ⟨⟨b,a,by simpa only [Prod.fst_swap,Prod.snd_swap,mul_comm x.2 x.1] using hi⟩,
      by simpa only [Prod.fst_swap,Prod.snd_swap,mul_comm x.2 x.1] using gate,
      by simpa only [Prod.fst_swap,Prod.snd_swap,min_comm x.2 x.1] using cut⟩
  have folded := DivisorFourierBlocks.fold A sym (fun _ => (1:ℕ))
  simp only [Nat.cast_id,mul_one] at folded
  have diagonal : A.filter (fun p => p.1=p.2) =
      (R.filter fun a => M∣a*a+s).image (fun a => (a,a)) := by
    ext ⟨a,b⟩
    constructor
    · intro h
      obtain ⟨hm,eq⟩ := mem_filter.mp h
      change a=b at eq; subst b
      obtain ⟨⟨ap,_,hi⟩,gate,cut⟩ := mem_small.mp hm
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_Icc.mpr ⟨ap,
        le_min (Nat.le_sqrt.mpr hi) (by simpa using cut)⟩,gate⟩,rfl⟩
    · intro h
      obtain ⟨t,tm,eq⟩ := mem_image.mp h
      cases eq
      obtain ⟨rm,gate⟩ := mem_filter.mp tm
      obtain ⟨ap,ul⟩ := mem_Icc.mp rm
      exact mem_filter.mpr ⟨mem_small.mpr ⟨⟨ap,ap,Nat.le_sqrt.mp (le_min_iff.mp ul).1⟩,
        gate,by simpa using (le_min_iff.mp ul).2⟩,rfl⟩
  have upper : A.filter (fun p => p.1<p.2)=R.biUnion (upperRow D M s) := by
    ext x
    constructor
    · intro h
      obtain ⟨hm,lt⟩ := mem_filter.mp h
      obtain ⟨⟨a,_,hi⟩,gate,cut⟩ := mem_small.mp hm
      rw [min_eq_left lt.le] at cut
      exact mem_biUnion.mpr ⟨x.1,mem_Icc.mpr ⟨a,le_min
        (Nat.le_sqrt.mpr ((Nat.mul_le_mul_left _ lt.le).trans hi)) cut⟩,
        mem_upperRow.mpr ⟨rfl,lt,(Nat.le_div_iff_mul_le (by omega)).mpr (Nat.mul_comm .. ▸ hi),gate⟩⟩
    · intro h
      obtain ⟨a,am,xm⟩ := mem_biUnion.mp h
      obtain ⟨rfl,lt,hi,gate⟩ := mem_upperRow.mp xm
      obtain ⟨ap,cut⟩ := mem_Icc.mp am
      exact mem_filter.mpr ⟨mem_small.mpr ⟨⟨ap,by omega,
        Nat.mul_comm .. ▸ (Nat.le_div_iff_mul_le (by omega)).mp hi⟩,gate,
        (min_le_left ..).trans (le_min_iff.mp cut).2⟩,lt⟩
  change (∑ x∈A,x.1) = ∑ a∈R,row D M s a
  rw [folded,diagonal,upper,sum_image (by intro _ _ _ _ eq; exact congrArg Prod.fst eq),sum_filter,
    sum_biUnion]
  · rw [←sum_add_distrib]
    apply sum_congr rfl
    intro a _
    dsimp only [row,Prod.fst]
    rw [upperRow,sum_image (by intro _ _ _ _ eq; exact Nat.add_left_cancel (congrArg Prod.snd eq)),sum_filter]
  · intro a _ b _ ne
    apply disjoint_left.mpr
    intro x ax bx
    exact ne ((mem_upperRow.mp ax).1.symm.trans (mem_upperRow.mp bx).1)

/-- An extended-Euclidean representative for the row congruence. It is reduced
once more modulo M/gcd(a,M) in the row formula below. -/
noncomputable def seed (a b M s : ℕ) : ℕ :=
  ((-((s/a.gcd M:ℕ):ℤ)*a.gcdA M-b)%(M:ℤ)).toNat

private theorem period_pos (a : ℕ) {M : ℕ} (mp : 0<M) : 0<M/a.gcd M :=
  Nat.div_pos (Nat.le_of_dvd mp (Nat.gcd_dvd_right a M)) (Nat.gcd_pos_of_pos_right _ mp)

private theorem seed_hit {a b M s : ℕ} (mp : 0<M) (yes : a.gcd M∣s) :
    M∣a*(b+seed a b M s)+s := by
  let f : ℤ := ((s/a.gcd M:ℕ):ℤ)
  let w : ℤ := -f*a.gcdA M-b
  have pos : 0<(M:ℤ) := by exact_mod_cast mp
  have ce : (seed a b M s:ℤ) ≡ w [ZMOD M] := by
    change (((w%M).toNat:ℕ):ℤ)%M=w%M
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne'),Int.emod_emod]
  have prod : f*(a.gcd M:ℤ)=(s:ℤ) := by dsimp only [f]; exact_mod_cast Nat.div_mul_cancel yes
  have base := (Int.gcd_a_modEq a M).mul_right (-f)
  have r : (a:ℤ)*((b:ℤ)+seed a b M s)+s ≡ 0 [ZMOD M] := calc
    _ ≡ (a:ℤ)*(b+w)+s [ZMOD M] := ((ce.add_left (b:ℤ)).mul_left (a:ℤ)).add_right s
    _ = ((a:ℤ)*a.gcdA M)*(-f)+s := by dsimp [w]; ring
    _ ≡ (a.gcd M:ℤ)*(-f)+s [ZMOD M] := base.add_right s
    _ = 0 := by linarith [prod]
  exact_mod_cast Int.modEq_zero_iff_dvd.mp r

/-- The least nonnegative starting position for the modular progression. -/
noncomputable def start (a b M s : ℕ) := seed a b M s%(M/a.gcd M)

theorem start_spec {a b M s : ℕ} (mp : 0<M) (yes : a.gcd M∣s) :
    start a b M s<M/a.gcd M ∧ M∣a*(b+start a b M s)+s := by
  let r := M/a.gcd M
  let h := seed a b M s
  have rp : 0<r := period_pos a mp
  refine ⟨Nat.mod_lt _ rp,?_⟩
  have step := DivisorFourierBlocks.residue a (b+h%r) (h/r) M r s (DivisorFourierBlocks.period_dvd ..)
  have decomp : h%r+(h/r)*r=h := by simpa only [Nat.mul_comm (h/r)] using Nat.mod_add_div h r
  rw [Nat.add_assoc,decomp] at step
  exact Nat.dvd_iff_mod_eq_zero.mpr (step.symm.trans (Nat.dvd_iff_mod_eq_zero.mp (seed_hit mp yes)))

/-- Weight of the one off-diagonal progression. A failed gcd test or an empty
intersection with the row's finite interval gives zero. -/
noncomputable def progression (a b n M s : ℕ) : ℕ :=
  let r := M/a.gcd M
  let u := start a b M s
  let k := DivisorFourierBlocks.count n r u
  if a.gcd M∣s ∧ u<n then k*(a+b+u)+r*(k*(k-1)/2) else 0

theorem progression_sum (a b n M s : ℕ) (mp : 0<M) :
    (∑ t∈range n, if M∣a*(b+t)+s then a+b+t else 0) = progression a b n M s := by
  let r := M/a.gcd M
  let u := start a b M s
  let weight (v : ℕ) := DivisorFourierBlocks.count n r v*(a+b+v)+
    r*(DivisorFourierBlocks.count n r v*(DivisorFourierBlocks.count n r v-1)/2)
  let J := (range (min r n)).filter (fun v => M∣a*(b+v)+s)
  have cast := (projected_row a b n M s mp).1
  have nat : (∑ t∈range n, if M∣a*(b+t)+s then a+b+t else 0) = ∑ v∈J,weight v := by
    apply Nat.cast_injective (R:=ℝ)
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
    simpa only [Nat.cast_ite,Nat.cast_zero,Nat.cast_sum,J,r,weight] using cast
  rw [nat]
  change _=if a.gcd M∣s ∧ u<n then weight u else 0
  have each {v : ℕ} (vm : v∈J) : a.gcd M∣s ∧ u<n ∧ u=v := by
    obtain ⟨rm,hit⟩ := mem_filter.mp vm
    obtain ⟨vr,vn⟩ := lt_min_iff.mp (mem_range.mp rm)
    have good : a.gcd M∣s :=
      (Nat.dvd_add_right ((Nat.gcd_dvd_left a M).trans (dvd_mul_right a (b+v)))).mp
        ((Nat.gcd_dvd_right a M).trans hit)
    obtain ⟨ur,uh⟩ := start_spec (b:=b) mp good
    have e : b+u ≡ b+v [MOD r] := DivisorFourierBlocks.same_class mp
      (Nat.dvd_iff_mod_eq_zero.mp uh) (Nat.dvd_iff_mod_eq_zero.mp hit)
    have ee : u%r=v%r := e.add_left_cancel' b
    have eq : u=v := (Nat.mod_eq_of_lt ur).symm.trans (ee.trans (Nat.mod_eq_of_lt vr))
    exact ⟨good,eq ▸ vn,eq⟩
  split_ifs with h
  · have ⟨ur,hit⟩ := start_spec (b:=b) mp h.1
    have mem : u∈J := mem_filter.mpr ⟨mem_range.mpr (lt_min ur h.2),hit⟩
    exact sum_eq_single u (fun v vm ne => (ne (each vm).2.2.symm).elim) (fun no => (no mem).elim)
  · exact sum_eq_zero (fun v vm => (h ⟨(each vm).1,(each vm).2.1⟩).elim)

/-- Direct bulk correction using one gcd divisibility test per row, an
extended-Euclidean representative when needed, and a triangular weight.
The diagonal is checked separately in each of the same rows. -/
theorem bulk_progressions (N m M s L : ℕ) (mp : 0<M) :
    bulk N m M s L = ∑ a∈rows (m*N) L,
      ((if M∣a*a+s then a else 0)+progression a (a+1) (m*N/a-a) M s) := by
  rw [bulk_rows]
  apply sum_congr rfl
  intro a _
  rw [row,←progression_sum _ _ _ _ _ mp]
  simp only [Nat.add_assoc]

/-- A proper divisor of p*q is at least its smaller prime p. -/
theorem lower_factor {p q d : ℕ} (hp : p.Prime) (hq : q.Prime) (order : p≤q)
    (dp : 2≤d) (dvd : d∣p*q) : p≤d := by
  obtain ⟨t,prime,td⟩ := Nat.exists_prime_and_dvd (by omega : d≠1)
  have small := Nat.le_of_dvd (by omega) td
  rcases prime.dvd_mul.mp (td.trans dvd) with pp | qq
  · have eq := (hp.eq_one_or_self_of_dvd t pp).resolve_left prime.ne_one
    omega
  · have eq := (hq.eq_one_or_self_of_dvd t qq).resolve_left prime.ne_one
    omega

/-- At the target degree, every proper factor pair survives a cutoff below p. -/
theorem target_survives {p q L : ℕ} (hp : p.Prime) (hq : q.Prime) (order : p≤q) (low : L<p) :
    (DivisorFourierSupport.pairs (p*q)).filter (fun x => L<min x.1 x.2) =
      DivisorFourierSupport.pairs (p*q) := by
  apply filter_eq_self.mpr
  intro x xm
  have size : 2≤p*q := hp.two_le.trans (Nat.le_mul_of_pos_right _ hq.pos)
  obtain ⟨xp,yp,prod⟩ := (DivisorFourierSupport.mem_pairs size).mp xm
  exact lt_min (low.trans_le (lower_factor hp hq order xp (prod ▸ dvd_mul_right ..)))
    (low.trans_le (lower_factor hp hq order yp (prod ▸ dvd_mul_left ..)))

/-- The surviving coefficient at the target degree is the full sum of the two
distinct primes, irrespective of other degrees in its bin. -/
theorem target_sum {p q L : ℕ} (hp : p.Prime) (hq : q.Prime) (order : p<q) (low : L<p) :
    (∑ x∈(DivisorFourierSupport.pairs (p*q)).filter (fun x => L<min x.1 x.2),x.1) = p+q := by
  rw [target_survives hp hq order.le low]
  have size : 2≤p*q := hp.two_le.trans (Nat.le_mul_of_pos_right _ hq.pos)
  have first := DivisorFourierSupport.coeff_pairs size
  have second := coeff_semiprime hp hq order.ne
  omega

/-- The 22-point grid at 35. Two rows are visited. Row 2 fails the gcd
test, and row 3 contributes the two partners 19 and 41 in one progression. -/
theorem control35 : rows 140 3={2,3} ∧
    ¬Nat.gcd 2 22∣9 ∧ start 3 4 22 9=15 ∧
    DivisorFourierBlocks.count (140/3-3) 22 15=2 ∧
    bulk 35 4 22 9 3=66 ∧ (∑ n∈bin 35 4 22 9,coeff n)=78 := by
  refine ⟨by decide +kernel,by decide,?_,by decide,?_,by decide +kernel⟩
  · obtain ⟨ul,hit⟩ := start_spec (a:=3) (b:=4) (M:=22) (s:=9) (by decide) (by decide)
    have both : 4+start 3 4 22 9 ≡ 4+15 [MOD 22] := DivisorFourierBlocks.same_class
      (by decide : 0<22) (Nat.dvd_iff_mod_eq_zero.mp hit) (by decide : (3*(4+15)+9)%22=0)
    have eq : start 3 4 22 9%22=15%22 := both.add_left_cancel' 4
    exact (Nat.mod_eq_of_lt ul).symm.trans eq
  · rw [bulk_rows]
    decide +kernel

/-- The exact mean of this grid is 78. Its two-row correction leaves 12. -/
theorem control35_mean {ω : ℂ} (root : IsPrimitiveRoot ω 22) :
    (∑ j∈range 22,(ω^j)^9*gridPolynomial 35 4 (ω^j))/22-(bulk 35 4 22 9 3:ℂ)=12 := by
  have mean := exact_bin (N:=35) (m:=4) (s:=9) (by decide) root
  norm_num only [Nat.cast_ofNat] at mean
  rw [mean,←Int.cast_sum,control35.2.2.2.2.2,control35.2.2.2.2.1]
  norm_num

/-- Width alone can leave a second prime product. In the phase bin of
527=17·31 modulo 140, 667=23·29 also survives. The products have ten bits,
all four primes have five bits, and the two sums differ. -/
theorem balanced_alias :
    (17,31)∈(keptPairs 527 4 140 33).filter (fun x => 16<min x.1 x.2) ∧
    (23,29)∈(keptPairs 527 4 140 33).filter (fun x => 16<min x.1 x.2) ∧
    17*31=527 ∧ 23*29=667 ∧ 667≠527 ∧ 17+31=48 ∧ 23+29=52 ∧
    (∀ t∈({17,31,23,29}:Finset ℕ),t.Prime ∧ 2^4≤t ∧ t<2^5) ∧
    (∀ t∈({527,667}:Finset ℕ),2^9≤t ∧ t<2^10) := by
  simp only [mem_filter,keptPairs,DivisorFourierSupport.mem_support]
  decide +kernel

end PrimeFactors.DivisorGridCutoff
