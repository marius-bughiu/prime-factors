import PrimeFactors.SignedBandResidueMixing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.MeanInequalities

/-! A finite squarefree modulus chosen before seeing the input controls the
fraction of passing colorings for every sufficiently long signed binary word.
The bounds concern ternary assignments, including empty groups. -/
namespace PrimeFactors.SignedBandWheelLimit

open SignedBandResidueMixing SignedBandResidueGrid SignedBinaryWeight Finset

/-- Only odd menu primes outside the input supply a local rejection. -/
noncomputable def active (m n : ℕ) := m.primeFactors.filter (fun p => ¬p∣n)

theorem density {m : ℕ} (sf : Squarefree m) (odd : Odd m) (n : ℕ) :
    (count m n:ℝ)/(m:ℝ)^2 ≤ (2/3:ℝ)^(active m n).card := by
  classical
  have denominator : (m:ℝ)^2=∏ p∈m.primeFactors,(p:ℝ)^2 := by
    rw [prod_pow,←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree sf]
  rw [wheel sf,prod_coe_sort m.primeFactors (fun p => count p n),Nat.cast_prod,denominator,←prod_div_distrib]
  calc
    _ ≤ ∏ p∈m.primeFactors,if ¬p∣n then (2/3:ℝ) else 1 := by
      apply prod_le_prod
      · intro p _; positivity
      · intro p hp
        have prime := (Nat.mem_primeFactors.mp hp).1
        have nz2 : p≠2 := by
          rintro rfl
          exact odd.not_two_dvd_nat ((Nat.mem_primeFactors.mp hp).2.1)
        haveI : Fact p.Prime := ⟨prime⟩
        have live : (0:ℝ)<p := by exact_mod_cast prime.pos
        by_cases div : p∣n
        · rw [if_neg (not_not.mpr div),divides_count div,Nat.cast_pow,div_self (by positivity)]
        · rw [if_pos div,unit_count nz2 div,Nat.cast_mul]
          have half : ((p+1)/2:ℕ)*2≤p+1 := Nat.div_mul_le_self .. 
          have hi : (((p+1)/2:ℕ):ℝ)*2 ≤ (p:ℝ)+1 := by exact_mod_cast half
          have big : (3:ℝ)≤p := by exact_mod_cast (show 3≤p by have := prime.two_le; omega)
          apply (div_le_iff₀ (by positivity)).mpr
          nlinarith only [mul_le_mul_of_nonneg_left hi live.le,mul_le_mul_of_nonneg_left big live.le]
    _ = _ := by rw [←prod_filter]; simp [active,div_pow]

/-- At most two menu primes disappear, including when both input primes coincide. -/
theorem semiprime_active {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (m : ℕ) :
    m.primeFactors.card-2≤(active m (p*q)).card := by
  classical
  have sub : m.primeFactors.filter (fun r => r∣p*q) ⊆ {p,q} := by
    intro r hr
    obtain ⟨hr,div⟩ := mem_filter.mp hr
    have pr := (Nat.mem_primeFactors.mp hr).1
    rcases pr.dvd_mul.mp div with d|d
    · simp [((hp.dvd_iff_eq pr.ne_one).mp d)]
    · simp [((hq.dvd_iff_eq pr.ne_one).mp d)]
  have cap := card_le_card sub
  have both := filter_card_add_filter_neg_card_eq_card (s:=m.primeFactors) (p:=fun r => r∣p*q)
  have size := card_insert_le p ({q}:Finset ℕ)
  simp only [card_singleton] at size
  unfold active
  omega

/-- Any number of distinct odd prime components can be chosen in advance. -/
theorem wheels (k : ℕ) :
    ∃ m : ℕ, Odd m ∧ Squarefree m ∧ m.primeFactors.card=k := by
  induction k with
  | zero => exact ⟨1,by decide,squarefree_one,by simp⟩
  | succ k ih =>
    obtain ⟨m,odd,sf,size⟩ := ih
    obtain ⟨p,large,prime⟩ := Nat.exists_infinite_primes (max m 2+1)
    have gt : m<p := by omega
    have nz2 : p≠2 := by omega
    have nod : ¬p∣m := fun h => (not_le_of_gt gt) (Nat.le_of_dvd sf.ne_zero.bot_lt h)
    have cop := prime.coprime_iff_not_dvd.mpr nod
    refine ⟨p*m,(prime.odd_of_ne_two nz2).mul odd,(Nat.squarefree_mul cop).mpr ⟨prime.squarefree,sf⟩,?_⟩
    rw [Nat.primeFactors_mul prime.ne_zero sf.ne_zero,prime.primeFactors,←Finset.insert_eq,
      card_insert_of_not_mem (fun h => nod (Nat.mem_primeFactors.mp h).2.1),size]

/-- A rational upper rate, valid at every modulus ≥2. -/
theorem rational_rate {m : ℕ} (big : 2≤m) :
    scale m/3≤1-1/(m:ℝ)^2 := by
  have m2 : (2:ℝ)≤m := by exact_mod_cast big
  have m0 : (0:ℝ)<m := by linarith
  have ok : |2*Real.pi/m|≤Real.pi := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_iff₀ m0).mpr (by nlinarith only [mul_le_mul_of_nonneg_left m2 Real.pi_pos.le])
  have c := Real.cos_le_one_sub_mul_cos_sq ok
  have simplify : 2/Real.pi^2*(2*Real.pi/m)^2=8/(m:ℝ)^2 := by field_simp; ring
  rw [simplify] at c
  have rad : 0≤5+4*Real.cos (2*Real.pi/m) := by linarith [Real.neg_one_le_cos (2*Real.pi/m)]
  have u : 0≤1/(m:ℝ)^2 := by positivity
  have u1 : 1/(m:ℝ)^2≤1 := (div_le_one (by positivity)).mpr (by nlinarith)
  change Real.sqrt _/3≤_
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<3)).mpr
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by linarith) (by norm_num))).mp
  rw [Real.sq_sqrt rad]
  rw [show 8/(m:ℝ)^2=8*(1/(m:ℝ)^2) by ring] at c
  nlinarith only [c,u,sq_nonneg (1/(m:ℝ)^2)]

/-- Concrete test for any finite wheel. Its two summands account for the
square grid itself and for nonuniformity on a word of this precise length. -/
theorem uniform_bound {m : ℕ} [NeZero m] (big : 2≤m) (odd : Odd m) (sf : Squarefree m)
    (n : ℕ) (w : List Digit) :
    fraction m n w ≤ (2/3:ℝ)^(active m n).card + (m:ℝ)^2*(1-1/(m:ℝ)^2)^w.length := by
  have d := density sf odd n
  have pos : 0<(m:ℝ)^2 := by exact_mod_cast (Nat.pow_pos (NeZero.pos m) : 0<m^2)
  have small : (2/3:ℝ)^(active m n).card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have grid : (count m n:ℝ)≤(m:ℝ)^2 := (div_le_one pos).mp (d.trans small)
  have e := (le_abs_self _).trans (error odd n w)
  have nonneg : 0≤scale m/3 := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have cap := mul_le_mul grid (pow_le_pow_left₀ nonneg (rational_rate big) w.length)
    (pow_nonneg nonneg _) pos.le
  linarith

/-- A coarse entirely rational threshold. Choose h with h > m⁴/δ
to put the mixing error below δ. The sharper exponential term remains
available in uniform_bound. -/
theorem inverse_error {m h : ℕ} (big : 2≤m) (live : 0<h) :
    (m:ℝ)^2*(1-1/(m:ℝ)^2)^h < (m:ℝ)^4/h := by
  let M := (m:ℝ)^2
  have pm : 2≤(m:ℝ) := by exact_mod_cast big
  have oh : (0:ℝ)<h := by exact_mod_cast live
  have pos : 0<M := by dsimp [M]; positivity
  have z : 0≤1/M := by positivity
  have one : 1/M≤1 := (div_le_one pos).mpr (by dsimp [M]; nlinarith)
  have bern := one_add_mul_le_pow (show -2≤1/M by linarith) h
  have b : (1-1/M)^h*(1+1/M)^h≤1 := by
    rw [←mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg (1/M)])
  have lower := mul_le_mul_of_nonneg_left bern (pow_nonneg (show 0≤1-1/M by linarith) h)
  have strict : (1-1/M)^h < M/(h:ℝ) := by
    by_cases zero : (1-1/M)^h=0
    · rw [zero]; positivity
    have positive := lt_of_le_of_ne (pow_nonneg (show 0≤1-1/M by linarith) h) (Ne.symm zero)
    apply (lt_div_iff₀ oh).mpr
    have cancel : (1-1/M)^h*((h:ℝ)*(1/M))*M=(1-1/M)^h*h := by field_simp; ring
    have narrowed : (1-1/M)^h*((h:ℝ)*(1/M))<1 := by nlinarith only [lower,b,positive]
    have := mul_lt_mul_of_pos_right narrowed pos
    linarith only [this,cancel]
  calc
    _ < M*(M/(h:ℝ)) := mul_lt_mul_of_pos_left strict pos
    _ = _ := by dsimp [M]; ring

/-- One modulus and one word-length threshold work simultaneously for all
inputs with at least k active wheel primes. The constants are selected
before seeing either the word or the integer. -/
theorem all_inputs {ε : ℝ} (pos : 0<ε) :
    ∃ (m H : ℕ) (nz : NeZero m), Odd m ∧ Squarefree m ∧
      ∀ n : ℕ, (n.Coprime m ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n=p*q) →
      ∀ w : List Digit, H≤w.length → @fraction m n nz w<ε := by
  obtain ⟨k,small⟩ := exists_pow_lt_of_lt_one (show 0<ε/2 by linarith) (by norm_num : (2/3:ℝ)<1)
  obtain ⟨m,odd,sf,size⟩ := wheels (k+2)
  have big : 2≤m := by
    by_contra! h
    interval_cases m <;> simp at size
  haveI : NeZero m := ⟨by omega⟩
  obtain ⟨H,threshold⟩ := exists_nat_gt (2*(m:ℝ)^4/ε)
  refine ⟨m,H,inferInstance,odd,sf,?_⟩
  intro n eligible w length
  have active_count : k≤(active m n).card := by
    rcases eligible with cop|⟨p,q,hp,hq,rfl⟩
    · have eq : active m n=m.primeFactors := by
        apply filter_eq_self.mpr
        intro p hp d
        have g := Nat.dvd_gcd d ((Nat.mem_primeFactors.mp hp).2.1)
        rw [cop.gcd_eq_one] at g
        exact (Nat.mem_primeFactors.mp hp).1.ne_one (Nat.dvd_one.mp g)
      rw [eq,size]; omega
    · have := semiprime_active hp hq m
      omega
  have low := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤2/3) (by norm_num) active_count
  have h : 2*(m:ℝ)^4/ε<(w.length:ℝ) := threshold.trans_le (by exact_mod_cast length)
  have wh : (0:ℝ)<w.length := lt_of_le_of_lt (by positivity) h
  have cost := inverse_error big (by exact_mod_cast wh : 0<w.length)
  have mix : (m:ℝ)^4/(w.length:ℝ)<ε/2 := by
    apply (div_lt_iff₀ wh).mpr
    have := (div_lt_iff₀ pos).mp h
    linarith
  linarith only [uniform_bound big odd sf n w,low,small,cost,mix]

/-- Even after the mixing threshold a fixed wheel retains an exponential
number of assignments. The bound is uniform in the integer and the word. -/
theorem exponential_floor {m : ℕ} [NeZero m] (big : 2≤m) (odd : Odd m) (n : ℕ) (w : List Digit)
    (length : 2*m^4<w.length) : (3:ℝ)^w.length < (2*(m:ℝ)^2)*accepted m n w := by
  let M := (m:ℝ)^2
  have pm : 0<M := by dsimp [M]; exact_mod_cast (Nat.pow_pos (NeZero.pos m) : 0<m^2)
  have lh : (0:ℝ)<w.length := by exact_mod_cast (show 0<w.length by omega)
  have small : (m:ℝ)^4/(w.length:ℝ)<1/2 := by
    apply (div_lt_iff₀ lh).mpr
    have := (show 2*(m:ℝ)^4<(w.length:ℝ) by exact_mod_cast length)
    linarith
  have rp : 0≤scale m/3 := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have er : M*(scale m/3)^w.length<1/2 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp (rational_rate big) _) pm.le)
    ((inverse_error big (by exact_mod_cast lh)).trans small)
  have sr : (scale m/3)^w.length < 1/(2*M) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith
  haveI : Nonempty {z : ZMod m×ZMod m // IsSquare (disc (n:ZMod m) z.1 z.2)} :=
    ⟨⟨(0,0),by simp [disc,IsSquare.sq]⟩⟩
  have nonempty : 0<count m n := Nat.card_pos
  have cpos : (0:ℝ)<count m n := by exact_mod_cast nonempty
  have cone : (1:ℝ)≤count m n := by exact_mod_cast nonempty
  have err := (neg_abs_le (fraction m n w-(count m n:ℝ)/M)).trans'
    (neg_le_neg (error odd n w))
  have cap := mul_lt_mul_of_pos_left sr cpos
  have fac : (count m n:ℝ)/M-(count m n:ℝ)*(1/(2*M))=(count m n:ℝ)/(2*M) := by ring
  have flo : 1/(2*M)<fraction m n w := lt_of_le_of_lt
    (div_le_div_of_nonneg_right cone (by positivity)) (by linarith)
  change 1/(2*M)<(accepted m n w:ℝ)/(3:ℝ)^w.length at flo
  simpa only [one_mul,mul_comm (accepted m n w:ℝ),M] using
    ((div_lt_div_iff₀ (by positivity) (by positivity)).mp flo)

open private PrimeFactors.SignedBandResidueMixing.wave PrimeFactors.SignedBandResidueMixing.transform
  PrimeFactors.SignedBandResidueMixing.cells PrimeFactors.SignedBandResidueMixing.cells_card
  PrimeFactors.SignedBandResidueMixing.inversion PrimeFactors.SignedBandResidueMixing.at_zero
  PrimeFactors.SignedBandResidueMixing.transfer PrimeFactors.SignedBandResidueMixing.reduce
  PrimeFactors.SignedBandResidueMixing.χ from PrimeFactors.SignedBandResidueMixing

open scoped Classical
variable {m : ℕ} [NeZero m]

/-- Normalized absolute transform of the actual square-residue mask. -/
noncomputable def mask (n : ℕ) (k : Grid m) : ℝ :=
  ‖∑ z∈PrimeFactors.SignedBandResidueMixing.cells m n, PrimeFactors.SignedBandResidueMixing.wave k (-z)‖/(m:ℝ)^2

/-- Normalized absolute transform of the three possible placements of one digit. -/
noncomputable def step (k : Grid m) (d : Digit) : ℝ :=
  ‖1+ZMod.stdAddChar (k.1*(term d:ZMod m))+ZMod.stdAddChar (k.2*(term d:ZMod m))‖/3

private theorem product_transform (k : Grid m) (w : List Digit) :
    ‖PrimeFactors.SignedBandResidueMixing.transform k (SignedBandResidueSieve.integerEndpoints w)‖=
      (3:ℝ)^w.length*(w.map (step k)).prod := by
  induction w with
  | nil => simp [PrimeFactors.SignedBandResidueMixing.transform,
      SignedBandResidueSieve.integerEndpoints,PrimeFactors.SignedBandResidueMixing.reduce,
      PrimeFactors.SignedBandResidueMixing.wave, PrimeFactors.SignedBandResidueMixing.χ]
  | cons d w ih =>
    rw [PrimeFactors.SignedBandResidueMixing.transfer,norm_mul,ih]
    simp only [List.length_cons,List.map_cons,List.prod_cons,pow_succ,step,PrimeFactors.SignedBandResidueMixing.χ]
    ring

private theorem weighted_spectrum (n : ℕ) (w : List Digit) :
    |fraction m n w-(count m n:ℝ)/(m:ℝ)^2| ≤
      ∑ k∈(univ.erase (0:Grid m)),mask n k*(w.map (step k)).prod := by
  let G := univ.erase (0:Grid m)
  let A := PrimeFactors.SignedBandResidueMixing.cells m n
  let f := fun (k : Grid m) => PrimeFactors.SignedBandResidueMixing.transform k (SignedBandResidueSieve.integerEndpoints w)
  let b := fun (k z : Grid m) => PrimeFactors.SignedBandResidueMixing.wave k (-z)
  have cut (z : Grid m) :
      ∑ k∈G,f k*b k z=(m:ℂ)^2*(ways m w z:ℕ)-(3:ℂ)^w.length := by
    have split := sum_erase_add (s:=univ) (fun k => f k*b k z) (mem_univ 0)
    have dc := PrimeFactors.SignedBandResidueMixing.at_zero w z
    have inv := PrimeFactors.SignedBandResidueMixing.inversion (SignedBandResidueSieve.integerEndpoints w) z
    change f 0*b 0 z=_ at dc
    change ∑ k,f k*b k z=(m:ℂ)^2*(ways m w z:ℕ) at inv
    change ∑ k∈G,f k*b k z + f 0*b 0 z = ∑ k,f k*b k z at split
    rw [dc,inv] at split
    exact eq_sub_of_add_eq split
  have inv : ∑ k∈G,f k*(∑ z∈A,b k z)=(m:ℂ)^2*(accepted m n w:ℕ)-(count m n:ℕ)*(3:ℂ)^w.length := by
    simp_rw [mul_sum]
    rw [sum_comm]
    simp_rw [cut]
    rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,show A.card=count m n from
      PrimeFactors.SignedBandResidueMixing.cells_card n]
    simp [accepted,A]
  have raw := norm_sum_le G (fun k => f k*(∑ z∈A,b k z))
  rw [inv] at raw
  simp only [norm_mul] at raw
  have mass : (0:ℝ)<(m:ℝ)^2 := by exact_mod_cast (Nat.pow_pos (NeZero.pos m) : 0<m^2)
  have ht : (0:ℝ)<3^w.length := by positivity
  have eq : fraction m n w-(count m n:ℝ)/(m:ℝ)^2 =
      ((m:ℝ)^2*accepted m n w-count m n*3^w.length)/((m:ℝ)^2*3^w.length) := by
    unfold fraction
    field_simp; ring
  rw [eq,abs_div,abs_of_pos (mul_pos mass ht)]
  apply (div_le_iff₀ (mul_pos mass ht)).mpr
  have bound : |(m:ℝ)^2*accepted m n w-count m n*3^w.length| ≤
      ∑ k∈G, ‖f k‖*‖∑ z∈A,b k z‖ := by
    change ‖((m:ℝ)^2*accepted m n w-count m n*3^w.length:ℝ)‖≤_
    simpa only [←Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_natCast,Complex.ofReal_ofNat] using raw
  refine bound.trans_eq ?_
  rw [sum_mul]
  apply sum_congr rfl
  intro k _
  dsimp only [f]
  rw [product_transform]
  dsimp only [mask,A,b]
  field_simp; ring

private theorem mean_power {h : ℕ} (pos : 0<h) (a : Fin h → ℝ) (nn : ∀ i, 0≤a i) :
    ∏ i, a i ≤ (∑ i, (a i)^h)/(h:ℝ) := by
  have hr : (0:ℝ)<h := by exact_mod_cast pos
  have mean := Real.geom_mean_le_arith_mean univ (fun _ : Fin h => (1:ℝ)) (fun i => (a i)^h)
    (fun _ _=>zero_le_one) (by simpa using hr) (fun i _ => pow_nonneg (nn i) _)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,prod_pow] at mean
  rwa [Real.pow_rpow_inv_natCast (prod_nonneg (fun i _=>nn i)) pos.ne'] at mean

/-- It suffices to check a single repeated digit at a time in the weighted
Fourier bound. This is valid for arbitrary mixtures of the allowed digits,
including repetitions and adversarial choices of the signed exponents. -/
theorem moment_bound (n : ℕ) (w : List Digit) (pos : 0<w.length) {E : ℝ}
    (check : ∀ d∈w, ∑ k∈(univ.erase (0:Grid m)),mask n k*(step k d)^w.length ≤ E) :
    |fraction m n w-(count m n:ℝ)/(m:ℝ)^2| ≤ E := by
  let G := univ.erase (0:Grid m)
  have hr : (0:ℝ)<w.length := by exact_mod_cast pos
  refine (weighted_spectrum n w).trans ?_
  apply (le_of_mul_le_mul_right ?_ hr)
  rw [sum_mul]
  calc
    _ ≤ ∑ k∈G, ∑ i : Fin w.length, mask n k*(step k w[i])^w.length := by
      apply sum_le_sum
      intro k _
      have cmp := (le_div_iff₀ hr).mp (mean_power pos (fun i=>step k w[i]) (fun i=>by unfold step; positivity))
      rw [←Fin.prod_ofFn] at cmp
      change (List.ofFn (fun i : Fin w.length => step k w[(i:ℕ)])).prod * _ ≤ _ at cmp
      rw [List.ofFn_getElem_eq_map w (step k)] at cmp
      have mass : 0≤mask n k := by unfold mask; positivity
      rw [←mul_sum]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left cmp mass
    _ = ∑ i : Fin w.length, ∑ k∈G, mask n k*(step k w[i])^w.length := sum_comm
    _ ≤ ∑ _i : Fin w.length, E := sum_le_sum (fun i _ => check w[i] (List.getElem_mem ..))
    _ = E*(w.length:ℝ) := by simp [mul_comm]

/-- Multiplication of both coordinates by the same unit. -/
noncomputable def dilate (u : (ZMod m)ˣ) : Grid m ≃ Grid m where
  toFun z := (u*z.1,u*z.2)
  invFun z := ((↑u⁻¹:ZMod m)*z.1,(↑u⁻¹:ZMod m)*z.2)
  left_inv z := by ext <;> simp [←mul_assoc]
  right_inv z := by ext <;> simp [←mul_assoc]

omit [NeZero m] in
private theorem disc_scale (u n : ZMod m) (z : Grid m) :
    disc (u*n) (u*z.1) (u*z.2)=u^2*disc n z.1 z.2 := by unfold disc; ring

/-- An invertible input changes the mask at one only by permuting its
frequency indices. This is exact for composite moduli too. -/
theorem mask_unit {n : ℕ} (u : (ZMod m)ˣ) (hu : (n:ZMod m)=u) (k : Grid m) :
    mask n k=mask 1 (dilate u k) := by
  let A := PrimeFactors.SignedBandResidueMixing.cells
  have maps {a b : ℕ} (unit : (ZMod m)ˣ) (scaleEq : (b:ZMod m)=unit*(a:ZMod m))
      {z : Grid m} (good : z∈A m a) : dilate unit z∈A m b := by
    change z∈univ.filter _ at good
    obtain ⟨y,hy⟩ := (mem_filter.mp good).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,⟨unit*y,?_⟩⟩
    change disc (b:ZMod m) (unit*z.1) (unit*z.2)=_
    rw [scaleEq,disc_scale,hy]; ring
  have eq : ∑ z∈A m 1,PrimeFactors.SignedBandResidueMixing.wave (dilate u k) (-z)=
      ∑ z∈A m n,PrimeFactors.SignedBandResidueMixing.wave k (-z) := by
    apply Finset.sum_equiv (dilate u)
    · intro z
      constructor
      · exact maps u (by simpa using hu)
      · intro hz
        have := maps u⁻¹ (show ((1:ℕ):ZMod m)=(↑u⁻¹:ZMod m)*(n:ZMod m) by rw [hu]; simp) hz
        simpa [dilate,←mul_assoc] using this
    · intro z _
      simp [dilate,PrimeFactors.SignedBandResidueMixing.wave,mul_assoc,mul_left_comm,mul_comm]
  exact congrArg (fun z : ℂ => ‖z‖/(m:ℝ)^2) eq.symm

/-- The transition modulus at the unit digit +1. -/
noncomputable def baseStep (k : Grid m) : ℝ := ‖1+ZMod.stdAddChar k.1+ZMod.stdAddChar k.2‖/3

private theorem base_le (k : Grid m) : baseStep k≤1 := by
  have unit (a : ZMod m) : ‖ZMod.stdAddChar a‖=1 := by simp [ZMod.stdAddChar_apply]
  have left := norm_add_le (1:ℂ) (ZMod.stdAddChar k.1)
  have both := norm_add_le (1+ZMod.stdAddChar k.1) (ZMod.stdAddChar k.2)
  rw [norm_one,unit] at left
  rw [unit] at both
  unfold baseStep; linarith

open private PrimeFactors.SignedBandResidueMixing.unit_digit from PrimeFactors.SignedBandResidueMixing

/-- One table of unit rescalings at N=1 certifies the same bound at every
coprime input and every word containing at least h>0 digits. This is the
finite test used by the bounded arithmetic control. -/
theorem universal_moment {n h : ℕ} (odd : Odd m) (cop : n.Coprime m) (positive : 0<h)
    (w : List Digit) (enough : h≤w.length) {E : ℝ}
    (check : ∀ t : (ZMod m)ˣ, ∑ k∈(univ.erase (0:Grid m)),
        mask 1 (dilate t k)*(baseStep k)^h ≤ E) :
    |fraction m n w-(count m n:ℝ)/(m:ℝ)^2| ≤ E := by
  have unit := (ZMod.isUnit_iff_coprime n m).mpr cop
  obtain ⟨u,eq⟩ := unit
  apply moment_bound n w (positive.trans_le enough)
  intro d _
  obtain ⟨v,hv⟩ := PrimeFactors.SignedBandResidueMixing.unit_digit (m:=m) odd d
  let G := univ.erase (0:Grid m)
  have step_eq (k : Grid m) : step k d=baseStep (dilate v k) := by
    unfold step baseStep
    simp [dilate,hv,mul_comm]
  calc
    _ ≤ ∑ k∈G,mask n k*(baseStep (dilate v k))^h := by
      apply sum_le_sum
      intro k _
      rw [step_eq]
      apply mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one _ (base_le _) enough)
      · unfold mask; positivity
      · unfold baseStep; positivity
    _ = ∑ k∈G,mask 1 (dilate (u*v⁻¹) k)*(baseStep k)^h := by
      apply Finset.sum_equiv (dilate v)
      · intro z
        have zero : dilate v (0:Grid m)=0 := by simp [dilate]
        have same : dilate v z=0 ↔ z=0 := by
          change dilate v z=0 ↔ z=0
          conv_lhs => rw [←zero]
          exact (dilate v).injective.eq_iff
        simp [G,same]
      · intro k _
        have cancel : dilate (u*v⁻¹) (dilate v k)=dilate u k := by ext <;> simp [dilate,mul_assoc]
        rw [cancel,mask_unit u eq.symm]
    _ ≤ E := check _
end PrimeFactors.SignedBandWheelLimit
