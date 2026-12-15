import PrimeFactors.TiltedSwap

/-! Primitive tilted directions split into four families at the primes 2 and 3. -/
namespace PrimeFactors.TiltedRadix

/-- After removing D and the two assigned divisors, the reduced
quotient w is a unit at every prime common to x and 6. Here A is
the first assigned divisor and B is the second times N. -/
theorem reduced {x y g m N D A B a t z s : ℤ}
    (g₆ : g ∣ 6) (gx : g ∣ x) (unitD : IsCoprime 12 D)
    (unitB : IsCoprime 12 B) (unitMN : IsCoprime 12 (m*N))
    (cop : IsCoprime a z) (ax : a=D*A*x) (ty : t*N=D*B*y)
    (line : t=s*a+12*m*z) (slope : 12 ∣ 1+s*N) :
    ∃ w, A*x+B*y=12*w ∧ IsCoprime g w ∧ g ∣ y := by
  have g₁₂ : g ∣ 12 := g₆.trans (by decide)
  have ga : g ∣ a := ax ▸ dvd_mul_of_dvd_right gx (D*A)
  obtain ⟨k,hk⟩ := slope
  have link : D*(A*x+B*y) = 12*(a*k+m*N*z) := by
    linear_combination -ax - ty + N*line + a*hk
  obtain ⟨w,hw⟩ := unitD.dvd_of_dvd_mul_left ⟨_,link⟩
  have dw : D*w = a*k+m*N*z := by
    apply mul_left_cancel₀ (show (12:ℤ) ≠ 0 by decide)
    linear_combination link - D*hw
  have gz := cop.of_isCoprime_of_dvd_left ga
  have gc := (unitMN.of_isCoprime_of_dvd_left g₁₂).mul_right gz
  refine ⟨w,hw,?_,?_⟩
  · obtain ⟨u,v,bez⟩ := gc
    obtain ⟨r,ar⟩ := ga
    refine ⟨u-v*r*k,v*D,?_⟩
    linear_combination bez + v*dw + v*k*ar
  · apply (unitB.of_isCoprime_of_dvd_left g₁₂).dvd_of_dvd_mul_left
    have d : g ∣ A*x+B*y := hw ▸ dvd_mul_of_dvd_left g₁₂ w
    exact (dvd_add_right (dvd_mul_of_dvd_right gx A)).mp d

/-- A class records the first reduced coordinate modulo 12 and the
quotient modulo g. These coordinates are taken after dividing by g. -/
noncomputable def classes (g : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range 12).filter (fun u => Nat.gcd (g*u) 6 = g)) ×ˢ
  ((Finset.range g).filter (fun k => k.Coprime g))

theorem rectangles {g : ℕ} (d : g ∣ 6) : (classes g).card = 4*g := by
  have gp := Nat.pos_of_dvd_of_pos d (by decide)
  have gl := Nat.le_of_dvd (by decide) d
  interval_cases g <;> first | decide +kernel | exact False.elim (by revert d; decide +kernel)

private theorem representative {g : ℕ} {w : ℤ} (pos : 0 < g) (cop : IsCoprime (g:ℤ) w) :
    ∃ k : ℕ, k < g ∧ k.Coprime g ∧ (g:ℤ) ∣ w-k := by
  let k := (w % (g:ℤ)).toNat
  have gm : 0 < (g:ℤ) := by exact_mod_cast pos
  have rem : w % (g:ℤ) = k := (Int.toNat_of_nonneg (Int.emod_nonneg _ gm.ne')).symm
  have div := Int.dvd_sub_of_emod_eq rem
  refine ⟨k,?_,?_,div⟩
  · have l := Int.emod_lt_of_pos w gm
    omega
  · apply Nat.isCoprime_iff_coprime.mp
    obtain ⟨i,j,h⟩ := cop
    obtain ⟨z,hz⟩ := div
    refine ⟨j,i+j*z,?_⟩
    linear_combination h - j*hz

/-- Each row has a pair of labels. It lies on the progression selected
by that pair, even if its second coordinate is negative. -/
theorem family {x g : ℕ} {y m N D A B a t z s : ℤ}
    (choice : Nat.gcd x 6 = g) (unitD : IsCoprime 12 D)
    (unitB : IsCoprime 12 B) (unitMN : IsCoprime 12 (m*N))
    (cop : IsCoprime a z) (ax : a=D*A*x) (ty : t*N=D*B*y)
    (line : t=s*a+12*m*z) (slope : 12 ∣ 1+s*N) :
    ∃ (u : ℕ) (v : ℤ) (k : ℕ), x=g*u ∧ y=g*v ∧ (u%12,k) ∈ classes g ∧
      12 ∣ A*u+B*v-((12/g : ℕ):ℤ)*k := by
  have gd : g ∣ 6 := choice ▸ Nat.gcd_dvd_right x 6
  have gx : g ∣ x := choice ▸ Nat.gcd_dvd_left x 6
  have gp := Nat.pos_of_dvd_of_pos gd (by decide)
  have g0 : (g:ℤ) ≠ 0 := by positivity
  obtain ⟨w,hw,cw,gy⟩ := reduced (g:=(g:ℤ)) (by exact_mod_cast gd)
    (by exact_mod_cast gx) unitD unitB unitMN cop ax ty line slope
  obtain ⟨k,kl,kc,kw⟩ := representative gp cw
  obtain ⟨u,hu⟩ := gx
  obtain ⟨v,hv⟩ := gy
  refine ⟨u,v,k,hu,hv,?_,?_⟩
  · have md : u%12 ≡ u [MOD 6] := (Nat.mod_modEq u 12).of_dvd (by decide)
    have ug : Nat.gcd (g*(u%12)) 6 = g := by rw [(md.mul_left g).gcd_eq,← hu,choice]
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.mod_lt _ (by decide)),ug⟩, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr kl,kc⟩⟩
  · obtain ⟨i,hi⟩ := kw
    have hd : (g:ℤ)*((12/g : ℕ):ℤ)=12 := by
      exact_mod_cast Nat.mul_div_cancel' (gd.trans (show 6 ∣ 12 by decide))
    have xu : (x:ℤ)=g*(u:ℤ) := by exact_mod_cast hu
    refine ⟨i,?_⟩
    apply mul_left_cancel₀ g0
    linear_combination hw - A*xu - B*hv + 12*hi - (k:ℤ)*hd

/-- For each pair of labels, the second reduced coordinate occupies
a single residue class. -/
theorem progression {g k r : ℕ} {A B : ℤ} (unitB : IsCoprime 12 B) :
    ∃ j : ℤ, ∀ (u : ℕ) (v : ℤ), u%12 = r →
      (12 ∣ A*u+B*v-((12/g : ℕ):ℤ)*k ↔ 12 ∣ v-j) := by
  obtain ⟨j,h⟩ := TiltedParity.unique_class (A:=A) unitB.symm (((12/g : ℕ):ℤ)*k) r
  refine ⟨j,fun u v hr => h u v ?_⟩
  exact Int.dvd_sub_of_emod_eq (by exact_mod_cast hr)

/-- The character argument changes by a square, a unit at the remaining primes. -/
theorem multiplier (n g u v : ℤ) : n*(g*u)*(g*v) = (g^2*n)*u*v := by ring

/-- Counts positive integer abscissae, including the right endpoint n. -/
noncomputable def population (g n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if Nat.gcd (i+1) 6 = g then 1 else 0

private theorem append (g n r : ℕ) :
    population g (6*n+r) = population g (6*n) + population g r := by
  unfold population
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have md : 6*n+i+1 ≡ i+1 [MOD 6] := by
    rw [add_assoc]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 6 n)).add_right (i+1)
  rw [md.gcd_eq]

private theorem periods (g n r : ℕ) :
    population g (6*n+r) = n*population g 6 + population g r := by
  rw [append]
  congr 1
  induction n with
  | zero => simp [population]
  | succ n ih => rw [Nat.mul_succ,append,ih,Nat.succ_mul]

/-- Every prefix has at most one extra occurrence beyond the density
of its family. At each x there is one quotient label, plus one if 3 divides x. -/
theorem prefixes (n : ℕ) :
    6*population 1 n ≤ 2*n+4 ∧ 6*population 2 n ≤ 2*n+4 ∧
    6*population 3 n ≤ n+3 ∧ 6*population 6 n ≤ n ∧
    population 1 n + population 2 n + 2*(population 3 n + population 6 n) = n+n/3 := by
  have cycle : population 1 6 = 2 ∧ population 2 6 = 2 ∧
      population 3 6 = 1 ∧ population 6 6 = 1 := by decide +kernel
  have rem : ∀ r : Fin 6, 6*population 1 r ≤ 2*r.val+4 ∧ 6*population 2 r ≤ 2*r.val+4 ∧
      6*population 3 r ≤ r.val+3 ∧ 6*population 6 r ≤ r.val ∧
      population 1 r + population 2 r + 2*(population 3 r + population 6 r) =
        r.val+r.val/3 := by decide +kernel
  obtain ⟨a,b,c,d⟩ := cycle
  have r := rem ⟨n%6,Nat.mod_lt _ (by decide)⟩
  have h (g : ℕ) : population g n = n/6*population g 6 + population g (n%6) := by
    simpa only [Nat.div_add_mod] using periods g (n/6) (n%6)
  rw [h 1,h 2,h 3,h 6,a,b,c,d]
  dsimp only at r
  omega

open Finset
open TiltedSliceMass (span weighted)
open TiltedPrefix (validAt chargeAt Block previous)
open TiltedSwap (duration period)
set_option exponentiation.threshold 4096
set_option maxRecDepth 10000

/-- Apply any of the four prefix inequalities. Count the initial excess
once at the widest slice. D is the spacing of the x coordinate. -/
theorem area {g : ℕ} (X : ℕ → ℤ) (b : ℕ) (D K rate extra : ℤ)
    (bp : 0 < b) (dp : 0 < D) (rp : 0 ≤ rate)
    (freq : ∀ n : ℕ, 6*(population g n:ℤ) ≤ rate*n+extra)
    (cuts : ∀ k ≤ b, ∃ n : ℕ, b*D*n ≤ k*K ∧
      (∑ i ∈ range k, X i) = (population g n:ℤ)) :
    6*b*D*(∑ i ∈ range b, X i*span b i) ≤
      rate*K*(∑ i ∈ range b, span b i) + b*D*extra*span b 0 := by
  let rhs (i : ℕ) := rate*K + if i=0 then (b:ℤ)*D*extra else 0
  have prefixCount : ∀ k ≤ b, ∑ i ∈ range k, 6*b*D*X i ≤ ∑ i ∈ range k, rhs i := by
    intro k kb
    by_cases zero : k = 0
    · simp [zero]
    have kp : 0 < k := by omega
    obtain ⟨n,cut,h⟩ := cuts k kb
    rw [← mul_sum, h]
    simp only [rhs, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
      sum_ite_eq', mem_range, kp, if_true]
    have upper := mul_le_mul_of_nonneg_left (freq n) (show 0 ≤ (b:ℤ)*D by positivity)
    have lower := mul_le_mul_of_nonneg_left cut rp
    linarith
  have h := weighted (fun i => (6:ℤ)*b*D*X i) rhs (span b) b prefixCount
    (by intro i _; unfold span; omega) (by unfold span; omega)
  simpa only [rhs, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq',
    mem_range, bp, if_true, mul_assoc, ← mul_sum] using h

/-- Sum of excess counts divided by 6, weighted by φ(g)/(12g). -/
theorem excess :
    (4:ℚ)/6/12 + 4/6/24 + 3/6*2/36 + 0/6*2/72 = 1/9 := by norm_num

noncomputable def plan : List Block :=
  -- BEGIN GROUPS
  [(3, 332061, 3142669799474, 1),
   (4, 1271214, 555048691469, 2),
   (5, 4517516, 50333132882, 15),
   (6, 13137954, 4014395675, 89),
   (7, 32153087, 268115236, 535),
   (8, 67581061, 16058440, 3167),
   (9, 123896907, 817616, 18896),
   (10, 200545050, 37399, 112428),
   (11, 289424178, 1619, 749520),
   (56, 3236736971, 99, 2248560)]
  -- END GROUPS

theorem price :
    validAt duration 0 0 plan = true ∧
    TiltedPivotBudget.checkCellsFor TiltedSwap.base period
      (TiltedPivotBudget.profiles TiltedSwap.base TiltedSwap.selected).2 0 plan = true ∧
    chargeAt duration 0 plan * 2^360 = 19303759226348800054754606542574743853161269271460964520462629329419544104285266627717162747307973770255926175272164917248 ∧
    1000*chargeAt duration 0 plan < 987*chargeAt duration 0 TiltedSwap.plan ∧
    146*(chargeAt duration 0 plan * 2^360) < 10*previous := by
  decide +kernel

theorem example_row :
    50500001*51600167 = 2605808485100167 ∧
    96*50500001+108*51600167 = 9727125132+24*385^2*195 ∧
    Nat.gcd 96 6 = 6 ∧ (96+108*2605808485100167)/12%6 = 5 ∧
    (16+18*2605808485100167)%12 = 10 := by
  decide +kernel

end PrimeFactors.TiltedRadix
