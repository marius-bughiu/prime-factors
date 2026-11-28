import PrimeFactors.FixedRatioPrefixPrediction

/-! A lower bound on how quickly the genuine weighted rank moves on one
side of the fixed 3:2 ratio, and a packing bound for finite lists of ranks. -/
namespace PrimeFactors.FixedRatioListPacking
open Finset
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
attribute [local irreducible] QuotientStripFixedRationalPrimeBand.hits FixedRatioBandRanks.position

private theorem square_lipschitz {x y R : ℝ} (xp : 0≤x) (yp : 0≤y) (xc : x≤R) (yc : y≤R) :
    |x^2-y^2|≤2*R*|x-y| := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg xp yp)]
  exact mul_le_mul_of_nonneg_right (by linarith only [xc,yc]) (abs_nonneg _)

/-- On one side of y the change in squared displacement bounds the change
in the trace excess. The variables a,u,v are square roots of y,q₁,q₂. -/
theorem root_separation {a u v R : ℝ} (az : 0≤a) (uz : 0≤u) (vz : 0≤v)
    (ac : a≤R) (uc : u≤R) (vc : v≤R) (oneSide : (a≤u ∧ u≤v) ∨ (v≤u ∧ u≤a)) :
    (v^2-a^2)^2-(u^2-a^2)^2 ≤ 4*R^2*((v-a)^2-(u-a)^2) := by
  have rp := az.trans ac
  have change : |v-u|=|v-a|-|u-a| := by
    rcases oneSide with ⟨au,uv⟩|⟨vu,ua⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr uv),abs_of_nonneg (sub_nonneg.mpr (au.trans uv)),
        abs_of_nonneg (sub_nonneg.mpr au)]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr vu),abs_of_nonpos (sub_nonpos.mpr (vu.trans ua)),
        abs_of_nonpos (sub_nonpos.mpr ua)]
      ring
  have low : |v^2-a^2|-|u^2-a^2|≤2*R*(|v-a|-|u-a|) := by
    have tri := abs_add_le (v^2-u^2) (u^2-a^2)
    rw [show v^2-u^2+(u^2-a^2)=v^2-a^2 by ring] at tri
    have h := square_lipschitz vz uz vc uc
    rw [change] at h
    linarith only [tri,h]
  have upper := add_le_add (square_lipschitz vz az vc ac) (square_lipschitz uz az uc ac)
  have mult := mul_le_mul low upper (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (by rw [←change]; positivity)
  nlinarith only [mult,sq_abs (v^2-a^2),sq_abs (u^2-a^2),sq_abs (v-a),sq_abs (u-a),
    congrArg (fun x : ℝ => 4*R^2*x) (sq_abs (v-a)),
    congrArg (fun x : ℝ => 4*R^2*x) (sq_abs (u-a))]

/-- Consecutive qualifying cells use the same displacement scale H+1.
An intervening cell forces an actual integer rank gap larger than 2e. -/
theorem cell_gap {a b e : ℕ} {H s₁ s₂ E₁ E₂ : ℝ} {r₁ r₂ : ℤ}
    (hp : 0<H) (away : 2*e≤a) (apart : a+2≤b) (spos : 0≤s₁)
    (left : s₁≤(a+1:ℝ)*(H+1)) (right : (b:ℝ)*(H+1)≤s₂)
    (movement : s₂^2-s₁^2≤2*H^2*(E₂-E₁))
    (first : (r₁:ℝ)≤E₁+1) (second : E₂<(r₂:ℝ)) : ((2*e:ℕ):ℤ)<r₂-r₁ := by
  have aR : 2*(e:ℝ)≤a := by exact_mod_cast away
  have bR : (a:ℝ)+2≤b := by exact_mod_cast apart
  have sq1 := pow_le_pow_left₀ spos left 2
  have sq2 := pow_le_pow_left₀ (by positivity : 0≤((a:ℝ)+2)*(H+1))
    ((mul_le_mul_of_nonneg_right bR (by linarith only [hp])).trans right) 2
  have hstep := pow_le_pow_left₀ hp.le (show H≤H+1 by linarith) 2
  have cost : (2*(e:ℝ)+1)*2*H^2 ≤ (((a:ℝ)+2)*(H+1))^2-(((a:ℝ)+1)*(H+1))^2 := calc
    _ ≤ (2*(a:ℝ)+3)*(H+1)^2 := mul_le_mul (by linarith only [aR]) hstep (sq_nonneg _) (by positivity)
    _ = _ := by ring
  have change : (2*(e:ℝ)+1)*(2*H^2)≤(E₂-E₁)*(2*H^2) := by linarith only [movement,sq1,sq2,cost]
  have bigger := le_of_mul_le_mul_right change (by positivity)
  have irr : 2*(e:ℝ)<(r₂:ℝ)-r₁ := by linarith only [bigger,first,second]
  exact_mod_cast irr

/-- Compare actual positions of two covered products sharing their smaller
prime. Either both partner primes rise above 3p/2, or both fall below it. -/
theorem actual_gap {a b tol p q₁ q₂ w : ℕ} (width : w=5 ∨ w=15)
    (h₁ : (p,q₁)∈QuotientStripFixedRationalPrimeBand.hits w)
    (h₂ : (p,q₂)∈QuotientStripFixedRationalPrimeBand.hits w)
    (yc : 3*(p:ℝ)/2≤2^1024) (q₁c : q₁≤2^1024) (q₂c : q₂≤2^1024)
    (side : (3*(p:ℝ)/2≤q₁ ∧ q₁≤q₂) ∨ (q₂≤q₁ ∧ (q₁:ℝ)≤3*p/2))
    (away : 2*tol≤a) (apart : a+2≤b)
    (x : |(q₁:ℝ)-3*p/2|≤(a+1:ℝ)*(2^512+1))
    (z : (b:ℝ)*(2^512+1)≤|(q₂:ℝ)-3*p/2|) :
    ((2*tol:ℕ):ℤ)<FixedRatioBandRanks.position p q₂ w-FixedRatioBandRanks.position p q₁ w := by
  let A := Real.sqrt (3*(p:ℝ)/2)
  let u := Real.sqrt (q₁:ℝ)
  let v := Real.sqrt (q₂:ℝ)
  have A2 : A^2=3*(p:ℝ)/2 := Real.sq_sqrt (by positivity)
  have u2 : u^2=(q₁:ℝ) := Real.sq_sqrt (by positivity)
  have v2 : v^2=(q₂:ℝ) := Real.sq_sqrt (by positivity)
  have lift {n : ℝ} (h : n≤2^1024) : Real.sqrt n≤2^512 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,h.trans (by norm_num)⟩
  have sod : (A≤u ∧ u≤v) ∨ (v≤u ∧ u≤A) := by
    rcases side with ⟨l,h⟩|⟨l,h⟩
    · exact Or.inl ⟨Real.sqrt_le_sqrt l,Real.sqrt_le_sqrt (Nat.cast_le.mpr h)⟩
    · exact Or.inr ⟨Real.sqrt_le_sqrt (Nat.cast_le.mpr l),Real.sqrt_le_sqrt h⟩
  have mov := root_separation (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (lift yc) (lift (by exact_mod_cast q₁c)) (lift (by exact_mod_cast q₂c)) sod
  change (v^2-A^2)^2-(u^2-A^2)^2≤_ at mov
  rw [v2,u2,A2] at mov
  have movement : |(q₂:ℝ)-3*p/2|^2-|(q₁:ℝ)-3*p/2|^2≤
      2*((2:ℝ)^512)^2*(2*(v-A)^2-2*(u-A)^2) := by
    rw [sq_abs,sq_abs]
    calc _ ≤ _ := mov
         _ = _ := by ring
  have ranks {q : ℕ} (covered : (p,q)∈QuotientStripFixedRationalPrimeBand.hits w) :
      let E := 2*(Real.sqrt (q:ℝ)-A)^2
      E<(FixedRatioBandRanks.position p q w:ℝ) ∧ (FixedRatioBandRanks.position p q w:ℝ)≤E+1 := by
    obtain ⟨pp,qp,_,full,_⟩ := QuotientStripFixedRationalPrimeBand.hit_spec covered
    have large : (2:ℝ)^1023≤Real.sqrt ((p*q:ℕ):ℝ) :=
      (Real.le_sqrt (by positivity) (by positivity)).mpr
        ((by norm_num : ((2:ℝ)^1023)^2≤2^2047).trans (by exact_mod_cast full))
    have rank := FixedRatioRankGeometry.rank_window (w:=w) (Nat.mul_pos pp.pos qp.pos)
      (by rcases width with rfl|rfl <;> norm_num [QuotientStripFixedRationalPrimeBand.radius])
      (by rcases width with rfl|rfl <;> simp only [QuotientStripFixedRationalPrimeBand.radius,Nat.cast_ofNat] <;> linarith only [large])
    have s2 : (Real.sqrt (q:ℝ))^2=q := Real.sq_sqrt (by positivity)
    have root : Real.sqrt (24*((p*q:ℕ):ℝ))=4*Real.sqrt (q:ℝ)*A :=
      (Real.sqrt_eq_iff_eq_sq (by positivity) (by dsimp [A]; positivity)).mpr (by
        push_cast
        rw [mul_pow,mul_pow,s2,A2]
        ring)
    dsimp only at rank ⊢
    rw [root,show 3*(p:ℝ)+2*q-4*Real.sqrt q*A=2*(Real.sqrt q-A)^2 by nlinarith only [s2,A2]] at rank
    exact rank
  exact cell_gap (by positivity : (0:ℝ)<2^512) away apart (abs_nonneg _) x z movement (ranks h₁).2 (ranks h₂).1

/-- Each guess can match at most two integer cell indices when any two
observed matching ranks in cells two or more steps apart differ by >2e. -/
theorem list_cells {J C e : ℕ} (guesses : Finset ℤ) (observed : ℕ → Finset ℤ)
    (separation : ∀ {a b x y}, a∈Ico J C → b∈Ico J C → a+2≤b →
      x∈observed a → y∈observed b → (2*e:ℕ)<y-x) :
    C-J-2*guesses.card ≤ ((Ico J C).filter (fun j => ∀ g∈guesses, ∀ x∈observed j, (e:ℤ)< |x-g|)).card := by
  classical
  let cells (g : ℤ) := (Ico J C).filter fun j => ∃ x∈observed j, |x-g|≤(e:ℤ)
  have cap (g : ℤ) : (cells g).card≤2 := by
    rcases (cells g).eq_empty_or_nonempty with empty|nonempty
    · simp [empty]
    let a := (cells g).min' nonempty
    have am : a∈cells g := min'_mem _ _
    obtain ⟨ai,x,xm,near⟩ := mem_filter.mp am
    have sub : cells g⊆Icc a (a+1) := by
      intro b bm
      have ab : a≤b := min'_le _ _ bm
      obtain ⟨bi,y,ym,also⟩ := mem_filter.mp bm
      have bcap : b≤a+1 := by
        by_contra! far
        have sep := separation ai bi (by omega) xm ym
        obtain ⟨low,_⟩ := abs_le.mp near
        obtain ⟨_,high⟩ := abs_le.mp also
        push_cast at sep
        omega
      exact mem_Icc.mpr ⟨ab,bcap⟩
    exact (card_le_card sub).trans_eq (by rw [Nat.card_Icc]; omega)
  have rejected := card_biUnion_le_card_mul guesses cells 2 (fun g _ => cap g)
  have all : Ico J C ⊆ guesses.biUnion cells ∪
      ((Ico J C).filter (fun j => ∀ g∈guesses, ∀ x∈observed j,(e:ℤ)< |x-g|)) := by
    intro j jm
    by_cases ok : ∀ g∈guesses, ∀ x∈observed j,(e:ℤ)< |x-g|
    · exact mem_union_right _ (mem_filter.mpr ⟨jm,ok⟩)
    · push_neg at ok
      obtain ⟨g,gm,x,xm,close⟩ := ok
      exact mem_union_left _ (mem_biUnion.mpr ⟨g,gm,mem_filter.mpr ⟨jm,x,xm,close⟩⟩)
  have total := (card_le_card all).trans (card_union_le ..)
  rw [Nat.card_Ico] at total
  omega

end PrimeFactors.FixedRatioListPacking
