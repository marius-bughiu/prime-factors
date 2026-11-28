import PrimeFactors.ChebyshevPrimeSample
import PrimeFactors.QuotientStripMultiplierSupport
import PrimeFactors.QuotientStripSlopeRestart

/-!
# How many balanced coprime multipliers remain

The multiplier filter retains a product if it has a coprime factor pair
`b ≤ a ≤ 2b`. A large prime `b` times an even number `2s` with `s<b`
uniquely determines both coordinates. A finite Chebyshev estimate supplies
enough choices for the large prime without any prime-distribution premise.
-/

namespace PrimeFactors.QuotientStripSupportPopulation

open Finset ChebyshevPrimePowers

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

/-- Distinct primes in the half-open interval (x,n]. -/
noncomputable def primesIn (x n : ℕ) := (Ioc x n).filter Nat.Prime

private theorem mem_primes {x n p : ℕ} : p∈primesIn x n ↔ x<p ∧ p≤n ∧ p.Prime := by
  simp only [primesIn,mem_filter,mem_Ioc,and_assoc]

attribute [local irreducible] primesIn

/-- In the ratio of prime-power lcms, only small primes and newly introduced
primes can increase their contributions. -/
theorem lcm_cut {x n t : ℕ} (np : 0<n) (before : x≤n) (square : n≤t^2) :
    L n≤L x*n^(t+(primesIn x n).card) := by
  let S := (range (n+1)).filter Nat.Prime
  let old := (range (x+1)).filter Nat.Prime
  have memS {p : ℕ} : p∈S ↔ p≤n ∧ p.Prime := by simp only [S,mem_filter,mem_range,Nat.lt_succ_iff]
  have memOld {p : ℕ} : p∈old ↔ p≤x ∧ p.Prime := by simp only [old,mem_filter,mem_range,Nat.lt_succ_iff]
  have subset : old⊆S := fun p h => memS.mpr ⟨(memOld.mp h).1.trans before,(memOld.mp h).2⟩
  have unchanged : ∏ p∈S, p^Nat.log p x=L x := by
    change _=∏ p∈old, p^Nat.log p x
    apply (prod_subset subset ?_).symm
    intro p hp hn
    have above : x<p := by
      by_contra! oldp
      exact hn (memOld.mpr ⟨oldp,(memS.mp hp).2⟩)
    simp [Nat.log_of_lt above]
  have point (p : ℕ) (hp : p∈S) :
      p^Nat.log p n≤p^Nat.log p x * (if p≤t then n else 1) * (if x<p then n else 1) := by
    obtain ⟨upto,prime⟩ := memS.mp hp
    have cap := Nat.pow_log_le_self p np.ne'
    have nonzero := pow_pos prime.pos (Nat.log p x)
    by_cases small : p≤t
    · have extra : 0<(if x<p then n else 1) := by split <;> omega
      exact cap.trans ((Nat.le_mul_of_pos_left _ nonzero).trans
        (by rw [if_pos small]; exact Nat.le_mul_of_pos_right _ extra))
    rw [if_neg small,mul_one]
    by_cases fresh : x<p
    · simpa only [if_pos fresh] using cap.trans (Nat.le_mul_of_pos_left _ nonzero)
    · have oldp : 1≤Nat.log p x := Nat.le_log_of_pow_le prime.one_lt (by simpa using le_of_not_gt fresh)
      have bound := square.trans_lt (Nat.pow_lt_pow_left (lt_of_not_ge small) (by decide : 2≠0))
      have hlog : Nat.log p n=1 := Nat.log_eq_of_pow_le_of_lt_pow (by simpa using upto) bound
      rw [hlog,pow_one,if_neg fresh,mul_one]
      simpa only [pow_one] using Nat.pow_le_pow_right prime.pos oldp
  have bound := prod_le_prod' point
  have fresh : S.filter (fun p => x<p) = primesIn x n := by
    ext p
    simp only [mem_filter,memS,mem_primes]
    tauto
  have small : (S.filter (fun p => p≤t)).card≤t := by
    have sub : S.filter (fun p => p≤t) ⊆ Icc 1 t := by
      intro p hp
      exact mem_Icc.mpr ⟨(memS.mp (mem_filter.mp hp).1).2.pos,(mem_filter.mp hp).2⟩
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card sub
  simp only [prod_mul_distrib] at bound
  rw [unchanged,←prod_filter (s:=S) (fun p => p≤t) (fun _ => n),
    ←prod_filter (s:=S) (fun p => x<p) (fun _ => n),fresh,prod_const,prod_const,mul_assoc,←pow_add] at bound
  exact bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right np (Nat.add_le_add_right small _)))

/-- The prime count in (2^339,2^340] is obtained entirely from finite integer
Chebyshev bounds already proved in this library. -/
theorem prime_count : 2^330<(primesIn (2^339) (2^340)).card := by
  let C := (primesIn (2^339) (2^340)).card
  let m := 2^340/30
  have lo := (lower m).trans (Nat.mul_le_mul_left _ (L_mono (show 30*m≤2^340 by decide +kernel)))
  have hi := ChebyshevPrimeSample.upper L L_mono (fun _ h => L_crude h) step 7 (2^339) (by decide +kernel)
  have cut := lcm_cut (x:=2^339) (n:=2^340) (t:=2^170) (by positivity) (by decide +kernel) (by decide +kernel)
  have combined : 2^(39*m)≤2^(32768+ChebyshevPrimeSample.budget 7 (2^339)+340*(2^170+C)) := calc
    _ ≤ 2^32768*L (2^340) := lo
    _ ≤ 2^32768*(L (2^339)*(2^340)^(2^170+C)) := Nat.mul_le_mul_left _ cut
    _ ≤ 2^32768*(2^(ChebyshevPrimeSample.budget 7 (2^339))*(2^340)^(2^170+C)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hi)
    _ = _ := by rw [←pow_mul,←pow_add,←pow_add,Nat.add_assoc]
  have exponents := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp combined
  have slack : 32768+ChebyshevPrimeSample.budget 7 (2^339)+340*(2^170+2^330)<39*m := by decide +kernel
  change 2^330<C
  omega

/-- For each large prime b, the even partner starts at the first even integer
above b and increases by two. -/
def halfPartner (b i : ℕ) := b/2+1+i

noncomputable def products (count : ℕ) : Finset ℕ :=
  ((primesIn (2^339) (2^340)) ×ˢ range count).image (fun v => (2*halfPartner v.1 v.2)*v.1)

private theorem larger_prime {b s c : ℕ} (hp : b.Prime) (two : 2<b)
    (sp : 0<s) (sc : s<c) (dvd : b∣(2*s)*c) : b≤c := by
  by_contra! tooBig
  rcases hp.dvd_mul.mp dvd with left|right
  · rcases hp.dvd_mul.mp left with h|h
    · exact (not_le_of_gt two) (Nat.le_of_dvd (by decide : 0<2) h)
    · exact (not_le_of_gt (sc.trans tooBig)) (Nat.le_of_dvd sp h)
  · exact (not_le_of_gt tooBig) (Nat.le_of_dvd (sp.trans sc) right)

/-- The prime is uniquely recoverable as the largest prime divisor. -/
theorem unique_pair {b c s t : ℕ} (bp : b.Prime) (cp : c.Prime) (bl : 2<b) (cl : 2<c)
    (sp : 0<s) (sb : s<b) (tp : 0<t) (tc : t<c) (same : (2*s)*b=(2*t)*c) :
    b=c ∧ s=t := by
  have bc := larger_prime bp bl tp tc (same ▸ dvd_mul_left b (2*s))
  have cb := larger_prime cp cl sp sb (same.symm ▸ dvd_mul_left c (2*t))
  obtain rfl := le_antisymm bc cb
  exact ⟨rfl,by have eqn := Nat.eq_of_mul_eq_mul_right bp.pos same; omega⟩

private theorem half_bounds {b i : ℕ} (mem : b∈primesIn (2^339) (2^340)) (il : i<2^338) :
    2<b ∧ 0<halfPartner b i ∧ halfPartner b i<b ∧ b<2*halfPartner b i := by
  have low := (mem_primes.mp mem).1
  unfold halfPartner
  omega

private theorem image_count (P : Finset ℕ) (count : ℕ)
    (primes : ∀ b∈P, b.Prime ∧ 2<b)
    (halves : ∀ b∈P, ∀ i<count, 0<halfPartner b i ∧ halfPartner b i<b) :
    ((P ×ˢ range count).image (fun v => (2*halfPartner v.1 v.2)*v.1)).card = P.card*count := by
  rw [Finset.card_image_of_injOn,Finset.card_product,Finset.card_range]
  intro x hx y hy same
  obtain ⟨xb,xi⟩ := mem_product.mp hx
  obtain ⟨yb,yi⟩ := mem_product.mp hy
  obtain ⟨xpr,xb2⟩ := primes _ xb
  obtain ⟨ypr,yb2⟩ := primes _ yb
  obtain ⟨xsp,xsb⟩ := halves _ xb _ (mem_range.mp xi)
  obtain ⟨ysp,ysb⟩ := halves _ yb _ (mem_range.mp yi)
  obtain ⟨bc,st⟩ := unique_pair xpr ypr xb2 yb2 xsp xsb ysp ysb same
  apply Prod.ext bc
  unfold halfPartner at st
  rw [bc] at st
  exact Nat.add_left_cancel st

theorem products_count {count : ℕ} (cap : count≤2^338) :
    (products count).card=(primesIn (2^339) (2^340)).card*count := by
  apply image_count
  · intro b hb
    obtain ⟨lo,_,prime⟩ := mem_primes.mp hb
    exact ⟨prime,by omega⟩
  · intro b hb i hi
    obtain ⟨_,sp,sb,_⟩ := half_bounds hb (hi.trans_le cap)
    exact ⟨sp,sb⟩

private theorem pair_coprime {b s : ℕ} (prime : b.Prime) (bl : 2<b) (sp : 0<s) (sb : s<b) :
    (2*s).Coprime b := by
  apply Nat.Coprime.symm
  apply prime.coprime_iff_not_dvd.mpr
  intro dvd
  rcases prime.dvd_mul.mp dvd with lt|rt
  · exact (not_le_of_gt bl) (Nat.le_of_dvd (by decide : 0<2) lt)
  · exact (not_le_of_gt sb) (Nat.le_of_dvd sp rt)

theorem product_witness {count k : ℕ} (cap : count≤2^338) (mem : k∈products count) :
    ∃ a b : ℕ, a*b=k ∧ b<a ∧ a≤2*b ∧ a.Coprime b ∧ 2^339<b ∧ b≤2^340 ∧ a≤b+2*count := by
  obtain ⟨⟨b,i⟩,pair,eqn⟩ := mem_image.mp mem
  obtain ⟨prime,ib⟩ := mem_product.mp pair
  change b∈primesIn (2^339) (2^340) at prime
  change i∈range count at ib
  have il := mem_range.mp ib
  obtain ⟨bl,sp,sb,ab⟩ := half_bounds prime (il.trans_le cap)
  obtain ⟨min,max,pr⟩ := mem_primes.mp prime
  exact ⟨2*halfPartner b i,b,eqn,ab,by omega,pair_coprime pr bl sp sb,min,max,
    by unfold halfPartner; omega⟩

theorem population : 2^668<(products (2^338)).card := by
  rw [products_count le_rfl,show (2:ℕ)^668=2^330*2^338 by decide +kernel]
  exact Nat.mul_lt_mul_of_pos_right prime_count (by positivity)

open QuotientStripMultiplierSupport

private theorem multiplier_bounds {a b k : ℕ} (wt : a*b=k) (ba : b<a) (ab : a≤2*b)
    (low : 2^339<b) (cap : b≤2^340) : 1≤k ∧ k≤2^682 := by
  have bp : 0<b := by omega
  have both := Nat.mul_le_mul (ab.trans (Nat.mul_le_mul_left 2 cap)) cap
  exact ⟨wt ▸ Nat.mul_pos (bp.trans ba) bp,wt ▸ both.trans (by decide +kernel)⟩

/-- The cube-root cap of a 2,048-bit input is large enough for these products. -/
theorem cube_cap {n r : ℕ} (lo : 2^2047≤n) (cube : n<(r+1)^3) : 2^682≤r := by
  by_contra! small
  have bound := Nat.pow_le_pow_left (show r+1≤2^682 by omega) 3
  have below : ((2:ℕ)^682)^3≤2^2047 := by decide +kernel
  omega

theorem primitive_population {r : ℕ} (cap : 2^682≤r) : 2^668<(primitiveSupport r).card := by
  apply population.trans_le (card_le_card ?_)
  intro k mem
  obtain ⟨a,b,wt,ba,ab,co,bl,bu,_⟩ := product_witness le_rfl mem
  obtain ⟨kp,kr⟩ := multiplier_bounds wt ba ab bl bu
  exact mem_primitiveSupport.mpr ⟨kp,kr.trans cap,a,b,wt,ba.le,ab,co⟩

/-- Multipliers for which a single coprime allocation passes both public
product-width inequalities of the narrow-window theorem. -/
noncomputable def widthSupport (n r l u : ℕ) (gap : ℕ := r+1) : Finset ℕ := by
  classical
  exact (primitiveSupport r).filter (fun k => ∃ a b : ℕ, a*b=k ∧ b≤a ∧ a≤2*b ∧ a.Coprime b ∧
    a*l^2≤b*n+gap*l ∧ b*n≤a*u^2+gap*u)

/-- On the stated width range, over 2^666 distinct multipliers survive both
necessary inequalities, even without their positive gap allowances. -/
theorem width_population {n r l : ℕ} (lo : 2^2047≤n) (cap : 2^682≤r)
    (width : 400*l^2≤289*n) (gap : ℕ := r+1) : 2^666<(widthSupport n r l n.sqrt gap).card := by
  classical
  have many : 2^666<(products (2^336)).card := by
    rw [products_count (by decide +kernel),show (2:ℕ)^666=2^330*2^336 by decide +kernel]
    exact Nat.mul_lt_mul_of_pos_right prime_count (by positivity)
  apply many.trans_le (card_le_card ?_)
  intro k mem
  obtain ⟨a,b,wt,ba,ab,co,bl,bu,narrow⟩ := product_witness (by decide +kernel : 2^336≤2^338) mem
  obtain ⟨kp,kr⟩ := multiplier_bounds wt ba ab bl bu
  have coeff : 289*a≤400*b := by omega
  have left : a*l^2≤b*n := by
    apply Nat.le_of_mul_le_mul_left (c:=400) _ (by decide)
    nlinarith only [Nat.mul_le_mul_left a width,Nat.mul_le_mul_right n coeff]
  have root : 2^1023≤n.sqrt := Nat.le_sqrt'.mpr ((by decide +kernel : ((2:ℕ)^1023)^2≤2^2047).trans lo)
  have near := Nat.lt_succ_sqrt' n
  have pred : n≤n.sqrt^2+2*n.sqrt := by nlinarith only [near]
  have compare : 2*b*n.sqrt≤n.sqrt^2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right n.sqrt (show 2*b≤n.sqrt by omega)
  have right : b*n≤a*n.sqrt^2 := by
    have h := Nat.mul_le_mul_left b pred
    have next : b+1≤a := ba
    nlinarith only [h,compare,Nat.mul_le_mul_right (n.sqrt^2) next]
  exact mem_filter.mpr ⟨mem_primitiveSupport.mpr ⟨kp,kr.trans cap,a,b,wt,ba.le,ab,co⟩,
    a,b,wt,ba.le,ab,co,left.trans (Nat.le_add_right ..),right.trans (Nat.le_add_right ..)⟩

private theorem square_width {n l : ℕ} (bound : (l:ℝ)≤17*Real.sqrt n/20) : 400*l^2≤289*n := by
  have hi : 20*(l:ℝ)≤17*Real.sqrt n := by linarith only [bound]
  have sq := pow_le_pow_left₀ (by positivity : (0:ℝ)≤20*l) hi 2
  exact_mod_cast (show 400*(l:ℝ)^2≤289*n by nlinarith only [sq,Real.sq_sqrt (by positivity : 0≤(n:ℝ))])

/-- The ordinary balanced lower endpoint satisfies the width condition
throughout the entire 2,048-bit range. -/
theorem ordinary_population {n r : ℕ} (lo : 2^2047≤n) (cube : n<(r+1)^3) (gap : ℕ := r+1) :
    2^666<(widthSupport n r (QuotientStripScheduleCost.first n) n.sqrt gap).card :=
  width_population lo (cube_cap lo cube) (square_width (QuotientStripSlopeRestart.original_fits lo)) gap

/-- Specialization at the strongest 1,024-bit partner clip on its qualifying
public product range. No knowledge of either prime is needed to state the bound. -/
theorem clipped_population {n r : ℕ} (lo : 2^2047≤n) (cube : n<(r+1)^3)
    (cut : 400*n≤289*(2^1024-4)^2) (gap : ℕ := r+1) :
    2^666<(widthSupport n r (QuotientStripSlopeRestart.clippedStart n (2^1024-1)) n.sqrt gap).card :=
  width_population lo (cube_cap lo cube) (square_width (QuotientStripSlopeRestart.clipped_fits lo cut le_rfl)) gap

/-- The extra column test used by the heap rounds the upper bound on the
larger prime down before multiplying it by b. -/
def roundedGuard (n l gap a b : ℕ) : Prop := a*l≤b*(n/l)+gap

/-- Every actual allocation at a square row satisfies the rounded guard as
soon as its smaller prime is at least l and its half-trace gap is bounded. -/
theorem allocation_rounded {p q a b k z d l gap : ℕ}
    (wt : a*b=k) (trace : z=a*p+b*q) (row : QuotientStripGlobalSquare.Row (p*q) k z d)
    (pos : 0<l) (lower : l≤p) (diff : d≤gap) : roundedGuard (p*q) l gap a b := by
  have qcap : q≤p*q/l := (Nat.le_div_iff_mul_le pos).mpr (by
    simpa only [Nat.mul_comm q] using Nat.mul_le_mul_right q lower)
  exact (Nat.mul_le_mul_left a lower).trans ((allocation_gap wt trace row).1.trans
    (Nat.add_le_add (Nat.mul_le_mul_left b qcap) diff))

/-- A common witness satisfies the cross-multiplied bounds and the extra
rounded guard on every true row in the Lehman window. -/
theorem lehman_rounded_allocation {p q k z d r l u : ℕ} (hp : p.Prime) (hq : q.Prime)
    (order : p<q) (ratio : q≤2*p) (rlo : 5≤r) (cube : r^3≤p*q) (top : p*q<(r+1)^3)
    (lp : 0<l) (low : l≤p) (hi : p≤u) (win : Window (p*q) r k z)
    (row : QuotientStripGlobalSquare.Row (p*q) k z d) :
    ∃ a b : ℕ, a*b=k ∧ z=a*p+b*q ∧ b≤a ∧ a≤2*b ∧
      a*l^2≤b*(p*q)+(r+1)*l ∧ b*(p*q)≤a*u^2+(r+1)*u ∧
      roundedGuard (p*q) l (r+1) a b ∧ ((z^2).Coprime k → a.Coprime b) := by
  obtain ⟨a,b,wt,tr,ba,ab,left,right,co⟩ := lehman_allocation hp hq order ratio rlo cube top low hi win row
  exact ⟨a,b,wt,tr,ba,ab,left,right,allocation_rounded wt tr row lp low (cuberoot_gap top win row),co⟩

/-- Starting from a zero-gap witness, rounding down n/l loses less than b.
Thus a gap allowance as large as b protects the multiplier. -/
theorem rounded_of_zero {n a b l : ℕ} (lp : 0<l) (left : a*l^2≤b*n) :
    roundedGuard n l b a b := by
  have division := Nat.lt_mul_div_succ n lp
  change a*l≤b*(n/l)+b
  apply Nat.le_of_mul_le_mul_right (c:=l) _ lp
  have h := Nat.mul_le_mul_left b division.le
  nlinarith only [left,h]

/-- The simultaneous primitive-column support at all three heap inequalities. -/
noncomputable def roundedSupport (n r l u : ℕ) : Finset ℕ := by
  classical
  exact (primitiveSupport r).filter (fun k => ∃ a b : ℕ, a*b=k ∧ b≤a ∧ a≤2*b ∧ a.Coprime b ∧
    a*l^2≤b*n+(r+1)*l ∧ b*n≤a*u^2+(r+1)*u ∧ roundedGuard n l (r+1) a b)

theorem zero_subset_rounded {n r l u : ℕ} (lp : 0<l) :
    widthSupport n r l u 0 ⊆ roundedSupport n r l u := by
  classical
  intro k hk
  obtain ⟨prim,a,b,wt,ba,ab,co,left,right⟩ := mem_filter.mp hk
  simp only [zero_mul,add_zero] at left right
  obtain ⟨kp,kr,_⟩ := mem_primitiveSupport.mp prim
  have ap := Nat.pos_of_mul_pos_right (wt ▸ kp)
  have br : b≤r := (Nat.le_mul_of_pos_left b ap).trans (wt ▸ kr)
  have pass := rounded_of_zero lp left
  change a*l≤b*(n/l)+b at pass
  exact mem_filter.mpr ⟨prim,a,b,wt,ba,ab,co,left.trans (Nat.le_add_right ..),
    right.trans (Nat.le_add_right ..),pass.trans (Nat.add_le_add_left (Nat.le_succ_of_le br) _)⟩

/-- The extra floor division in the heap preserves the full lower bound. -/
theorem rounded_population {n r l : ℕ} (lo : 2^2047≤n) (cap : 2^682≤r)
    (lp : 0<l) (width : 400*l^2≤289*n) : 2^666<(roundedSupport n r l n.sqrt).card :=
  (width_population lo cap width 0).trans_le (card_le_card (zero_subset_rounded lp))

theorem rounded_ordinary {n r : ℕ} (lo : 2^2047≤n) (cube : n<(r+1)^3) :
    2^666<(roundedSupport n r (QuotientStripScheduleCost.first n) n.sqrt).card := by
  apply (ordinary_population lo cube 0).trans_le (card_le_card (zero_subset_rounded ?_))
  unfold QuotientStripScheduleCost.first
  omega

theorem rounded_clipped {n r : ℕ} (lo : 2^2047≤n) (cube : n<(r+1)^3)
    (cut : 400*n≤289*(2^1024-4)^2) :
    2^666<(roundedSupport n r (QuotientStripSlopeRestart.clippedStart n (2^1024-1)) n.sqrt).card := by
  apply (clipped_population lo cube cut 0).trans_le (card_le_card (zero_subset_rounded ?_))
  exact lt_of_lt_of_le (by decide : 0<2^1023) ((le_max_right ..).trans (le_max_right ..))

end PrimeFactors.QuotientStripSupportPopulation
