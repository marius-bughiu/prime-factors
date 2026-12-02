import PrimeFactors.ProductDependentNinthPrefix
import PrimeFactors.NinthStoppingPrimeFrequency

/-! # Mean width-selection depth in two separated prime intervals

Only the modulo-128 endpoint estimates are needed. At higher powers of two,
all qualifying second primes for fixed first prime lie in one integer class. -/

namespace PrimeFactors.NinthSelectorMean

open Finset LastGridPrimeFrequency JointDyadicPrimeFrequency ProductDependentNinthPrefix NinthPrefixRefinement
open private PrimeFactors.LastGridPrimeFrequency.class_error PrimeFactors.LastGridPrimeFrequency.tolerance
  PrimeFactors.LastGridPrimeFrequency.sizes PrimeFactors.LastGridPrimeFrequency.center_pos from PrimeFactors.LastGridPrimeFrequency
open private PrimeFactors.JointDyadicPrimeFrequency.unit PrimeFactors.JointDyadicPrimeFrequency.loc from PrimeFactors.JointDyadicPrimeFrequency
open private PrimeFactors.NinthStoppingPrimeFrequency.disjoint from PrimeFactors.NinthStoppingPrimeFrequency

set_option exponentiation.threshold 4096
set_option maxRecDepth 4096

noncomputable def level (N : ℕ) := (depth N).getD 0
private def hit (m N : ℕ) := if N%m=9 then 1 else 0

private theorem properties {N : ℕ} (positive : 0<N) (small : N<2^2048) :
    level N≤2042 ∧ ∀ j<level N,N%width j=9 := by
  cases e : depth N with
  | none => simp [level,e]
  | some k =>
    have spec:=depth_spec.mp e
    have lg:= (Nat.log2_lt positive.ne').mpr small
    simp only [level,e,Option.getD_some]
    exact ⟨by omega,spec.2.2⟩

private theorem coarse_point {N : ℕ} (nz : 0<N) (small : N<2^2048) (no : N%128≠9) :
    level N≤hit 64 N := by
  have lows:=(properties nz small).2
  have one : level N≤1 := by by_contra! bad; exact no (lows 1 bad)
  unfold hit; split_ifs with h
  · exact one
  · by_contra! bad; exact h (lows 0 bad)

private theorem deep_point {N : ℕ} (nz : 0<N) (small : N<2^2048) :
    level N≤11+4*hit (2^17) N+7*hit (2^21) N+2042*hit (2^28) N := by
  obtain ⟨cap,lows⟩:=properties nz small
  have a : 11<level N → N%2^17=9 := lows 11
  have b : 15<level N → N%2^21=9 := lows 15
  have c : 22<level N → N%2^28=9 := lows 22
  unfold hit; split_ifs <;> omega

attribute [local irreducible] band

private theorem density {r : ℝ} (right : Endpoints true r) (x : U) : W≤50000*(band true x).card := by
  have err:=(abs_le.mp (PrimeFactors.LastGridPrimeFrequency.class_error right x)).1
  have inc:=WideResiduePrimeSupply.increment_lower (PrimeFactors.LastGridPrimeFrequency.sizes true).1
    (PrimeFactors.LastGridPrimeFrequency.sizes true).2
  change (W:ℝ)/710≤_ at inc
  change -(0.00107 * (WideResiduePrimeSupply.increment (start true) W/64))≤
    ((band true x).card:ℝ) - WideResiduePrimeSupply.increment (start true) W/64 at err
  have algebra (t i v : ℝ) (tp : 0≤t) (hi : t/710 ≤ i) (hv : -(0.00107*(i/64))≤v-i/64) : t≤50000*v := by linarith
  exact_mod_cast algebra W _ _ (Nat.cast_nonneg W) inc err

private theorem sparse {r : ℝ} (right : Endpoints true r) (x : U) {m scale p : ℕ}
    (cop : m.Coprime p) (numerical : 50000*(scale*((start true+W)/m+1-start true/m))≤W) :
    scale*((band true x).filter (fun q=>p*q%m=9)).card≤(band true x).card := by
  let A:=start true
  let S:=(band true x).filter (fun q=>p*q%m=9)
  have sparse : S.card≤(Icc (A/m) ((A+W)/m)).card := by
    apply card_le_card_of_injOn (fun q=>q/m)
    · intro q hq
      have h:=WideResiduePrimeSupply.mem_band.mp (show q∈WideResiduePrimeSupply.inBand 128 x.val.val A W from by simpa only [band,A] using (mem_filter.mp hq).1)
      exact mem_Icc.mpr ⟨Nat.div_le_div_right h.2.2.1.le,Nat.div_le_div_right h.2.2.2⟩
    · intro q hq z hz e
      have cong : p*q≡p*z [MOD m] := (mem_filter.mp hq).2.trans (mem_filter.mp hz).2.symm
      have same := Nat.ModEq.cancel_left_of_coprime cop cong
      change q%m=z%m at same
      exact (Nat.div_add_mod q m).symm.trans (by rw [show q/m=z/m from e,same,Nat.div_add_mod])
  rw [Nat.card_Icc] at sparse
  have bound := (Nat.mul_le_mul_left 50000 (Nat.mul_le_mul_left scale sparse)).trans numerical
  have den:=density right x
  change scale*S.card≤_; omega

private theorem combine {D H a b c : ℕ} (h : D≤H*11+4*a+7*b+2042*c)
    (aa : 2*a≤H) (bb : 32*b≤H) (cc : 4096*c≤H) : D≤14*H := by
  linarith only [h,aa,bb,cc,Nat.zero_le H]

private theorem aggregate (S : Finset ℕ) (p : ℕ)
    (bounds : ∀ q∈S, 0<p*q ∧ p*q<2^2048)
    (h17 : 2*(S.filter (fun q=>p*q%2^17=9)).card≤S.card)
    (h21 : 32*(S.filter (fun q=>p*q%2^21=9)).card≤S.card)
    (h28 : 4096*(S.filter (fun q=>p*q%2^28=9)).card≤S.card) :
    ∑ q∈S,level (p*q)≤14*S.card := by
  have tick (m : ℕ) : ∑ q∈S,hit m (p*q)=(S.filter fun q=>p*q%m=9).card := by simp [hit,sum_boole]
  have bound := sum_le_sum (s:=S) fun q hq=>deep_point (bounds q hq).1 (bounds q hq).2
  simp only [sum_add_distrib,←mul_sum,tick,sum_const,smul_eq_mul] at bound
  exact combine bound h17 h21 h28

/-- Divide the band endpoints by factoring out the modulus. The constant
comparison is then linear in the quotient, independently of its bit length. -/
private theorem spacing_budget {m s u : ℕ} (hm : m=65536*s) (mp : 0<m) (hx : X=m*u) (hu : 2≤u) :
    50000*(s*((start true+W)/m+1-start true/m))≤W := by
  change 50000*(s*((13*X+3*X)/m+1-13*X/m))≤3*X
  have low : 13*X=m*(13*u) := by rw [hx]; ring
  have high : 13*X+3*X=m*(16*u) := by rw [hx]; ring
  rw [high,low,Nat.mul_div_cancel_left _ mp,Nat.mul_div_cancel_left _ mp,hx,hm]
  rw [show 16*u+1-13*u=3*u+1 by omega]
  calc 50000*(s*(3*u+1)) = (50000*(3*u+1))*s := by ring
       _ ≤ (3*65536*u)*s := Nat.mul_le_mul_right _ (by omega)
       _ = _ := by ring

private theorem checkpoint {t s : ℕ} (scale : 2^t=65536*s) (small : t<1020) :
    50000*(s*((start true+W)/2^t+1-start true/2^t))≤W := by
  apply spacing_budget (u:=2^(1020-t)) scale (Nat.two_pow_pos t)
  · change 2^1020=2^t*2^(1020-t)
    rw [←pow_add,show t+(1020-t)=1020 by omega]
  · exact Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤1020-t)

private theorem row {r : ℝ} (right : Endpoints true r) (x : U) (p : ℕ) (po : Odd p)
    (bounds : ∀ q∈band true x,0<p*q ∧ p*q<2^2048) :
    ∑ q∈band true x,level (p*q)≤14*(band true x).card := by
  apply aggregate _ _ bounds
  · exact sparse right x (po.coprime_two_left.pow_left 17) (checkpoint (by decide) (by decide))
  · exact sparse right x (po.coprime_two_left.pow_left 21) (checkpoint (by decide) (by decide))
  · exact sparse right x (po.coprime_two_left.pow_left 28) (checkpoint (by decide) (by decide))

private def charge (c : Cell) :=
  let n:=residue c.1*residue c.2
  if n%128=9 then 14 else hit 64 n

private theorem total_charge : (∑ c∈eligible,charge c)=960 := by
  have each : ∀ a : Fin 64, (∑ b : Fin 64, if (residue a*residue b)%8=1 then charge (a,b) else 0)=15 := by decide +kernel
  rw [eligible, sum_filter, ←univ_product_univ, sum_product]
  simp only [each, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

private theorem cell {r : ℝ} (right : Endpoints true r) (c : Cell) (hc : c∈eligible) :
    (∑ z∈rectangle c,level (z.1*z.2))≤charge c*(rectangle c).card := by
  let P:=band false (PrimeFactors.JointDyadicPrimeFrequency.unit c.1)
  let Q:=band true (PrimeFactors.JointDyadicPrimeFrequency.unit c.2)
  let n:=residue c.1*residue c.2
  have sizes {p q : ℕ} (hp : p∈P) (hq : q∈Q) : 0<p*q ∧ p*q<2^2048 := by
    have ins : (p,q)∈population eligible := mem_biUnion.mpr ⟨c,hc,mem_product.mpr ⟨hp,hq⟩⟩
    have fs:=JointDyadicPrimeFrequency.full_size ins
    exact ⟨(by positivity : 0<2^2047).trans_le fs.2.2.2.1,fs.2.2.2.2⟩
  by_cases nine : n%128=9
  · change (∑ z∈P×ˢQ,level (z.1*z.2))≤(if n%128=9 then 14 else hit 64 n)*(P×ˢQ).card
    rw [if_pos nine,sum_product,card_product]
    calc _ ≤ ∑ _p∈P,14*Q.card := by
              apply sum_le_sum
              intro p hp
              have low:=(PrimeFactors.JointDyadicPrimeFrequency.loc.mp hp).2.1
              have odd : Odd p := Nat.odd_iff.mpr (by dsimp only [residue] at low; omega)
              exact row right _ p odd (fun _ hq=>sizes hp hq)
         _ = _ := by simp; ring
  · have per {z : ℕ×ℕ} (hz : z∈rectangle c) : level (z.1*z.2)≤charge c := by
      obtain ⟨hp,hq⟩:=(mem_product.mp (show z∈P×ˢQ from hz))
      have pc:=(PrimeFactors.JointDyadicPrimeFrequency.loc.mp hp).2.1
      have qc:=(PrimeFactors.JointDyadicPrimeFrequency.loc.mp hq).2.1
      have eq : (z.1*z.2)%128=n%128 := by rw [Nat.mul_mod,pc,qc]
      have lower : (z.1*z.2)%64=n%64 := (show z.1*z.2≡n [MOD 128] from eq).of_dvd (by decide)
      have b:=sizes hp hq
      change _ ≤ if n%128=9 then 14 else hit 64 n
      rw [if_neg nine]
      simpa only [hit,lower] using coarse_point b.1 b.2 (eq ▸ nine)
    exact (sum_le_sum (fun z hz=>per hz)).trans_eq (by simp [Nat.mul_comm])

/-- Mean public refinement depth and mean number of supplied low-menu
parities, over the full specified prime population. The two analytic inputs
concern only the endpoints at modulus 128. -/
theorem mean {l r : ℝ} (left : Endpoints false l) (right : Endpoints true r) :
    let S:=population eligible
    let D:=∑ z∈S,level (z.1*z.2)
    let Q:=∑ z∈S,(lowMenu (level (z.1*z.2))).card
    0<S.card ∧ (D:ℝ)/S.card<0.942 ∧ (Q:ℝ)/S.card<6.884 := by
  let S:=population eligible
  let D:=∑ z∈S,level (z.1*z.2)
  let Q:=∑ z∈S,(lowMenu (level (z.1*z.2))).card
  let Z:=center false*center true
  have zp:=mul_pos (PrimeFactors.LastGridPrimeFrequency.center_pos false) (PrimeFactors.LastGridPrimeFrequency.center_pos true)
  change 0<Z at zp
  have total := transfer left right eligible
  have count : eligible.card=1024 := by decide +kernel
  rw [count] at total
  change (1024:ℝ)*(0.99808*Z)≤S.card ∧ _ at total
  have pos : (0:ℝ)<S.card := lt_of_lt_of_le (by positivity) total.1
  have bd : D≤∑ c∈eligible,charge c*(rectangle c).card := by
    dsimp only [D,S,population]
    rw [sum_biUnion (fun a _ b _ ne=>PrimeFactors.NinthStoppingPrimeFrequency.disjoint ne)]
    exact sum_le_sum (fun c hc=>cell right c hc)
  have upper (c : Cell) : ((rectangle c).card:ℝ)≤1.001921*Z := by
    simpa only [population,singleton_biUnion,card_singleton,Nat.cast_one,one_mul] using (transfer left right {c}).2
  have sumU := sum_le_sum (s:=eligible) fun c _=>mul_le_mul_of_nonneg_left (upper c) (Nat.cast_nonneg (charge c) (α:=ℝ))
  have weights := total_charge
  rw [←sum_mul,←Nat.cast_sum,weights] at sumU
  have dU : (D:ℝ)≤960*(1.001921*Z) := by
    apply le_trans _ sumU
    exact_mod_cast bd
  have dBound : (D:ℝ)<0.942*S.card := by nlinarith only [dU,total.1,zp]
  have qc : Q≤5*S.card+2*D :=
    (sum_le_sum (s:=S) fun z _=>reading_count (level (z.1*z.2))).trans_eq (by simp [D,sum_add_distrib,←mul_sum,Nat.mul_comm S.card])
  have qr : (Q:ℝ)≤5*S.card+2*D := by exact_mod_cast qc
  exact ⟨by exact_mod_cast pos,(div_lt_iff₀ pos).mpr dBound,(div_lt_iff₀ pos).mpr (by linarith only [qr,dBound])⟩

end PrimeFactors.NinthSelectorMean
