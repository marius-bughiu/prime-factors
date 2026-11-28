import PrimeFactors.QuotientStripLowWordAdvice

/-!
# Predicting the factor ratio from the leading and trailing product bits

A single table can use both words jointly and return any real lower endpoint.
A successful cell restricts the product to one leading-word interval and the
factor ratio to a closed interval of width `2⁻⁶⁸³`. Together they bound the
span of the smaller primes in that cell. Their residues, together with the
two product words, then identify the successful pairs.
-/

namespace PrimeFactors.QuotientStripJointWordAdvice

open Finset MixedPrefixSample
open scoped Classical

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
attribute [local irreducible] primes eligible

/-- The leading word counts the fixed leading one among its `t` bits. -/
def leading (t n : ℕ) : ℕ := n/2^(2048-t)

/-- Predict a common closed interval for all products with this joint reading. -/
noncomputable def hits (t e : ℕ) (lower : ℕ→ℕ→ℝ) : Finset (ℕ×ℕ) :=
  eligible.filter fun z =>
    let n := z.1*z.2
    let l := lower (leading t n) (n%2^e)
    l≤(z.2:ℝ)/z.1 ∧ (z.2:ℝ)/z.1≤l+1/(2:ℝ)^683

/-- If ratios differ by at most `S/R` and products by less than `R*S`,
the smaller coordinates differ in this direction by less than `2*S`.
Here the two products are `a*p²` and `b*s²`. -/
theorem factor_span {p s a b R S : ℝ} (pp : 0≤p) (rp : 0<R) (sp : 0<S)
    (cap : p≤R) (den : R≤s+p) (one : 1≤b)
    (rat : a≤b+S/R) (prod : b*s^2<a*p^2+R*S) : s<p+2*S := by
  apply lt_of_not_ge
  intro far
  have change : 2*S≤s-p := by linarith only [far]
  have square : 2*S*R≤s^2-p^2 := by
    have both := mul_le_mul change den rp.le (by linarith only [sp,change] : 0≤s-p)
    nlinarith only [both]
  have cost : (a-b)*p^2≤R*S := calc
    (a-b)*p^2 ≤ (S/R)*p^2 := mul_le_mul_of_nonneg_right (by linarith only [rat]) (sq_nonneg p)
    _ ≤ (S/R)*R^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pp cap 2) (div_nonneg sp.le rp.le)
    _ = R*S := by field_simp; ring
  have up := mul_le_mul_of_nonneg_right one
    (le_trans (by positivity : 0≤2*S*R) square)
  nlinarith only [square,cost,prod,up]

private theorem coarse {t n m : ℕ} (width : t≤683) (same : leading 683 n=leading 683 m) :
    leading t n=leading t m := by
  have ex : 2048-t=1365+(683-t) := by omega
  unfold leading
  rw [ex,pow_add,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul]
  exact congrArg (fun z : ℕ => z/2^(683-t)) same

private theorem word_span {n m W : ℕ} (wp : 0<W) (same : n/W=m/W) : n<m+W := by
  have up := Nat.lt_div_mul_add (a:=n) wp
  rw [same] at up
  exact up.trans_le (Nat.add_le_add_right (Nat.div_mul_le_self ..) _)

private theorem smaller_close {p q s u : ℕ} {l : ℝ} (pp : 0<p) (sp : 0<s)
    (minP : 2^1023≤p) (minS : 2^1023≤s) (maxP : p<2^1024) (ord : s≤u)
    (hi : (q:ℝ)/p≤l+1/(2:ℝ)^683) (lo : l≤(u:ℝ)/s)
    (same : leading 683 (s*u)=leading 683 (p*q)) : s<p+2^342 := by
  let a := (q:ℝ)/p
  let b := (u:ℝ)/s
  let R : ℝ := 2^1024
  let S : ℝ := 2^341
  have pp' : (0:ℝ)<p := by exact_mod_cast pp
  have sp' : (0:ℝ)<s := by exact_mod_cast sp
  have rp : 0<R := by dsimp [R]; positivity
  have sPos : 0<S := by dsimp [S]; positivity
  have mag : S/R=1/(2:ℝ)^683 := by dsimp [R,S]; norm_num
  have scale : R*S=(2:ℝ)^1365 := by dsimp [R,S]; rw [←pow_add]
  have maxP' : (p:ℝ)≤R := by dsimp only [R]; exact_mod_cast maxP.le
  have den : R≤(s:ℝ)+p := by
    have lim : (2:ℕ)^1024≤s+p := (by decide +kernel : 2^1024=2^1023+2^1023) ▸ Nat.add_le_add minS minP
    dsimp only [R]
    exact_mod_cast lim
  have ord' : 1≤b := (le_div_iff₀ sp').mpr (by simpa using (show (s:ℝ)≤u by exact_mod_cast ord))
  have ratio : a≤b+S/R := by rw [mag]; exact hi.trans (add_le_add_right lo _)
  have gap : s*u<p*q+2^1365 := word_span (by positivity) same
  have gap' : (s:ℝ)*u<(p:ℝ)*q+R*S := by rw [scale]; exact_mod_cast gap
  have geom : b*(s:ℝ)^2<a*(p:ℝ)^2+R*S := by
    have left : b*(s:ℝ)^2=(s:ℝ)*u := by dsimp [b]; field_simp; ring
    have right : a*(p:ℝ)^2=(p:ℝ)*q := by dsimp [a]; field_simp; ring
    rwa [left,right]
  have span := factor_span pp'.le rp sPos maxP' den ord' ratio geom
  have twice : 2*S=(2:ℝ)^342 := by dsimp [S]; norm_num
  rw [twice] at span
  exact_mod_cast span

private structure Full (p q : ℕ) : Prop where
  lower : 2^1023≤p
  upper : p<2^1024
  order : p≤q
  oddP : Odd p
  oddQ : Odd q
  word : leading 683 (p*q)∈Ico (2^682) (2^683)

private theorem data {t e p q : ℕ} {g : ℕ→ℕ→ℝ} (h : (p,q)∈hits t e g) :
    Full p q ∧ g (leading t (p*q)) (p*q%2^e)≤(q:ℝ)/p ∧
    (q:ℝ)/p≤g (leading t (p*q)) (p*q%2^e)+1/(2:ℝ)^683 := by
  obtain ⟨ok,fit⟩ := Finset.mem_filter.mp h
  rw [eligible,sample,mem_filter] at ok
  obtain ⟨pm,qm,_,high,_⟩ := mem_ordered.mp ok.1
  rw [primes,mem_filter,mem_Ico] at pm qm
  have eq : 2*X=2^1024 := by decide +kernel
  have bp : p<2^1024 := pm.1.2.trans_eq eq
  have bq : q<2^1024 := qm.1.2.trans_eq eq
  have low : 2^682*2^1365≤p*q := (by decide +kernel : 2^682*2^1365=2*X^2) ▸ high
  have upper : p*q<2^683*2^1365 := (Nat.mul_lt_mul_of_lt_of_lt bp bq).trans_eq (by decide +kernel)
  have bottom : 2<X := by decide +kernel
  exact ⟨⟨pm.1.1,bp,ok.2.le,pm.2.odd_of_ne_two (bottom.trans_le pm.1.1).ne',
    qm.2.odd_of_ne_two (bottom.trans_le qm.1.1).ne',mem_Ico.mpr
    ⟨(Nat.le_div_iff_mul_le (by positivity : 0<2^1365)).mpr low,
    (Nat.div_lt_iff_lt_mul (by positivity : 0<2^1365)).mpr upper⟩⟩,fit⟩

attribute [local irreducible] hits

private def oddCode (f n : ℕ) := n%2^(f+1)/2

private theorem odd_lt (f n : ℕ) : oddCode f n<2^f := by
  exact (Nat.div_lt_iff_lt_mul (by decide)).mpr
    ((Nat.mod_lt n (pow_pos (by decide : 0<2) _)).trans_eq (pow_succ 2 f))

private theorem odd_same {f n m : ℕ} (hn : Odd n) (hm : Odd m) (eq : oddCode f n=oddCode f m) :
    n ≡ m [MOD 2^(f+1)] := by
  have even : 2∣2^(f+1) := dvd_pow_self 2 (Nat.succ_ne_zero f)
  have na := (Nat.mod_mod_of_dvd n even).trans (Nat.odd_iff.mp hn)
  have ma := (Nat.mod_mod_of_dvd m even).trans (Nat.odd_iff.mp hm)
  unfold oddCode at eq
  change n%2^(f+1)=m%2^(f+1)
  omega

private def code (f : ℕ) (z : ℕ×ℕ) :=
  (leading 683 (z.1*z.2),oddCode f (z.1*z.2),oddCode 341 z.1)

private theorem distinguish {t e f p q s u : ℕ} {g : ℕ→ℕ→ℝ} (head : t≤683) (tail : e≤f+1)
    (precision : 341≤f+1) (pq : (p,q)∈hits t e g) (su : (s,u)∈hits t e g)
    (eq : code f (p,q)=code f (s,u)) : (p,q)=(s,u) := by
  obtain ⟨a,ql,qh⟩ := data pq
  obtain ⟨b,ul,uh⟩ := data su
  have pp : 0<p := (pow_pos (by decide : 0<2) 1023).trans_le a.lower
  have sp : 0<s := (pow_pos (by decide : 0<2) 1023).trans_le b.lower
  have heads : leading 683 (p*q)=leading 683 (s*u) := congrArg Prod.fst eq
  have lows := odd_same (a.oddP.mul a.oddQ) (b.oddP.mul b.oddQ)
    (show oddCode f (p*q)=oddCode f (s*u) from congrArg (fun z => z.2.1) eq)
  have factors := odd_same a.oddP b.oddP
    (show oddCode 341 p=oddCode 341 s from congrArg (fun z => z.2.2) eq)
  have sameLow : p*q%2^e=s*u%2^e := lows.of_dvd (pow_dvd_pow 2 tail)
  rw [coarse head heads,sameLow] at ql qh
  have ps : p=s := le_antisymm
    (factors.le_of_lt_add (smaller_close sp pp b.lower a.lower b.upper a.order uh ql heads))
    (factors.symm.le_of_lt_add (smaller_close pp sp a.lower b.lower a.upper b.order qh ul heads.symm))
  subst s
  have partners := Nat.ModEq.cancel_left_of_coprime (a.oddP.coprime_two_left.pow_left (f+1)) lows
  have m := Nat.pow_le_pow_right (by decide : 0<2) precision
  have small : p<2^341*2^683 := a.upper.trans_eq (by decide +kernel)
  have span {v w : ℕ} {l : ℝ} (lo : l≤(w:ℝ)/p) (hi : (v:ℝ)/p≤l+1/(2:ℝ)^683) : v<w+2^(f+1) :=
    (QuotientStripLowWordAdvice.partner_lt_add pp (by positivity) small lo (by exact_mod_cast hi)).trans_le
      (Nat.add_le_add_left m w)
  exact Prod.ext rfl (le_antisymm (partners.le_of_lt_add (span ul qh)) (partners.symm.le_of_lt_add (span ql uh)))

private theorem boxes {α : Type*} (rows : Finset α) (encode : α→ℕ×ℕ×ℕ)
    (l h v w : ℕ) (into : ∀ z∈rows, (encode z).1∈Ico l h ∧ (encode z).2.1<v ∧ (encode z).2.2<w)
    (inj : Set.InjOn encode (rows:Set α)) : rows.card≤(h-l)*(v*w) := by
  let target := Ico l h ×ˢ (range v ×ˢ range w)
  have inside : ∀ z∈rows, encode z∈target := by
    intro z mem
    obtain ⟨first,second,third⟩ := into z mem
    exact mem_product.mpr ⟨first,mem_product.mpr ⟨mem_range.mpr second,mem_range.mpr third⟩⟩
  have bounded := card_le_card_of_injOn encode inside inj
  simpa only [target,card_product,Nat.card_Ico,card_range] using bounded

private theorem slots (a b c h : ℕ) (interval : 2^h-2^a=(2:ℕ)^a) :
    (2^h-2^a)*(2^b*2^c)=(2:ℕ)^((a+c)+b) := by
  rw [interval,←pow_add,←pow_add]
  congr 1
  omega

private theorem within {t e f : ℕ} {g : ℕ→ℕ→ℝ} {z : ℕ×ℕ} (mem : z∈hits t e g) :
    (code f z).1∈Ico (2^682) (2^683) ∧ (code f z).2.1<2^f ∧ (code f z).2.2<2^341 :=
  ⟨(data mem).1.word,odd_lt f (z.1*z.2),odd_lt 341 z.1⟩

private theorem inject_of_coords {β : Type*} (S : Finset (ℕ×ℕ)) (f : ℕ×ℕ→β)
    (unique : ∀ p q s u : ℕ, (p,q)∈S → (s,u)∈S → f (p,q)=f (s,u) → (p,q)=(s,u)) :
    Set.InjOn f (S : Set (ℕ×ℕ)) := by
  rintro ⟨p,q⟩ hp ⟨s,u⟩ hs eq
  exact unique p q s u hp hs eq

private theorem raw_count {t e f : ℕ} (g : ℕ→ℕ→ℝ) (head : t≤683) (tail : e≤f+1) (prec : 341≤f+1) :
    (hits t e g).card≤(2^683-2^682)*(2^f*2^341) :=
  boxes (hits t e g) (code f) (2^682) (2^683) (2^f) (2^341) (fun _ h => within h)
    (inject_of_coords _ _ (fun _ _ _ _ pq su eq => distinguish head tail prec pq su eq))

/-- All leading words through 683 bits can be read jointly with any trailing
word of at most `f+1` bits. This bound counts successful actual prime pairs. -/
theorem count {t e f : ℕ} (g : ℕ→ℕ→ℝ) (head : t≤683) (tail : e≤f+1) (precision : 341≤f+1) :
    (hits t e g).card≤2^(1023+f) :=
  (raw_count g head tail precision).trans_eq (slots 682 f 341 683 (by decide +kernel))

/-- Unrounded success fraction for any joint table on these words, using the
unconditional lower bound on the number of sorted eligible prime pairs. -/
theorem fraction {t e f : ℕ} (g : ℕ→ℕ→ℝ) (head : t≤683) (tail : e≤f+1) (precision : 341≤f+1) :
    2^2046*(hits t e g).card<(21000000*2^(1023+f))*eligible.card := by
  calc _ ≤ 2^2046*2^(1023+f) := Nat.mul_le_mul_left _ (count g head tail precision)
       _ < (21000000*eligible.card)*2^(1023+f) :=
         Nat.mul_lt_mul_of_pos_right ChebyshevPrimeSample.eligible_count (by positivity)
       _ = _ := Nat.mul_right_comm ..

private theorem price {n E c a : ℕ} (bound : n≤c) (den : 2^2046<21000000*E)
    (budget : 21000000*(2^a*c)≤2^2046) : 2^a*n<E := by
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000)
  exact ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bound)).trans budget).trans_lt den

/-- Reading up to 683 leading and 341 trailing product bits jointly. -/
theorem joint_341 {t e : ℕ} (g : ℕ→ℕ→ℝ) (head : t≤683) (tail : e≤341) :
    2^658*(hits t e g).card<eligible.card :=
  price (count (f:=340) g head tail (by decide)) ChebyshevPrimeSample.eligible_count (by decide +kernel)

/-- Reading up to 683 leading and 512 trailing product bits jointly. -/
theorem joint_512 {t e : ℕ} (g : ℕ→ℕ→ℝ) (head : t≤683) (tail : e≤512) :
    2^487*(hits t e g).card<eligible.card :=
  price (count (f:=511) g head tail (by decide)) ChebyshevPrimeSample.eligible_count (by decide +kernel)

end PrimeFactors.QuotientStripJointWordAdvice
