import PrimeFactors.FactorSumPascalCoefficient
import PrimeFactors.FactorSum

/-! Rational comparisons for the canonical central Pascal residue on balanced odd semiprimes. -/

namespace PrimeFactors.PascalRatioThreshold

open FactorSumPascalCoefficient

/-- Twice the signed correction to the ratio comparison, with all denominators cleared. -/
theorem threshold_identity {p q C : ℤ} (raw_eq : 2*C+2*p+3*q=q^2+2) (a b : ℤ) :
    a*(2*b*C-a*(p*q)) =
      q*(a*(b*q-a*p)-3*a*b-2*b^2)+2*b*((b*q-a*p)+a) := by
  linear_combination a*b*raw_eq

private theorem correction_short {a b g : ℤ} (bp : 0<b) (lo : b≤a)
    (miss : a*g<3*a*b+2*b^2) : g<5*b := by
  by_contra! h
  have work := mul_le_mul_of_nonneg_left h (show 0≤a by omega)
  nlinarith only [miss, work, mul_le_mul_of_nonneg_right lo bp.le]

/-- Comparison with the ordinary factor ratio can change only inside a strip of width 5b. -/
theorem threshold {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p) {a b : ℤ}
    (bp : 0<b) (lo : b≤a) (hi : a≤2*b) (size : 14*b^2≤((p*q).sqrt:ℤ)) :
    a*(p*q:ℕ)≤2*b*(raw (p*q):ℤ) ↔
      3*a*b+2*b^2≤a*(b*q-a*p) := by
  have idn := raw_identity hp hq lt op oq bal
  have idz : 2*(raw (p*q):ℤ)+2*p+3*q=(q:ℤ)^2+2 := by exact_mod_cast idn
  have eqn := threshold_identity idz a b
  have qr : (p*q).sqrt<q := Nat.sqrt_lt.mpr (Nat.mul_lt_mul_of_pos_right lt hq.pos)
  have qsize : 14*b^2<(q:ℤ) := size.trans_lt (by exact_mod_cast qr)
  have ap : 0<a := by omega
  push_cast
  constructor
  · intro test
    by_contra! miss
    have short := correction_short bp lo miss
    have penalty := mul_le_mul_of_nonneg_left
      (show a*(b*(q:ℤ)-a*p)-3*a*b-2*b^2≤ -1 by omega) (Int.natCast_nonneg q)
    have small := mul_lt_mul_of_pos_left
      (show (b*(q:ℤ)-a*p)+a<7*b by omega) (show 0<2*b by omega)
    have lhs := mul_nonneg ap.le (sub_nonneg.mpr test)
    nlinarith only [eqn, penalty, small, qsize, lhs]
  · intro hit
    have gp : 0≤b*(q:ℤ)-a*p := by
      by_contra! neg
      have := mul_neg_of_pos_of_neg ap neg
      nlinarith only [this, hit, mul_pos ap bp, sq_nonneg b]
    have main := mul_nonneg (Int.natCast_nonneg q)
      (show 0≤a*(b*(q:ℤ)-a*p)-3*a*b-2*b^2 by omega)
    have rest := mul_nonneg (show 0≤2*b by omega)
      (show 0≤b*(q:ℤ)-a*p+a by omega)
    by_contra! miss
    have lhs := mul_neg_of_pos_of_neg ap (sub_neg.mpr miss)
    linarith only [eqn, main, rest, lhs]

/-- The nonnegative exceptional displacement is small enough to select a single square. -/
theorem short_displacement {a b g : ℤ} (bp : 0<b) (lo : b≤a)
    (miss : a*g<3*a*b+2*b^2) : g<5*b := correction_short bp lo miss

/-- The first positive integer at or above the square root of the weighted product. -/
def midpoint (n a b : ℕ) : ℕ := (4*a*b*n-1).sqrt+1

private theorem ceiling_endpoint {x M e : ℕ} (pos : 0<M) (sq : M^2=x+e)
    (short : e+1<2*M) : (x-1).sqrt+1=M := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le pos
  have low : j*j<x := by nlinarith only [sq, short]
  have upper : x≤(1+j)*(1+j) := by nlinarith only [sq]
  have l : j≤(x-1).sqrt := Nat.le_sqrt.mpr (by omega)
  have u : (x-1).sqrt<1+j := Nat.sqrt_lt.mpr (by omega)
  omega

/-- All displacements smaller than 5b are read at the same public weighted midpoint. -/
theorem weighted_midpoint {p q a b d : ℕ} (bp : 0<b) (ord : p<q)
    (size : 14*b^2≤(p*q).sqrt) (rel : b*q=a*p+d) (short : d<5*b) :
    midpoint (p*q) a b=a*p+b*q ∧
    (midpoint (p*q) a b)^2-4*a*b*(p*q)=d^2 := by
  have qp : 0<q := by omega
  have qr : (p*q).sqrt<q := Nat.sqrt_lt.mpr (Nat.mul_lt_mul_of_pos_right ord qp)
  have ls : q≤b*q := by simpa using Nat.mul_le_mul_right q (show 1≤b by omega)
  have d2 := Nat.mul_self_lt_mul_self short
  have sq : (a*p+b*q)^2=4*a*b*(p*q)+d^2 := by
    zify at rel ⊢
    rw [show (d:ℤ)=b*q-a*p by linarith only [rel]]
    ring
  have sm : d^2+1<2*(a*p+b*q) := by nlinarith only [d2, size, qr, ls, Nat.zero_le (a*p), Nat.zero_le (b^2)]
  have m := ceiling_endpoint (x:=4*a*b*(p*q)) (by omega) sq sm
  change _ ∧ _
  rw [show midpoint (p*q) a b=a*p+b*q from m, sq]
  omega

/-- A public test for a change from the ordinary factor-ratio comparison.  The oriented
    candidate division prevents a square from the opposite side of the ratio passing. -/
def exceptional (n a b : ℕ) : Bool :=
  let w := midpoint n a b
  let d := (w^2-4*a*b*n).sqrt
  let x := (w-d)/(2*a)
  let y := (w+d)/(2*b)
  decide (1<x ∧ x<y ∧ x*y=n ∧ b*y=a*x+d ∧ a*d<3*a*b+2*b^2)

/-- The midpoint test identifies the entire exceptional strip, including its orientation. -/
theorem exceptional_iff {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (bp : 0<b) (lo : b≤a) (size : 14*b^2≤(p*q).sqrt) :
    exceptional (p*q) a b=true ↔ ∃ d : ℕ, b*q=a*p+d ∧ a*d<3*a*b+2*b^2 := by
  let w := midpoint (p*q) a b
  let u := (w^2-4*a*b*(p*q)).sqrt
  let x := (w-u)/(2*a)
  let y := (w+u)/(2*b)
  change decide (1<x ∧ x<y ∧ x*y=p*q ∧ b*y=a*x+u ∧ a*u<3*a*b+2*b^2)=true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨px,ordered,prod,dis,gap⟩
    obtain ⟨h₁,h₂⟩ := ordered_semiprime_pair_unique hp hq lt.le ordered.le px prod
    exact ⟨u,h₂ ▸ h₁ ▸ dis,gap⟩
  · rintro ⟨d,hd,cut⟩
    have dint : (a:ℤ)*d<3*(a:ℤ)*b+2*(b:ℤ)^2 := by exact_mod_cast cut
    have ds := correction_short (a:=(a:ℤ)) (b:=(b:ℤ)) (by exact_mod_cast bp)
      (by exact_mod_cast lo) dint
    have dsn : d<5*b := by exact_mod_cast ds
    obtain ⟨mid,dsq⟩ := weighted_midpoint bp lt size hd dsn
    have ur : u=d := by simpa [u,w,dsq] using Nat.sqrt_eq' d
    have bp' : 0<2*b := by omega
    have ap' : 0<2*a := by omega
    have m₁ : w-d=p*(2*a) := by
      change midpoint (p*q) a b-d=_
      rw [mid, hd]
      have : a*p+(a*p+d)=p*(2*a)+d := by ring
      omega
    have m₂ : w+d=q*(2*b) := by
      change midpoint (p*q) a b+d=_
      rw [mid]
      nlinarith only [hd]
    have xeq : x=p := by simp [x,ur,m₁,ap']
    have yeq : y=q := by simp [y,ur,m₂,bp']
    rw [xeq,yeq,ur]
    exact ⟨hp.one_lt,lt,rfl,hd,cut⟩

/-- A public exact correction converts any supplied ordinary ratio comparison to the Pascal
    threshold.  In general the ordinary comparison still involves the unknown factors. -/
theorem ratio_with_correction {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p) (bp : 0<b) (lo : b≤a)
    (hi : a≤2*b) (size : 14*b^2≤(p*q).sqrt) :
    a*(p*q)≤2*b*raw (p*q) ↔ a*p≤b*q ∧ exceptional (p*q) a b=false := by
  have thr := threshold hp hq lt op oq bal (a:=(a:ℤ)) (b:=(b:ℤ))
    (by exact_mod_cast bp) (by exact_mod_cast lo) (by exact_mod_cast hi) (by exact_mod_cast size)
  have ex := exceptional_iff hp hq lt bp lo size
  have ap : 0<(a:ℤ) := by exact_mod_cast (show 0<a by omega)
  constructor
  · intro test
    have h := thr.mp (by exact_mod_cast test)
    have gp : (a:ℤ)*p≤(b:ℤ)*q := by
      by_contra! neg
      have prod := mul_neg_of_pos_of_neg ap (sub_neg.mpr neg)
      have lower : (0:ℤ)≤3*(a:ℤ)*b+2*(b:ℤ)^2 := by positivity
      linarith only [prod,h,lower]
    refine ⟨by exact_mod_cast gp, ?_⟩
    by_contra! hit
    obtain ⟨d,hd,cut⟩ := ex.mp (by simpa using hit)
    have di : (b:ℤ)*q=(a:ℤ)*p+d := by exact_mod_cast hd
    have ci : (a:ℤ)*d<3*(a:ℤ)*b+2*(b:ℤ)^2 := by exact_mod_cast cut
    rw [show (b:ℤ)*q-a*p=d by omega] at h
    omega
  · rintro ⟨ratio,miss⟩
    let d := b*q-a*p
    have hd : b*q=a*p+d := by dsimp [d]; omega
    have cut : 3*a*b+2*b^2≤a*d := by
      by_contra! fail
      have hit := ex.mpr ⟨d,hd,fail⟩
      simp [miss] at hit
    have di : (b:ℤ)*q=(a:ℤ)*p+d := by exact_mod_cast hd
    have test := thr.mpr (by rw [show (b:ℤ)*q-a*p=d by omega]; exact_mod_cast cut)
    exact_mod_cast test

/-- At slope 3/2, odd prime factors exclude the positive displacement 3. -/
theorem three_halves {p q : ℕ} (hq : q.Prime) (big : 3<q) (op : Odd p)
    (pos : 0≤2*(q:ℤ)-3*p) (miss : 3*(2*(q:ℤ)-3*p)<26) :
    2*(q:ℤ)-3*p=1 ∨ 2*(q:ℤ)-3*p=5 ∨ 2*(q:ℤ)-3*p=7 := by
  have nd : ¬3∣q := fun h => (hq.eq_one_or_self_of_dvd 3 h).elim (by omega) (by omega)
  obtain ⟨i,hi⟩ := op
  omega

/-- Oriented arithmetic check at one of the three possible square displacements. -/
def matchesThreeHalves (n w d : ℕ) : Bool :=
  let x := (w-d)/6
  let y := (w+d)/4
  decide (w^2=24*n+d^2 ∧ 1<x ∧ x<y ∧ x*y=n ∧ 2*y=3*x+d)

/-- At slope 3/2 a single integer square root suffices for the public correction. -/
theorem three_halves_readout {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (size : 56≤(p*q).sqrt) :
    exceptional (p*q) 3 2=true ↔
      ([1,5,7] : List ℕ).any (matchesThreeHalves (p*q) (midpoint (p*q) 3 2))=true := by
  let n := p*q
  let w := midpoint n 3 2
  rw [exceptional_iff (a:=3) (b:=2) hp hq lt (by decide) (by decide) (by simpa using size)]
  rw [List.any_eq_true]
  have qr := Nat.sqrt_lt.mpr (Nat.mul_lt_mul_of_pos_right lt hq.pos)
  constructor
  · rintro ⟨d,hd,cut⟩
    have dz : 2*(q:ℤ)=3*(p:ℤ)+d := by exact_mod_cast hd
    have cap : 3*d<26 := by norm_num at cut; omega
    obtain poll := three_halves hq (by omega) op (by omega) (by omega)
    have mem : d∈[1,5,7] := by simp; omega
    refine ⟨d,mem,?_⟩
    obtain ⟨mid,_⟩ := weighted_midpoint (a:=3) (b:=2) (by decide) lt
      (by simpa using size) hd (by omega)
    have wform : w=3*p+2*q := mid
    have form : w^2=24*n+d^2 := by
      rw [wform]
      dsimp [n]
      zify
      rw [show (d:ℤ)=2*q-3*p by omega]
      ring
    have sub : w-d=p*6 := by omega
    have sum : w+d=q*4 := by omega
    change decide (w^2=24*n+d^2 ∧ 1<(w-d)/6 ∧ (w-d)/6<(w+d)/4 ∧
      (w-d)/6*((w+d)/4)=n ∧ 2*((w+d)/4)=3*((w-d)/6)+d)=true
    rw [decide_eq_true_eq,sub,sum]
    simp only [Nat.mul_div_cancel p (by decide : 0<6), Nat.mul_div_cancel q (by decide : 0<4)]
    exact ⟨form,hp.one_lt,lt,rfl,hd⟩
  · rintro ⟨d,mem,hit⟩
    let x := (w-d)/6
    let y := (w+d)/4
    change decide (w^2=24*n+d^2 ∧ 1<x ∧ x<y ∧ x*y=n ∧ 2*y=3*x+d)=true at hit
    obtain ⟨_,xp,order,prod,dis⟩ := of_decide_eq_true hit
    obtain ⟨xe,ye⟩ := ordered_semiprime_pair_unique hp hq lt.le order.le xp prod
    simp at mem
    exact ⟨d,ye ▸ xe ▸ dis, by omega⟩

/-- The first binary digit of C/N is readable from the first ordinary Fermat displacement. -/
theorem first_normalized {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p) :
    p*q≤2*raw (p*q) ↔
    ((p*q).sqrt+1)^2-p*q≠1 ∧ ((p*q).sqrt+1)^2-p*q≠4 := by
  rw [raw_exact hp hq lt op oq bal, wrap_iff hp hq lt op oq bal]
  have pg := hp.two_le
  obtain ⟨j,jp⟩ := op
  obtain ⟨k,kq⟩ := oq
  have p3 : 3≤p := by omega
  have q5 : 5≤q := by omega
  have s3 : 3≤(p*q).sqrt := Nat.le_sqrt.mpr (by nlinarith only [Nat.mul_le_mul p3 q5])
  let s := (p*q).sqrt
  have upper : p*q<(s+1)^2 := by simpa [s,pow_two] using Nat.lt_succ_sqrt' (p*q)
  have pair (d : ℕ) (small : 1≤d ∧ d≤2) (eqd : (s+1)^2-p*q=d^2) :
      q=p+2*d := by
    have sub : s+1-d+d=s+1 := Nat.sub_add_cancel (by change d≤(p*q).sqrt+1; omega)
    have prod : (s+1-d)*(s+1+d)=p*q := by
      have eq' : (s+1)^2=p*q+d^2 := by omega
      nlinarith only [eq', congrArg (fun z : ℕ => z*(s+1+d)) sub]
    have s3' : 3≤s := s3
    have unique := ordered_semiprime_pair_unique hp hq lt.le
      (show s+1-d≤s+1+d by omega) (show 1<s+1-d by omega) prod
    omega
  constructor
  · intro gap
    constructor
    · intro one
      have := pair 1 (by decide) (by simpa using one)
      omega
    · intro four
      have := pair 2 (by decide) (by simpa using four)
      omega
  · intro misses
    by_contra! small
    have possibilities : q=p+2 ∨ q=p+4 := by omega
    rcases possibilities with near|near
    · have l : p≤(p*q).sqrt := Nat.le_sqrt.mpr (by rw [near]; nlinarith)
      have u : (p*q).sqrt<p+1 := Nat.sqrt_lt.mpr (by rw [near]; nlinarith)
      have h : (p*q).sqrt=p := by omega
      rw [h] at misses
      have sum : (p+1)^2=p*q+1 := by rw [near]; ring
      have : (p+1)^2-p*q=1 := by omega
      exact misses.1 this
    · have l : p+1≤(p*q).sqrt := Nat.le_sqrt.mpr (by rw [near]; nlinarith)
      have u : (p*q).sqrt<p+1+1 := Nat.sqrt_lt.mpr (by rw [near]; nlinarith)
      have h : (p*q).sqrt=p+1 := by omega
      rw [h] at misses
      have sum : (p+1+1)^2=p*q+4 := by rw [near]; ring
      have : (p+1+1)^2-p*q=4 := by omega
      exact misses.2 this

end PrimeFactors.PascalRatioThreshold
