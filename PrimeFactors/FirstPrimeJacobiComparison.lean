import PrimeFactors.FiniteRationalPrefixAmbiguity
import PrimeFactors.ConvexIntegerReadout

/-! # Exact comparisons from supplied early Jacobi-prefix parities

Before the second prime or twice the first prime, at most one position
has zero symbol. The parity of the inclusive sum detects that position.
Acquisition of a parity is an oracle call in the query counts below. -/

namespace PrimeFactors.FirstPrimeJacobiComparison

open JacobiEighthParity ConvexIntegerReadout
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
abbrev Bit := ZMod 2

/-- Past the first factor the corrected parity changes once on this interval. -/
theorem threshold {p q t : ℕ} (pp : p.Prime) (qp : q.Prime) (ord : p<q)
    (second : t<q) (twice : t<2*p) :
    (characterSum (p*q) t:Bit) ≠ (t:Bit) ↔ p≤t := by
  have pq : q≤p*q := Nat.le_mul_of_pos_left q pp.pos
  have counts:=FiniteRationalPrefixAmbiguity.count_all pp qp ord.ne t
  rw [Nat.div_eq_of_lt (second.trans_le pq),Nat.div_eq_of_lt second,add_zero,add_zero] at counts
  have bit:=parity (Nat.mul_ne_zero pp.ne_zero qp.ne_zero) t
  rw [counts] at bit
  by_cases seen : p≤t
  · have one : t/p=1 := Nat.div_eq_of_lt_le (by simpa using seen) (by omega)
    rw [one,Nat.cast_one] at bit
    refine iff_of_true ?_ seen
    intro eq
    rw [eq] at bit
    exact (by decide : (1:Bit)≠0) (add_eq_left.mp bit)
  · rw [Nat.div_eq_of_lt (by omega),Nat.cast_zero,add_zero] at bit
    simp [bit,seen]

/-- A factorial gcd used to obtain this comparison already returns the
smaller factor whenever the corrected parity changes. -/
theorem factorial_test {p q t : ℕ} (pp : p.Prime) (qp : q.Prime) (ord : p<q)
    (second : t<q) (twice : t<2*p) :
    t.factorial.gcd (p*q) = if (characterSum (p*q) t:Bit)≠(t:Bit) then p else 1 := by
  by_cases hit : p≤t
  · rw [if_pos ((threshold pp qp ord second twice).mpr hit),Nat.gcd_comm,Nat.mul_comm p q]
    exact Nat.gcd_mul_of_coprime_of_dvd
      (qp.coprime_iff_not_dvd.mpr (fun h=>(not_le_of_gt second) (qp.dvd_factorial.mp h)))
      (Nat.dvd_factorial pp.pos hit)
  · rw [if_neg (mt (threshold pp qp ord second twice).mp hit)]
    exact (Nat.coprime_mul_iff_right.mpr
      ⟨(pp.coprime_iff_not_dvd.mpr (fun h=>hit (pp.dvd_factorial.mp h))).symm,
       (qp.coprime_iff_not_dvd.mpr (fun h=>(not_le_of_gt second) (qp.dvd_factorial.mp h))).symm⟩).gcd_eq_one

/-- These direct divisions give every prefix parity when both primes are supplied. -/
theorem from_factors {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (t : ℕ) :
    (characterSum (p*q) t:Bit)=(t:Bit)-(t/p:ℕ)-(t/q:ℕ)+(t/(p*q):ℕ) := by
  have counts:=congrArg (Nat.cast : ℕ → Bit) (FiniteRationalPrefixAmbiguity.count_all pp qp ne t)
  push_cast at counts
  linear_combination parity (Nat.mul_ne_zero pp.ne_zero qp.ne_zero) t - counts

private theorem mismatch (a : Bit) (t : ℕ) : a.val≠t%2 ↔ a≠(t:Bit) := by
  rw [←ZMod.val_natCast 2 t]
  exact not_congr ⟨fun e=>ZMod.val_injective 2 e,fun e=>congrArg ZMod.val e⟩

/-- Search only the odd integers 2u+1 in the interval of possible indices.
The second component counts the calls to the supplied parity function. -/
def oddSearch (read : ℕ → Bit) (fuel lo width : ℕ) : ℕ×ℕ :=
  let r:=boundary (fun u=>(read (2*u+1)).val≠1) fuel lo width
  (2*r.1+1,r.2)

private theorem odd_search {p q k lo w : ℕ} (pp : p.Prime) (qp : q.Prime) (ord : p<q)
    (po : Odd p) (inside : lo≤p/2 ∧ p/2≤lo+w) (budget : w<2^k)
    (second : 2*(lo+w)+1<q) (twice : 2*(lo+w)+1<2*p) (read : ℕ → Bit)
    (data : ∀ u, lo≤u → u<lo+w → read (2*u+1)=(characterSum (p*q) (2*u+1):Bit)) :
    (oddSearch read k lo w).1=p ∧ (oddSearch read k lo w).2≤k := by
  let P (u : ℕ) := (read (2*u+1)).val≠1
  let result := boundary P k lo w
  have odd:=Nat.odd_iff.mp po
  have rule (u : ℕ) (lhs : lo≤u) (rhs : u<lo+w) : P u ↔ p/2≤u := by
    dsimp only [P]
    have test := mismatch (read (2*u+1)) (2*u+1)
    rw [show (2*u+1)%2=1 by omega] at test
    rw [test,data u lhs rhs,threshold pp qp ord (by omega) (by omega)]
    omega
  obtain ⟨⟨low,high,before,after⟩,cost⟩:=boundary_spec P k lo w budget
    (fun i j il le jh pi=>(rule j (by omega) jh).mpr ((rule i il (by omega)).mp pi |>.trans le))
  change result.1≤lo+w at high
  change lo≤result.1 at low
  change (∀ i : ℕ, lo ≤ i → i < result.1 → ¬ P i) at before
  change (∀ i : ℕ, result.1 ≤ i → i < lo+w → P i) at after
  have eq : result.1=p/2 := by
    apply le_antisymm
    · by_contra! h
      exact before _ inside.1 h ((rule _ inside.1 (by omega)).mpr le_rfl)
    · by_contra! h
      exact (not_le_of_gt h) ((rule _ low (by omega)).mp (after _ le_rfl (by omega)))
  exact ⟨show 2*result.1+1=p by omega,cost⟩

/-- The factor upper bound and the product give a shorter interval than a
whole binary digit band. Its odd entries fit into at most B positions. -/
private theorem short_gap {p q B : ℕ} (pp : 0<p) (cap : q<8*B) :
    (p*q).sqrt < p+2*B := by
  let s:=(p*q).sqrt
  have low : s*s≤p*q := Nat.sqrt_le ..
  have high:=Nat.mul_lt_mul_of_pos_left cap pp
  apply Nat.lt_of_mul_lt_mul_left (a:=8*B)
  change 8*B*s<8*B*(p+2*B)
  zify at low high ⊢
  nlinarith only [low,high,sq_nonneg ((s:ℤ)-4*B)]

/-- Public upper and lower indices for candidate odd factors of a given
bit width, using the product's integer square root. -/
def upper (n : ℕ) := (n.sqrt-1)/2
def lower (n k : ℕ) := upper n+1-2^k

def sameWidth (n k : ℕ) (read : ℕ → Bit) :=
  oddSearch read k (lower n k) (upper n-lower n k)

/-- If both primes have k+3 bits, at most k correct supplied parities
locate the smaller one. Correctness is required only inside the search
interval; every such endpoint is below the public square root or equal to it. -/
theorem same_width {p q k : ℕ} (pp : p.Prime) (qp : q.Prime) (ord : p<q) (po : Odd p)
    (bandLow : 4*2^k≤p) (bandHigh : q<8*2^k) (read : ℕ → Bit)
    (data : ∀ u, lower (p*q) k≤u → u<upper (p*q) → read (2*u+1)=(characterSum (p*q) (2*u+1):Bit)) :
    (sameWidth (p*q) k read).1=p ∧ (sameWidth (p*q) k read).2≤k := by
  let s:=(p*q).sqrt
  have above : p≤s := Nat.le_sqrt.mpr (Nat.mul_le_mul_left p ord.le)
  have below : s<q := Nat.sqrt_lt.mpr (Nat.mul_lt_mul_of_pos_right ord qp.pos)
  have gap:=short_gap pp.pos bandHigh
  change s<p+2*2^k at gap
  have pos:=Nat.two_pow_pos k
  have odd:=Nat.odd_iff.mp po
  have bp:=pp.pos
  have upperEq : upper (p*q)=(s-1)/2:=rfl
  have lowerEq : lower (p*q) k=upper (p*q)+1-2^k:=rfl
  apply odd_search pp qp ord po <;> try omega
  intro u left right
  exact data u left (by omega)

theorem at_2048_bits {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ord : p<q)
    (p1024 : 2^1023≤p) (q1024 : q<2^1024) (read : ℕ → Bit)
    (data : ∀ u, lower (p*q) 1021≤u → u<upper (p*q) → read (2*u+1)=(characterSum (p*q) (2*u+1):Bit)) :
    (sameWidth (p*q) 1021 read).1=p ∧ (sameWidth (p*q) 1021 read).2≤1021 := by
  have big : 2<2^1023 := by decide +kernel
  apply same_width (k:=1021) pp qp ord (pp.odd_of_ne_two (big.trans_le p1024).ne') _ _ read data
  · rwa [show 4*2^1021=2^1023 by decide +kernel]
  · rwa [show 8*2^1021=2^1024 by decide +kernel]

/-- Double the right endpoint, clipping at the public square root.
A corrected bit equal to one stops the bracket search. -/
def bracket (cap : ℕ) (read : ℕ → Bit) : ℕ → ℕ → ℕ×ℕ
  | 0,_ => (cap,0)
  | fuel+1,lo =>
    let t:=min cap (2*lo)
    if (read t).val≠t%2 then (t,1)
    else let next:=bracket cap read fuel t
         (next.1,next.2+1)

private theorem bracket_spec {p q cap : ℕ} (pp : p.Prime) (qp : q.Prime) (ord : p<q)
    (room : p≤cap) (limit : cap<q) (read : ℕ → Bit)
    (data : ∀ t, t≤cap → t<2*p → read t=(characterSum (p*q) t:Bit))
    (needed fuel lo : ℕ) (enough : needed≤fuel) (below : lo<p) (advance : p≤2^needed*lo) :
    let r:=bracket cap read fuel lo
    p≤r.1 ∧ r.1≤cap ∧ r.1<2*p ∧ r.2≤needed := by
  induction needed generalizing fuel lo with
  | zero => simp at advance; omega
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      let t:=min cap (2*lo)
      have tc : t≤cap := min_le_left ..
      have tp : t<2*p := (min_le_right ..).trans_lt (by omega)
      have rule : (read t).val≠t%2 ↔ p≤t := by
        rw [mismatch,data t tc tp,threshold pp qp ord (tc.trans_lt limit) tp]
      by_cases reached : p≤t
      · simp only [bracket,show min cap (2*lo)=t by rfl,if_pos (rule.mpr reached)]
        exact ⟨reached,tc,tp,by omega⟩
      · have grow : t=2*lo := min_eq_right (by dsimp [t] at reached; omega)
        have scale : p≤2^k*t := by
          rw [grow,←Nat.mul_assoc,←pow_succ]
          exact advance
        have next:=ih f t (by omega) (by omega) scale
        simp only [bracket,show min cap (2*lo)=t by rfl,if_neg (mt rule.mp reached)]
        exact ⟨next.1,next.2.1,next.2.2.1,Nat.succ_le_succ next.2.2.2⟩

private theorem full_tree (P : ℕ → Prop) [DecidablePred P] (k lo : ℕ) :
    (boundary P k lo (2^k-1)).2=k := by
  induction k generalizing lo with
  | zero => rfl
  | succ k ih =>
    have pos:=Nat.two_pow_pos k
    have nonzero : 2^(k+1)-1≠0 := by rw [pow_succ]; omega
    have left : (2^(k+1)-1)/2=2^k-1 := by rw [pow_succ]; omega
    have right : (2^(k+1)-1)-(2^k-1)-1=2^k-1 := by rw [pow_succ]; omega
    rw [boundary,if_neg nonzero,left,right]
    by_cases test : P (lo+(2^k-1)) <;> simp [test,ih]

/-- Every path has exactly k queries when the public odd interval is full. -/
theorem full_interval (n k : ℕ) (read : ℕ → Bit) (space : 2^k≤upper n+1) :
    (sameWidth n k read).2=k := by
  have pos:=Nat.two_pow_pos k
  have width : upper n-lower n k=2^k-1 := by unfold lower; omega
  unfold sameWidth oddSearch
  rw [width]
  exact full_tree _ k _

/-- An unknown magnitude needs an initial bracket, using at most twice
the smaller factor as an endpoint on all successful queries. -/
def anyShape (n : ℕ) (read : ℕ → Bit) : ℕ×ℕ :=
  let cap:=n.sqrt
  let r:=bracket cap read (cap.log2+1) 1
  let u:=(r.1-1)/2
  let answer:=oddSearch read (u.log2+1) 0 u
  (answer.1,r.2+answer.2)

private theorem log_mono {x y : ℕ} (h : x≤y) : x.log2≤y.log2 := by
  by_cases zero : x=0
  · simp [zero]
  · exact (Nat.le_log2 (by omega : y≠0)).mpr ((Nat.log2_self_le zero).trans h)

/-- No balance assumption. Off-range oracle replies are unrestricted, and
the number of supplied parities depends on the smaller factor's bit length. -/
theorem arbitrary {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ord : p<q) (po : Odd p)
    (read : ℕ → Bit) (data : ∀ t, t≤(p*q).sqrt → t<2*p → read t=(characterSum (p*q) t:Bit)) :
    (anyShape (p*q) read).1=p ∧ (anyShape (p*q) read).2≤2*(p.log2+1) := by
  let cap:=(p*q).sqrt
  have above : p≤cap := Nat.le_sqrt.mpr (Nat.mul_le_mul_left p ord.le)
  have below : cap<q := Nat.sqrt_lt.mpr (Nat.mul_lt_mul_of_pos_right ord qp.pos)
  let r:=bracket cap read (cap.log2+1) 1
  have br:=bracket_spec pp qp ord above below read data (p.log2+1) (cap.log2+1) 1
    (by have := log_mono above; omega) pp.one_lt
    (by rw [mul_one]; exact Nat.lt_log2_self.le)
  change p≤r.1 ∧ r.1≤cap ∧ r.1<2*p ∧ r.2≤p.log2+1 at br
  obtain ⟨lo,hi,twice,calls⟩:=br
  let u:=(r.1-1)/2
  have odd:=Nat.odd_iff.mp po
  have uBound : 2*u+1≤r.1 := by dsimp [u]; omega
  have use (i : ℕ) (_ : 0 ≤ i) (small : i<0+u) :
      read (2*i+1)=(characterSum (p*q) (2*i+1):Bit) := data _ (by omega) (by omega)
  have result:=odd_search (k:=u.log2+1) (lo:=0) (w:=u) pp qp ord po
    ⟨Nat.zero_le _,by dsimp [u]; omega⟩ Nat.lt_log2_self
    (by omega) (by omega) read use
  have uc : u≤p := by omega
  have bits:=log_mono uc
  exact ⟨result.1,show r.2+(oddSearch read (u.log2+1) 0 u).2≤2*(p.log2+1) by omega⟩

attribute [local irreducible] JacobiEighthParity.characterSum

private noncomputable def suppliedModel (p q t : ℕ) : Bit :=
  ((t%2:ℕ):Bit)-((t/p)%2:ℕ)-((t/q)%2:ℕ)+((t/(p*q))%2:ℕ)

private theorem model_eq {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (t : ℕ) :
    (characterSum (p*q) t:Bit)=suppliedModel p q t := by
  simpa only [suppliedModel,ZMod.natCast_mod] using from_factors pp qp ne t

private theorem log_eq {n k : ℕ} (nz : n≠0) (lo : 2^k≤n) (hi : n<2^(k+1)) : n.log2=k :=
  Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt nz).mpr hi)) ((Nat.le_log2 nz).mpr lo)

private theorem unbalanced_toy : anyShape 101909 (suppliedModel 101 1009)=(101,13) := by
  have root : Nat.sqrt 101909=319 := (Nat.eq_sqrt.mpr (by decide)).symm
  simp only [anyShape,root,show Nat.log2 319=8 from log_eq (by decide) (by decide) (by decide),
    show 8+1=9 by decide,show bracket 319 (suppliedModel 101 1009) 9 1=(128,7) by decide +kernel,
    Prod.fst,Prod.snd,show (128-1)/2=63 by decide,
    show Nat.log2 63=5 from log_eq (by decide) (by decide) (by decide)]
  decide +kernel

/-- Counts for actual character-sum oracles, using the checked floor identity
to evaluate the examples. -/
theorem controls :
    sameWidth 600550121 12 (fun t=>(characterSum 600550121 t:Bit))=(20011,12) ∧
    anyShape 101909 (fun t=>(characterSum 101909 t:Bit))=(101,13) := by
  constructor
  · have data:=same_width (p:=20011) (q:=30011) (k:=12) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide)
      (fun t=>(characterSum (20011*30011) t:Bit)) (fun _ _ _=>rfl)
    rw [show 20011*30011=600550121 by decide +kernel] at data
    apply Prod.ext data.1
    apply full_interval
    rw [upper,←Nat.eq_sqrt.mpr (by decide +kernel :
      24506*24506≤600550121 ∧ 600550121<(24506+1)*(24506+1))]
    decide
  · have small := funext (model_eq (p:=101) (q:=1009) (by norm_num) (by norm_num) (by decide))
    rw [show 101*1009=101909 by decide] at small
    rw [small]
    exact unbalanced_toy

end PrimeFactors.FirstPrimeJacobiComparison
