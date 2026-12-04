import PrimeFactors.BinarySplitSignedScales
import PrimeFactors.UniformDivisorCount

/-! Exact coverage of the normalized two-orientation readout when every
integer divisor of N+1 is available. Bound the total eligible population by
switching from the scale to the larger normalized factor coefficient. -/
namespace PrimeFactors.BinarySplitAllScales

open Finset MixedPrefixSample BinarySplitSignedScales
open private PrimeFactors.BinarySplitSignedScales.scale_dvd from PrimeFactors.BinarySplitSignedScales
open scoped Classical
set_option exponentiation.threshold 4096
set_option maxRecDepth 3000
attribute [local irreducible] eligible sample ordered primes

def common (P Q : ℕ) := (P-1).gcd (Q+1)
def Admits (P Q : ℕ) := ∃ b : ℕ, 2≤b ∧ b∣P*Q+1 ∧ Returns P Q b

/-- The complete set of successful scales consists of divisors of one gcd
which exceed the square-root threshold on the shifted gap. -/
theorem individual {P Q b : ℕ} (pp : 1<P) (qp : 1<Q) (bp : 0<b) :
    Returns P Q b ↔ b∣common P Q ∧ |(P:ℤ)-Q-2|<(b:ℤ)^2 := by
  rw [returns_iff pp qp bp,Aligned,common,Nat.dvd_gcd_iff]
  tauto

/-- A factor-side characterization of the actual product-only test. -/
theorem admits_iff {P Q : ℕ} (pp : 1<P) (qp : 1<Q) :
    Admits P Q ↔ 2≤common P Q ∧ |(P:ℤ)-Q-2|<(common P Q:ℤ)^2 := by
  let g := common P Q
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ (by omega : 0<P-1)
  constructor
  · rintro ⟨b,two,_,hit⟩
    obtain ⟨pd,qd,gap⟩ := (returns_iff pp qp (by omega)).mp hit
    have low : b≤g := Nat.le_of_dvd gp (Nat.dvd_gcd pd qd)
    exact ⟨two.trans low,gap.trans_le (by exact_mod_cast Nat.pow_le_pow_left low 2)⟩
  · rintro ⟨two,gap⟩
    have pd : g∣P-1 := Nat.gcd_dvd_left ..
    have qd : g∣Q+1 := Nat.gcd_dvd_right ..
    exact ⟨g,two,PrimeFactors.BinarySplitSignedScales.scale_dvd pp pd qd,(returns_iff pp qp gp).mpr ⟨pd,qd,gap⟩⟩

private theorem two_common {P Q : ℕ} (po : Odd P) (qo : Odd Q) : 2∣common P Q := by
  obtain ⟨u,eu⟩ := po
  obtain ⟨v,ev⟩ := qo
  exact Nat.dvd_gcd ⟨u,by omega⟩ ⟨v+1,by omega⟩

/-- An odd scale can add coverage beyond all powers of two. Its double
always gives the same true-factor readout on odd prime pairs. -/
theorem odd_double {P Q b : ℕ} (pp : 1<P) (qp : 1<Q) (po : Odd P) (qo : Odd Q)
    (odd : Odd b) (hit : Returns P Q b) : Returns P Q (2*b) := by
  have pos := odd.pos
  have two := two_common po qo
  obtain ⟨pd,qd,_⟩ := (returns_iff pp qp pos).mp hit
  have multiple : 2*b∣common P Q := odd.coprime_two_left.mul_dvd_of_dvd_of_dvd two (Nat.dvd_gcd pd qd)
  exact (doubled_iff pp qp pos hit).mpr ⟨multiple.trans (Nat.gcd_dvd_left ..),
    multiple.trans (Nat.gcd_dvd_right ..)⟩

/-- Every divisor offers at most two signed offsets. This upper bound
requires no model for the cost of obtaining the factorization of N+1. -/
theorem offset_budget {n : ℕ} (width : n<2^2048) :
    (∑ b∈(n+1).divisors,(offsets n b).card)<2^241 := by
  have each (b : ℕ) : (offsets n b).card≤2 := by
    unfold offsets; exact (card_insert_le ..).trans_eq (by simp)
  have total := sum_le_sum (s:=(n+1).divisors) (fun b _ => each b)
  simp only [sum_const,nsmul_eq_mul] at total
  have bound := UniformDivisorCount.below_2049 (Nat.succ_pos n) (by omega : n+1<2^2049)
  change (n+1).divisors.card<2^240 at bound
  change (∑ b∈(n+1).divisors,(offsets n b).card)≤(n+1).divisors.card*2 at total
  exact total.trans_lt (by omega)

/-- On this ordinary 28-bit control the odd scale and its double are the
entire success set in both orientations combined. -/
theorem control {b : ℕ} (two : 2≤b) :
    (Returns 16369 8369 b ∨ Returns 8369 16369 b) ↔ b=93 ∨ b=186 := by
  let scores (g gap : ℕ) := g.divisors.filter (fun u => 2≤u ∧ gap<u^2)
  have link {P Q gap : ℕ} (pp : 1<P) (qp : 1<Q) (gpos : 0<common P Q)
      (value : |(P:ℤ)-Q-2|=gap) : Returns P Q b ↔ b∈scores (common P Q) gap := by
    rw [individual pp qp (by omega),value]
    simp only [scores,mem_filter,Nat.mem_divisors,gpos.ne',ne_eq,not_false_eq_true,
      and_true,two,true_and,Nat.cast_ofNat,Nat.cast_pow]
    constructor <;> rintro ⟨d,h⟩ <;> exact ⟨d,by exact_mod_cast h⟩
  have pos := link (P:=16369) (Q:=8369) (gap:=7998) (by decide) (by decide) (by decide) (by decide)
  have neg := link (P:=8369) (Q:=16369) (gap:=8002) (by decide) (by decide) (by decide) (by decide)
  have a : scores (common 16369 8369) 7998={93,186} := by decide +kernel
  have b' : scores (common 8369 16369) 8002=∅ := by decide +kernel
  simp [pos,neg,a,b']

private def T : ℕ := 2^511
private def sorted (p q : ℕ) := (min p q,max p q)
private def output (a c b : ℕ) := sorted (a*b+1) (c*b-1)

private noncomputable def smallCell (s : ℕ) :=
  let b := 2*s
  (range (X/b+2) ×ˢ range (2*b)).image fun z =>
    let a := X/b+z.1
    output a (a+b-1-z.2) b

private noncomputable def largeCell (h : ℕ) :=
  let domain := Icc 1 h ×ˢ Icc 1 (X/h)
  domain.image (fun z => output h z.1 (2*z.2)) ∪
    domain.image (fun z => output z.1 h (2*z.2))

private noncomputable def smallSet := (Icc 1 T).biUnion smallCell
private noncomputable def largeSet := (Icc 1 (2*T)).biUnion largeCell
attribute [local irreducible] smallSet largeSet smallCell largeCell

private theorem small_bound : smallSet.card≤T*(2*X+8*T) := by
  have per (s : ℕ) (hs : s∈Icc 1 T) : (smallCell s).card≤2*X+8*T := by
    let b := 2*s
    rw [smallCell]
    apply card_image_le.trans
    simp only [card_product,card_range]
    change (X/b+2)*(2*b)≤2*X+8*T
    have pay := Nat.div_mul_le_self X b
    have bound : b≤2*T := Nat.mul_le_mul_left 2 (mem_Icc.mp hs).2
    nlinarith only [pay,bound]
  rw [smallSet]
  apply card_biUnion_le.trans
  simpa only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] using sum_le_sum per

private theorem large_bound : largeSet.card≤(2*T)*(2*X) := by
  have per (h : ℕ) (_ : h∈Icc 1 (2*T)) : (largeCell h).card≤2*X := by
    rw [largeCell]
    apply (card_union_le ..).trans
    apply (Nat.add_le_add card_image_le card_image_le).trans
    simp only [card_product,Nat.card_Icc,Nat.add_sub_cancel]
    have pay := Nat.div_mul_le_self X h
    rw [Nat.mul_comm] at pay
    omega
  rw [largeSet]
  apply card_biUnion_le.trans
  simpa only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] using sum_le_sum per

private theorem cover {P Q : ℕ} (po : Odd P) (qo : Odd Q) (pl : X≤P) (ql : X≤Q)
    (pu : P<2*X) (qu : Q<2*X) (found : Admits P Q) : sorted P Q∈smallSet∪largeSet := by
  let b := common P Q
  have xpos : 1<X := by decide
  obtain ⟨two,gap⟩ := (admits_iff (xpos.trans_le pl) (xpos.trans_le ql)).mp found
  change 2≤b at two
  obtain ⟨s,bs⟩ := (two_common po qo : 2∣b)
  change b=2*s at bs
  have bp : 0<b := by omega
  have sp : 0<s := by omega
  obtain ⟨a,ae⟩ := (Nat.gcd_dvd_left (P-1) (Q+1) : b∣P-1)
  obtain ⟨c,ce⟩ := (Nat.gcd_dvd_right (P-1) (Q+1) : b∣Q+1)
  rw [Nat.mul_comm] at ae ce
  change P-1=a*b at ae
  change Q+1=c*b at ce
  have pa : P=a*b+1 := by omega
  have qc : Q=c*b-1 := by omega
  have ap : 0<a := by
    apply Nat.pos_of_ne_zero; intro z; rw [z,Nat.zero_mul] at pa; omega
  have cp : 0<c := by
    apply Nat.pos_of_ne_zero; intro z; rw [z,Nat.zero_mul] at ce; omega
  have target : output a c (2*s)=sorted P Q := by rw [←bs,output,←pa,←qc]
  by_cases small : s≤T
  · apply mem_union_left
    rw [smallSet,mem_biUnion]
    refine ⟨s,mem_Icc.mpr ⟨sp,small⟩,?_⟩
    let t := X/b
    have amount : t*b≤X := Nat.div_mul_le_self X b
    have edge : X<(t+1)*b := Nat.lt_mul_div_succ X bp |> fun h => by simpa [t,Nat.mul_comm] using h
    have low : t≤a := by
      apply Nat.le_of_not_gt; intro lt
      have pay := Nat.mul_le_mul_right b (show a+1≤t from lt)
      rw [Nat.add_mul,one_mul] at pay; omega
    have high : a<t+t+2 := by
      apply Nat.lt_of_mul_lt_mul_right (a:=b)
      rw [show (t+t+2)*b=2*((t+1)*b) by ring]; omega
    have bi : 0<(b:ℤ) := by exact_mod_cast bp
    have pai : (P:ℤ)=a*(b:ℤ)+1 := by exact_mod_cast pa
    have qci : (Q:ℤ)+1=c*(b:ℤ) := by exact_mod_cast ce
    have delta : (P:ℤ)-Q-2=((a:ℤ)-c)*b := by nlinarith only [pai,qci]
    change |(P:ℤ)-Q-2|<(b:ℤ)^2 at gap
    rw [delta,abs_mul,abs_of_pos bi,pow_two] at gap
    obtain ⟨amin,cmin⟩ := abs_lt.mp (lt_of_mul_lt_mul_right gap bi.le)
    rw [smallCell]
    refine mem_image.mpr ⟨(a-t,a+b-1-c),mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩,?_⟩
    · change a-t<X/(2*s)+2; rw [←bs]; change a-t<t+2; omega
    · rw [←bs]; omega
    · dsimp only
      rw [←bs]; change output (t+(a-t)) (t+(a-t)+b-1-(a+b-1-c)) b=sorted P Q
      rw [show t+(a-t)=a by omega,show a+b-1-(a+b-1-c)=c by omega,bs]; exact target
  · apply mem_union_right
    let h := max a c
    have hp : 0<h := ap.trans_le (le_max_left ..)
    have bound : h*b≤2*X := by
      rcases le_total a c with order|order
      · change max a c*b≤2*X; rw [max_eq_right order]; omega
      · change max a c*b≤2*X; rw [max_eq_left order]; omega
    have paid : s*h≤X := by rw [bs] at bound; nlinarith only [bound]
    have ht : h≤2*T := by
      have rate := Nat.mul_le_mul_right h (show T≤s by omega)
      have val : X=(2*T)*T := by decide
      apply Nat.le_of_mul_le_mul_right (c:=T) _ (by decide)
      rw [←val,Nat.mul_comm]; omega
    rw [largeSet,mem_biUnion]
    refine ⟨h,mem_Icc.mpr ⟨hp,ht⟩,?_⟩
    have sl : s∈Icc 1 (X/h) := mem_Icc.mpr ⟨sp,(Nat.le_div_iff_mul_le hp).mpr paid⟩
    rw [largeCell]
    rcases le_total c a with ac|ca
    · apply mem_union_left
      refine mem_image.mpr ⟨(c,s),mem_product.mpr ⟨mem_Icc.mpr ⟨cp,le_max_right ..⟩,sl⟩,?_⟩
      change output (max a c) c (2*s)=_; rw [max_eq_left ac]; exact target
    · apply mem_union_right
      refine mem_image.mpr ⟨(a,s),mem_product.mpr ⟨mem_Icc.mpr ⟨ap,le_max_left ..⟩,sl⟩,?_⟩
      change output a (max a c) (2*s)=_; rw [max_eq_right ca]; exact target

noncomputable def hits := eligible.filter fun z => Admits z.1 z.2 ∨ Admits z.2 z.1

theorem fraction : 2^485*hits.card<eligible.card := by
  have sub : hits⊆smallSet∪largeSet := by
    rintro ⟨p,q⟩ hm
    rw [hits,mem_filter] at hm
    obtain ⟨member,pos|neg⟩ := hm
    · obtain ⟨pp,qp,ord,xp,qu,_⟩ := PrimeGridWindowPopulation.pair_spec member
      have big := (by decide : 2<X).trans_le xp
      simpa only [sorted,min_eq_left ord.le,max_eq_right ord.le] using
        cover (pp.odd_of_ne_two big.ne') (qp.odd_of_ne_two (big.trans ord).ne') xp (xp.trans ord.le) (ord.trans qu) qu pos
    · obtain ⟨pp,qp,ord,xp,qu,_⟩ := PrimeGridWindowPopulation.pair_spec member
      have big := (by decide : 2<X).trans_le xp
      simpa only [sorted,min_eq_right ord.le,max_eq_left ord.le] using
        cover (qp.odd_of_ne_two (big.trans ord).ne') (pp.odd_of_ne_two big.ne') (xp.trans ord.le) xp qu (ord.trans qu) neg
  have count := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add small_bound large_bound))
  have limit : 21000000*(2^485*(T*(2*X+8*T)+(2*T)*(2*X)))≤2^2046 := by decide
  exact Nat.lt_of_mul_lt_mul_left
    (((Nat.mul_le_mul_left 21000000 (Nat.mul_le_mul_left (2^485) count)).trans limit).trans_lt
      ChebyshevPrimeSample.eligible_count)

end PrimeFactors.BinarySplitAllScales
