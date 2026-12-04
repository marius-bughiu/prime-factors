import PrimeFactors.FactorSumPascalCoefficient
import PrimeFactors.BinarySplitSquare
import PrimeFactors.SplittingGuessPrimes
import PrimeFactors.PrimePowerSumFilter
import Mathlib.Analysis.PSeries

/-! Low binary digits before and after canonical reduction of the Pascal
coefficient. The examples concern exactly the indicated measurements. -/
namespace PrimeFactors.PascalRawSignature
open Finset FactorSumPascalCoefficient

private theorem one_per_cell (S : Finset ℕ) (positive : ∀ p∈S, 0<p)
    (inj : Set.InjOn Nat.sqrt (S:Set ℕ)) :
    (∑ p∈S, (1:ℝ)/p)≤∑' r:ℕ,1/(r:ℝ)^2 := by
  calc
    _ ≤ ∑ p∈S, 1/(p.sqrt:ℝ)^2 := by
      apply sum_le_sum
      intro p hp
      have live : 0<p.sqrt := Nat.le_sqrt.mpr (by simpa using positive p hp)
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.sqrt_le' p
    _ = ∑ r∈S.image Nat.sqrt, 1/(r:ℝ)^2 := (sum_image (f:=fun r : ℕ => 1/(r:ℝ)^2) (g:=Nat.sqrt) inj).symm
    _ ≤ _ := (Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).sum_le_tsum _
      (fun r _ => by positivity)

/-- Each unit progression contains arbitrarily large prime pairs in the
same interval between consecutive squares. Otherwise its reciprocal sum
would be dominated by a convergent sum of inverse squares. -/
theorem prime_square_cell {T : ℕ} [NeZero T] (u : (ZMod T)ˣ) (B : ℕ) :
    ∃ p q : ℕ, B<p ∧ p<q ∧ p.Prime ∧ q.Prime ∧ p.sqrt=q.sqrt ∧
      (p:ZMod T)=u ∧ (q:ZMod T)=u := by
  classical
  by_contra none
  apply SplittingGuessPrimes.not_summable_progression u.isUnit
  apply summable_of_sum_range_le (c:=(∑ p∈range (B+1),(1:ℝ)/p)+∑' r:ℕ,1/(r:ℝ)^2)
  · intro p
    dsimp [SplittingGuessPrimes.reciprocal]
    split <;> positivity
  intro k
  let U := (range k).filter fun p : ℕ => p.Prime ∧ (p:ZMod T)=u
  let V := U ∩ range (B+1)
  have count : (∑ p∈range k, SplittingGuessPrimes.reciprocal (u:ZMod T) p) =
      ∑ p∈U,(1:ℝ)/p := by dsimp only [U]; rw [sum_filter]; rfl
  rw [count]
  have small : (∑ p∈V,(1:ℝ)/p) ≤ ∑ p∈range (B+1),(1:ℝ)/p :=
    sum_le_sum_of_subset_of_nonneg (inter_subset_right : V⊆_) (fun _ _ _ => by positivity)
  have valid (p : ℕ) (h : p∈U\V) : B<p ∧ p.Prime ∧ (p:ZMod T)=u := by
    obtain ⟨inside,out⟩ := mem_sdiff.mp h
    refine ⟨?_,(mem_filter.mp inside).2⟩
    by_contra! early
    exact out (mem_inter.mpr ⟨inside,mem_range.mpr (by omega)⟩)
  have tail := one_per_cell (U\V) (fun p hp => (valid p hp).2.1.pos) (by
    intro p hp q hq same
    obtain ⟨bp,pp,pu⟩ := valid p hp
    obtain ⟨bq,qp,qu⟩ := valid q hq
    rcases lt_trichotomy p q with lt | eq | gt
    · exact False.elim (none ⟨p,q,bp,lt,pp,qp,same,pu,qu⟩)
    · exact eq
    · exact False.elim (none ⟨q,p,bq,gt,qp,pp,same.symm,qu,pu⟩))
  have combined := sum_sdiff (f:=fun p : ℕ => (1:ℝ)/p) (inter_subset_left : V⊆U)
  linarith only [small,tail,combined]


/-- Two odd primes in the same square cell have their first Fermat midpoint
at exactly (p+q)/2. -/
theorem midpoint {p q : ℕ} (p5 : 5≤p) (lt : p<q) (op : Odd p) (oq : Odd q)
    (cell : p.sqrt=q.sqrt) :
    p+q=2*((p*q).sqrt+1) ∧ q<2*p := by
  let j := p.sqrt
  let d := (q-p)/2
  have rep : q=p+2*d := by
    obtain ⟨i,hi⟩:=op
    obtain ⟨l,hl⟩:=oq
    dsimp [d]; omega
  have j2 : 2≤j := Nat.le_sqrt.mpr (by omega)
  have low : j^2≤p := Nat.sqrt_le' p
  have high : q<(j+1)^2 := by simpa [j,cell] using Nat.lt_succ_sqrt' q
  have bounds : 0<d ∧ d≤j := by
    constructor
    · omega
    · nlinarith only [rep,low,high]
  have dd : d*d≤p := (Nat.mul_self_le_mul_self bounds.2).trans (by simpa [pow_two] using low)
  have below : (p*q).sqrt<p+d := Nat.sqrt_lt.mpr (by rw [rep]; nlinarith only [Nat.mul_pos bounds.1 bounds.1])
  have above : p+d-1≤(p*q).sqrt := by
    apply Nat.le_sqrt.mpr
    have d1 := Nat.sub_add_cancel (by omega : 1≤p+d)
    rw [rep]
    nlinarith only [dd, d1, congrArg (fun x : ℕ=>x*x) d1,p5]
  have gap : 2*j<p := by
    by_cases small : j=2
    · omega
    · nlinarith only [low,Nat.mul_le_mul_right j (show 3≤j by omega),j2]
  omega

/-- A fixed low row residue with a cutoff larger already modulo 128
forces one subtraction borrow at every higher level through w+6. -/
theorem long_borrow {w n k : ℕ} (row : n%2^(w+7)=16) (start : 16<k%128) :
    n.choose k % 2^w=0 := by
  by_cases small : k≤n
  · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let h := max (Nat.log 2 n+1) (w+7)
    have bigger : Nat.log 2 n<h := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left ..)
    have room : w+7≤h := le_max_right ..
    have cost := BinarySplitSquare.cost_eq_valuation (n:=n) (r:=k) (t:=n-k) (by omega)
    rw [BinarySplitSquare.cost_eq_borrows (by omega) bigger] at cost
    have sub : Ico 7 (w+7) ⊆ (Ico 1 h).filter (fun i=>n%2^i<k%2^i) := by
      intro i hi
      obtain ⟨lo,up⟩ := mem_Ico.mp hi
      have b : 128≤2^i := Nat.pow_le_pow_right (by decide : 0<2) lo
      have r : n%2^i=16 := by
        rw [←Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 up.le),row,Nat.mod_eq_of_lt (by omega)]
      have tail := Nat.mod_mod_of_dvd k (show 128∣2^i from pow_dvd_pow 2 lo)
      have cap := Nat.mod_le (k%2^i) 128
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
    have lower := card_le_card sub
    rw [Nat.card_Ico] at lower
    change BinarySplitSquare.borrows n k h=_ at cost
    rw [←BinarySplitSquare.borrows] at lower
    exact Nat.mod_eq_zero_of_dvd ((padicValNat_dvd_iff w _).mpr (Or.inr (by omega)))
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge small)]

/-- The earlier public index, the greatest odd integer through sqrt n. -/
def oldIndex (n : ℕ) := 2*((n.sqrt-1)/2)+1

/-- Only the measured dyadic residues occur here. The exact products,
their full square roots and arbitrary additional observations are not
assumed to coincide. -/
def Observed (w n : ℕ) : Prop :=
  n%2^(w+7)=17 ∧ coefficient n (2*n.sqrt)%2^w=0 ∧ coefficient n (oldIndex n)%2^w=0

private theorem roots128 : ∀ a : Fin 128, (a.val*a.val)%128=17 →
    a.val=23 ∨ a.val=41 ∨ a.val=87 ∨ a.val=105 := by decide +kernel

/-- If the two primes share a sufficiently accurate square-root class of
17 and are in one square cell, all the displayed observations are fixed. -/
theorem measured {w p q : ℕ} (hp : p.Prime) (hq : q.Prime) (p5 : 5≤p) (lt : p<q)
    (cell : p.sqrt=q.sqrt) (same : p≡q [MOD 2^(w+8)]) (product : p*q≡17 [MOD 2^(w+7)]) :
    Observed w (p*q) ∧ q<2*p := by
  have B : 128≤2^(w+7) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 7≤w+7)
  have pd : 256∣2^(w+8) := pow_dvd_pow 2 (by omega : 8≤w+8)
  have rd : 128∣2^(w+7) := pow_dvd_pow 2 (by omega : 7≤w+7)
  have pq128 := (same.of_dvd pd).of_dvd (by decide : 128∣256)
  have rule := ((pq128.mul_right q).symm.trans (product.of_dvd rd))
  have red : (q%128*(q%128))%128=17 := by
    rw [←Nat.mul_mod]
    exact rule
  have cases := roots128 ⟨q%128,Nat.mod_lt _ (by decide)⟩ red
  have op := hp.odd_of_ne_two (by omega)
  have oq := hq.odd_of_ne_two (by omega)
  obtain ⟨mid,band⟩ := midpoint p5 lt op oq cell
  have same256 : p%256=q%256 := same.of_dvd pd
  have plus : (p*q).sqrt+1≡q [MOD 128] := by
    change ((p*q).sqrt+1)%128=q%128
    omega
  have sign : ((p*q).sqrt+1)%128=q%128 := plus
  have obs₁ : 16<(2*(p*q).sqrt)%128 := by rcases cases with a|a|a|a <;> dsimp only at a <;> omega
  have obs₂ : 16<oldIndex (p*q)%128 := by
    unfold oldIndex
    rcases cases with a|a|a|a <;> dsimp only at a <;> omega
  have n : p*q%2^(w+7)=17 := by
    exact Eq.trans product (Nat.mod_eq_of_lt (by omega : 17<2^(w+7)))
  have row : (p*q-1)%2^(w+7)=16 := by
    have pos := Nat.mul_pos hp.pos hq.pos
    have eq := Nat.mod_add_div (p*q) (2^(w+7))
    have top : p*q-1=2^(w+7)*(p*q/2^(w+7))+16 := by omega
    rw [top,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
  exact ⟨⟨n,long_borrow row obs₁,long_borrow row obs₂⟩,band⟩

/-- The first bit after canonical reduction reveals the larger prime
modulo four. The earlier smaller-index coefficient gives q−1. -/
theorem reduced_bits {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (p5 : 5≤p)
    (lt : p<q) (band : q<2*p) :
    2*(raw (p*q)%2)=(q+1)%4 ∧ coefficient (p*q) (oldIndex (p*q))%(p*q)=q-1 := by
  have op := hp.odd_of_ne_two (by omega)
  have oq := hq.odd_of_ne_two (by omega)
  have id := raw_identity hp hq lt op oq band
  have qodd := Nat.odd_iff.mp oq
  have podd := Nat.odd_iff.mp op
  have sq : q^2%4=1 := by
    rw [Nat.pow_mod]
    rcases (show q%4=1 ∨ q%4=3 by omega) with a|a <;> rw [a]
  have old := pascal_sqrt_readout hp hq lt op oq (by omega)
  exact ⟨by omega,by dsimp only [oldIndex,coefficient]; omega⟩

private theorem realize {w : ℕ} (B : ℕ) (u : (ZMod (2^(w+8)))ˣ)
    (shape : (u:ZMod (2^(w+8)))*u=17) :
    ∃ p q : ℕ, B<p ∧ p<q ∧ p.Prime ∧ q.Prime ∧ q<2*p ∧ Observed w (p*q) ∧
      (q:ZMod (2^(w+8)))=u ∧ 2*(raw (p*q)%2)=(q+1)%4 ∧
      coefficient (p*q) (oldIndex (p*q))%(p*q)=q-1 := by
  let M := 2^(w+8)
  obtain ⟨p,q,above,lt,hp,hq,cell,first,second⟩ := prime_square_cell u (max B 5)
  have p5 : 5≤p := by omega
  have same := (ZMod.natCast_eq_natCast_iff ..).mp (first.trans second.symm)
  have prod : p*q ≡ 17 [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_mul,first,second]
    exact shape
  have smaller := prod.of_dvd (show 2^(w+7)∣M from pow_dvd_pow 2 (by omega))
  obtain ⟨mask,band⟩ := measured hp hq p5 lt cell same smaller
  exact ⟨p,q,by omega,lt,hp,hq,band,mask,second,reduced_bits hp hq p5 lt band⟩

/-- Two arbitrarily large balanced semiprimes have the same product residue
modulo 2^(w+7) and two zero unreduced residues modulo 2^w, but opposite
bits after the public reductions. Their four primes can all be distinct. -/
theorem collisions (w B : ℕ) :
    ∃ p q r s : ℕ, B<p ∧ p<q ∧ q<r ∧ r<s ∧ q<2*p ∧ s<2*r ∧
      p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      Observed w (p*q) ∧ Observed w (r*s) ∧
      raw (p*q)%2≠raw (r*s)%2 ∧
      (coefficient (p*q) (oldIndex (p*q))%(p*q))%4≠
        (coefficient (r*s) (oldIndex (r*s))%(r*s))%4 := by
  let M := 2^(w+8)
  obtain ⟨u,shape⟩ := PrimePowerSumFilter.normalizing_unit (N:=17) (by decide) (w+8)
  obtain ⟨p,q,bp,pq,hp,hq,bal₁,o₁,qu,bit₁,old₁⟩ := realize B u shape
  have neg : ((-u:(ZMod M)ˣ):ZMod M)*(-u:(ZMod M)ˣ)=17 := by
    simpa only [Units.val_neg,neg_mul_neg] using shape
  obtain ⟨r,s,qr,rs,hr,hs,bal₂,o₂,su,bit₂,old₂⟩ := realize q (-u) neg
  have d : 4∣M := pow_dvd_pow 2 (by omega : 2≤w+8)
  have sum : q+s ≡ 0 [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_add,qu,su,Units.val_neg,add_neg_cancel,Nat.cast_zero]
  have low : (q+s)%4=0 := sum.of_dvd d
  have qo : q%2=1 := Nat.odd_iff.mp (hq.odd_of_ne_two (by have := hp.two_le; omega))
  have so : s%2=1 := Nat.odd_iff.mp (hs.odd_of_ne_two (by have := hr.two_le; omega))
  refine ⟨p,q,r,s,bp,pq,qr,rs,bal₁,bal₂,hp,hq,hr,hs,o₁,o₂,by omega,?_⟩
  rw [old₁,old₂]; omega

end PrimeFactors.PascalRawSignature
