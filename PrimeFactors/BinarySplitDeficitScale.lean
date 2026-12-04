import PrimeFactors.BinarySplitDeficitFamily

/-! A matched public baseline for the scale-separated family. It uses
the two-part of N+1 and one square root on normalized coefficients. -/
namespace PrimeFactors.BinarySplitDeficitScale
open Finset BinarySplitDeficitFamily BinarySplitRankBlock
open private PrimeFactors.BinarySplitDeficitFamily.label_le PrimeFactors.BinarySplitDeficitFamily.scale_pos from PrimeFactors.BinarySplitDeficitFamily

def readout (n : ℕ) :=
  let b := 2^padicValNat 2 (n+1)
  let g := (n+1)/b
  let d := (b-g%b)%b
  let c := (g+d)/b
  let s := Nat.sqrt (d^2+4*c)
  ((s+d)/2*b+1,(s-d)/2*b-1)

/-- The normalized gap is read from the low block of (N+1)/b.
No split-price or width-endpoint assumption is required. -/
theorem public_scale {k A C : ℕ} (cp : 0<C) (ord : C<A) (small : A-C<B k) (odd : (A-C)%2=1) :
    readout (first k A*second k C)=(first k A,second k C) := by
  let b := B k
  let d := A-C
  let g := b*(A*C-1)+(b-d)
  have bp : 4≤b := PrimeFactors.BinarySplitDeficitFamily.scale_pos k
  have ap : 0<A := by omega
  have ac := Nat.mul_pos ap cp
  have mul := Nat.mul_le_mul_right b cp
  have eq : first k A*second k C+1=b*g := by
    change (A*b+1)*(C*b-1)+1=b*(b*(A*C-1)+(b-(A-C)))
    zify [show 1≤C*b by omega,ac,show A-C≤b by exact small.le,ord.le]
    ring
  have even : 2∣b := dvd_pow_self 2 (by omega : k+2≠0)
  have bm : b%2=0 := Nat.mod_eq_zero_of_dvd even
  have dg : 0<d := by dsimp [d]; omega
  have db : d<b := small
  have low : (b-d)%2=1 := by dsimp only [d]; omega
  have gm : g%2=1 := by
    unfold g
    rw [Nat.add_mod,Nat.mul_mod,bm,Nat.zero_mul,Nat.zero_mod,low]
  have gp : 0<g := by omega
  have gzero : padicValNat 2 g=0 := padicValNat.eq_zero_of_not_dvd (by
    intro div; have := Nat.mod_eq_zero_of_dvd div; omega)
  have bval : 2^padicValNat 2 (first k A*second k C+1)=b := by
    rw [eq,padicValNat.mul (by omega) gp.ne',gzero,Nat.add_zero]
    change 2^padicValNat 2 (2^(k+2))=2^(k+2)
    rw [padicValNat.prime_pow]
  have gn : (first k A*second k C+1)/b=g := by rw [eq,Nat.mul_div_cancel_left _ (by omega)]
  have rem : g%b=b-d := by
    change (b*(A*C-1)+(b-d))%b=b-d
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
  have dd : (b-g%b)%b=d := by rw [rem,show b-(b-d)=d by omega,Nat.mod_eq_of_lt db]
  have coeff : (g+d)/b=A*C := by
    have e : g+d=A*C*b := by
      unfold g; zify [ac,db.le]; ring
    rw [e,Nat.mul_div_cancel _ (by omega)]
  have sq : d^2+4*(A*C)=(A+C)^2 := by dsimp only [d]; zify [ord.le]; ring
  simp only [readout,bval,gn,dd,coeff,sq,Nat.sqrt_eq']
  change ((A+C+d)/2*b+1,(A+C-d)/2*b-1)=(A*b+1,C*b-1)
  rw [show (A+C+d)/2=A by dsimp [d]; omega,show (A+C-d)/2=C by dsimp [d]; omega]

private theorem word_fits {k u v i : ℕ} (le : v≤u) (low : i<2^k) :
    BinarySplitRankBlock.residual k v i≤amount k u := by
  have mult := Nat.mul_le_mul_left (2^k) le
  have eq := amount_eq k u
  rw [pow_add] at eq
  unfold BinarySplitRankBlock.residual; ring_nf at eq mult ⊢; omega

/-- If at least one later stride-eight guess fits the upper bound, a
greatest-submask success forces a strict increase in the next block's
price, independent of the imposed coefficient construction. -/
theorem successor_rejected {k A C U : ℕ} (cp : 0<C) (ord : C<A) (big : 2*A<B k)
    (room : first k A+second k C-2+8≤U)
    (maximal : IsGreatest (↑(choices (first k A*second k C-1) U) : Set ℕ) (first k A+second k C-2)) :
    price (top k A C) (label A C)=0 ∧ 0<price (top k A C) (label A C+1) := by
  have pos : 0<k := by
    by_contra! h
    rw [show k=0 by omega,B] at big; norm_num at big; omega
  have pw : 1<2^k := Nat.one_lt_pow pos.ne' (by decide)
  have fits := PrimeFactors.BinarySplitDeficitFamily.label_le cp ord.le big
  have mw := product_word cp ord.le big
  have rw' := true_word (k:=k) cp ord.le
  let r := BinarySplitRankBlock.residual k (label A C+1) 1
  have next : r=first k A+second k C-2+8 := by
    rw [rw']; unfold r BinarySplitRankBlock.residual
    rw [show 2^k*(label A C+1)=2^k*(label A C)+2^k by ring]; omega
  have lane : r%8=6 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    unfold r BinarySplitRankBlock.residual; rw [pow_succ]; ring_nf; omega
  rw [mw,rw'] at maximal
  have ⟨_,_,mask⟩ := mem_filter.mp maximal.1
  have last : 2^k-1<2^k := by omega
  have firstPrice := (zero_submask (word_fits (show label A C≤top k A C by omega) last)).mpr mask
  rw [plateau (show label A C≤top k A C by omega) last] at firstPrice
  refine ⟨firstPrice,?_⟩
  apply Nat.pos_of_ne_zero
  intro free
  have rmask := (zero_submask (word_fits fits pw)).mp ((plateau fits pw).trans free)
  have upper := maximal.2 (show r∈choices (amount k (top k A C)) U from
    mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,next ▸ room⟩,lane,rmask⟩)
  omega

/-- Dominance on the entire scale-separated model, including incidental
greatest-submask successes. If there is even one higher stride-eight
candidate available then the public scale method recovers the same pair.
The original gap may be even; common powers of two are absorbed. -/
theorem dominates {k A C U : ℕ} (cp : 0<C) (ord : C<A) (big : 2*A<B k)
    (room : first k A+second k C-2+8≤U)
    (maximal : IsGreatest (↑(choices (first k A*second k C-1) U) : Set ℕ) (first k A+second k C-2)) :
    readout (first k A*second k C)=(first k A,second k C) := by
  obtain ⟨old,new⟩ := successor_rejected cp ord big room maximal
  have up := jump cp ord.le big
  rw [old,Nat.zero_add,padicValNat.mul (by decide : (2:ℕ)≠0) (by omega),padicValNat.self (by decide)] at up
  obtain ⟨t,z,zo,split⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : A+C≠0)
  have parity := Nat.odd_iff.mp zo
  have val : padicValNat 2 (A+C)=t := by
    rw [split,padicValNat.mul (by positivity) (by omega),padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by intro h; have := Nat.mod_eq_zero_of_dvd h; omega),Nat.add_zero]
  have at' : 2^t∣A := (pow_dvd_pow 2 (by omega : t≤padicValNat 2 A)).trans pow_padicValNat_dvd
  have ct : 2^t∣C := (Nat.dvd_add_iff_right at').mpr ⟨z,split⟩
  obtain ⟨a,ae⟩ := at'
  obtain ⟨c,ce⟩ := ct
  have tp : 0<2^t := by positivity
  have pp : 0<c := by
    by_contra! h
    have zero : c=0 := by omega
    simp only [zero,Nat.mul_zero] at ce
    omega
  have cmp : c<a := Nat.lt_of_mul_lt_mul_left (by simpa only [←ae,←ce] using ord : 2^t*c<2^t*a)
  have reduced : a+c=z := Nat.mul_left_cancel tp (by rw [Nat.mul_add,←ae,←ce,split])
  have parity' : (a-c)%2=1 := by omega
  have bs : B (k+t)=2^t*B k := by unfold B; rw [←pow_add]; congr 1; omega
  have asmall : a≤A := by rw [ae]; exact Nat.le_mul_of_pos_left _ tp
  have lift : B k≤B (k+t) := by rw [bs]; exact Nat.le_mul_of_pos_left _ tp
  have left : first k A=first (k+t) a := by rw [first,first,ae,bs]; ring
  have right : second k C=second (k+t) c := by rw [second,second,ce,bs]; ring_nf
  rw [left,right]
  exact public_scale pp cmp (by omega) parity'

/-- On this whole model every greatest-submask hit is covered by one
of two public trials: the last stride-eight Fermat midpoint or the lifted
coefficient square. This statement includes even normalized differences. -/
theorem matched_cover {k A C U : ℕ} (cp : 0<C) (ord : C<A) (big : 2*A<B k)
    (maximal : IsGreatest (↑(choices (first k A*second k C-1) U) : Set ℕ) (first k A+second k C-2)) :
    U-(U+2)%8=first k A+second k C-2 ∨
      readout (first k A*second k C)=(first k A,second k C) := by
  by_cases room : first k A+second k C-2+8≤U
  · exact Or.inr (dominates cp ord big room maximal)
  · obtain ⟨bounds,low,_⟩ := mem_filter.mp maximal.1
    have := (mem_Icc.mp bounds).2
    exact Or.inl (by omega)

end PrimeFactors.BinarySplitDeficitScale
