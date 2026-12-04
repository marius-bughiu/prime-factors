import PrimeFactors.SignedBandQuadratic

/-! Exact behavior of the two-band square test for canonical two-digit words,
and for odd inputs with three positive nonadjacent binary digits. Masks may
choose any disjoint nonempty subsets of the occupied positions. -/
namespace PrimeFactors.SignedBandObstruction

open SignedBinaryWeight SignedDigitResidueRead SignedMaskEncoding SignedBandQuadratic

/-- Existence of a square certificate among all pairs of masks. Positions
outside the canonical word do not affect disjointness or the group sums. -/
def Hit (n : ℕ) : Prop := ∃ f g : ℕ → Bool,
  (∀ x∈target n, f x.1=true → g x.1=false) ∧ selected f n≠0 ∧ selected g n≠0 ∧
  ∃ w : ℤ, discriminant n (selected f n) (selected g n)=w^2

private theorem target_two {m : ℕ} (hm : 2≤m) (s : Bool) {n : ℕ}
    (value_eq : (n:ℤ)=sign s+2^m) : target n=[(0,s),(m,true)] := by
  apply target_of_separated
  · simp [hm]
  · simpa [value,term,sign] using value_eq.symm

private theorem two_masks {n : ℕ} {u v : Digit} (word : target n=[u,v]) (f g : ℕ → Bool)
    (apart : ∀ x∈target n, f x.1=true → g x.1=false) (sn : selected f n≠0) (tn : selected g n≠0) :
    (selected f n=term u ∧ selected g n=term v) ∨ (selected f n=term v ∧ selected g n=term u) := by
  have du := apart u (by simp [word])
  have dv := apart v (by simp [word])
  cases fu : f u.1 <;> cases fv : f v.1 <;> cases gu : g u.1 <;> cases gv : g v.1 <;>
    simp_all [selected,word,value,List.filter_cons]

private theorem two_iff {m n : ℕ} {s : Bool} (hm : 2≤m) (rep : (n:ℤ)=sign s+2^m) :
    Hit n ↔ ∃ w : ℤ, -4*sign s*2^m=w^2 := by
  have word := target_two hm s rep
  constructor
  · rintro ⟨f,g,apart,sn,tn,w,eq⟩
    refine ⟨w,?_⟩
    rcases two_masks word f g apart sn tn with ⟨one,two⟩|⟨one,two⟩ <;>
      rw [one,two] at eq <;> simp only [discriminant,rep,term,sign,if_true,pow_zero,mul_one,one_mul] at eq ⊢ <;>
      linear_combination eq
  · rintro ⟨w,hw⟩
    let f := fun i : ℕ => decide (i=0)
    let g := fun i : ℕ => decide (i=m)
    have one : selected f n=sign s := by simp [selected,word,f,show m≠0 by omega,value,term,sign]
    have two : selected g n=(2:ℤ)^m := by simp [selected,word,g,show 0≠m by omega,value,term,sign]
    refine ⟨f,g,?_,?_,?_,w,?_⟩
    · intro x _ h
      simp only [f,decide_eq_true_eq] at h
      simp [g,h,show 0≠m by omega]
    · rw [one]; cases s <;> decide
    · rw [two]; positivity
    · rw [discriminant,one,two,rep,←hw]; ring

/-- Both digits are positive, so their discriminant is negative. -/
theorem plus_no_hit {m : ℕ} (hm : 2≤m) : ¬Hit (2^m+1) := by
  have rep : ((2^m+1:ℕ):ℤ)=sign true+2^m := by simp [sign,add_comm]
  rintro h
  obtain ⟨w,hw⟩ := (two_iff hm rep).mp h
  simp [sign] at hw
  have pos : (0:ℤ)<2^m := by positivity
  nlinarith [sq_nonneg w]

private theorem minus_rep (m : ℕ) : ((2^m-1:ℕ):ℤ)=sign false+2^m := by
  rw [Int.natCast_sub (Nat.one_le_two_pow)]
  simp [sign]; ring

/-- Opposite endpoint signs give a square precisely for an even exponent. -/
theorem minus_hit_iff {m : ℕ} (hm : 2≤m) : Hit (2^m-1) ↔ Even m := by
  rw [two_iff hm (minus_rep m)]
  constructor
  · rintro ⟨w,hw⟩
    have eq : (2:ℤ)^(m+2)=w^2 := by simpa [pow_add,sign,mul_comm] using hw
    have en : (2:ℕ)^(m+2)=w.natAbs^2 := by simpa [Int.natAbs_pow] using congrArg Int.natAbs eq
    have count := congrArg (fun z : ℕ => z.factorization 2) en
    simp [Nat.prime_two.factorization_pow,Nat.factorization_pow,Nat.prime_two.factorization_self] at count
    exact ⟨w.natAbs.factorization 2-1,by omega⟩
  · rintro ⟨h,rfl⟩
    refine ⟨2*(2:ℤ)^h,?_⟩
    simp [sign,pow_add]; ring

private theorem minus_product (h : ℕ) : 2^(h+h)-1=(2^h-1)*(2^h+1) := by
  let c : ℕ := 2^h
  have cp : 1≤c := Nat.one_le_two_pow
  rw [pow_add]
  change c*c-1=(c-1)*(c+1)
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le cp
  rw [hb]
  have id : (1+b)*(1+b)=b*(1+b+1)+1 := by ring
  rw [id,show 1+b-1=b by omega,Nat.add_sub_cancel]

/-- The two shifted roots give exactly the classical difference-of-squares
factors, including the trivial smaller readout when h=1. -/
theorem minus_readouts (h : ℕ) :
    readouts (2^(h+h)-1) (-1) ((2:ℤ)^(h+h))={2^h-1,2^h+1} := by
  let c : ℕ := 2^h
  have cp : 1≤c := Nat.one_le_two_pow
  have P : ((c-1:ℕ):ℤ)=(c:ℤ)+(-1) := by rw [Int.natCast_sub cp]; simp; ring
  have Q : ((c+1:ℕ):ℤ)=1+(c:ℤ) := by push_cast; ring
  have eq := gcd_table P Q
  have sq : (2:ℤ)^(h+h)=(c:ℤ)*(c:ℤ) := by simp [c,pow_add]
  rw [minus_product,sq]
  simpa only [neg_mul,one_mul,Int.natAbs_neg,Int.natAbs_one,Nat.gcd_one_right,mul_one] using eq

theorem minus_readouts_swapped (h : ℕ) :
    readouts (2^(h+h)-1) ((2:ℤ)^(h+h)) (-1)={2^h-1,2^h+1} := by
  let c : ℕ := 2^h
  have cp : 1≤c := Nat.one_le_two_pow
  have P : ((c-1:ℕ):ℤ)=(-1)+(c:ℤ) := by rw [Int.natCast_sub cp]; simp; ring
  have Q : ((c+1:ℕ):ℤ)=(c:ℤ)+1 := by simp
  have left : (c-1).gcd c=1 := calc
    _ = (c-1).gcd ((c-1)+1) := congrArg (Nat.gcd _) (Nat.sub_add_cancel cp).symm
    _ = 1 := by simp
  have right : (c+1).gcd c=1 := by simp
  have sq : (2:ℤ)^(h+h)=(c:ℤ)*(c:ℤ) := by simp [c,pow_add]
  rw [minus_product,sq]
  simpa only [one_mul,Int.natAbs_natCast,left,right,mul_one] using gcd_table P Q

/-- At every exponent 2k+3 the rejected positive-sign input has the proper
divisor 3. -/
theorem plus_composites (k : ℕ) : 3∣2^(2*k+3)+1 ∧ 3<2^(2*k+3)+1 ∧ ¬Hit (2^(2*k+3)+1) := by
  have mod : 4^k%3=1 := by simpa [Nat.ModEq] using (Nat.ModEq.pow k (show 4≡1 [MOD 3] by decide))
  have big := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤2*k+3 by omega)
  refine ⟨?_,by omega,plus_no_hit (by omega)⟩
  rw [Nat.dvd_iff_mod_eq_zero,pow_add,pow_mul]
  change (4^k*8+1)%3=0
  omega

/-- At every exponent 6k+9 the rejected negative-sign input has the proper
divisor 7. Both families have unbounded exponents. -/
theorem minus_composites (k : ℕ) : 7∣2^(6*k+9)-1 ∧ 7<2^(6*k+9)-1 ∧ ¬Hit (2^(6*k+9)-1) := by
  have mod : 8^(2*k+3)%7=1 := by
    simpa [Nat.ModEq] using (Nat.ModEq.pow (2*k+3) (show 8≡1 [MOD 7] by decide))
  have eq : 2^(6*k+9)=8^(2*k+3) := by rw [show 6*k+9=3*(2*k+3) by omega,pow_mul]; rfl
  have big := Nat.pow_le_pow_right (by decide : 0<2) (show 9≤6*k+9 by omega)
  refine ⟨?_,by omega,?_⟩
  · rw [Nat.dvd_iff_mod_eq_zero,eq]; omega
  · rw [minus_hit_iff (by omega)]
    rintro ⟨h,hh⟩; omega

/-- Subtracting a binary power from a square binary power gives an integer
square only when the two powers are equal. Otherwise the larger factor of
the difference of squares lies strictly between consecutive powers of two. -/
theorem square_power_difference {r t : ℕ} {w : ℤ} (eq : ((2:ℤ)^r)^2-2^t=w^2) :
    t=r+r := by
  let c : ℕ := 2^r
  let a := w.natAbs
  have en : c^2=a^2+2^t := by
    have mag := Int.natCast_natAbs w
    have ez : ((2:ℤ)^r)^2=(w.natAbs:ℤ)^2+2^t := by rw [mag,sq_abs]; linarith
    exact_mod_cast ez
  have aSmall : a<c := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp (by
    have pos : 0<(2:ℕ)^t := by positivity
    omega)
  have f : (c+a)*(c-a)=2^t := by
    zify [aSmall.le] at en ⊢
    nlinarith
  obtain ⟨k,_,base⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show c+a∣2^t from ⟨c-a,f.symm⟩)
  have aZero : a=0 := by
    by_contra! h
    have lo : (2:ℕ)^r<2^k := by rw [←base]; change c<c+a; omega
    have hi : (2:ℕ)^k<2^(r+1) := by rw [←base,pow_succ]; change c+a<c*2; omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp lo
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hi
    omega
  have kpow : (2:ℕ)^t=2^(r+r) := by simpa [aZero,c,pow_add,pow_two] using en.symm
  exact Nat.pow_right_injective (by decide) kpow

private theorem target_three {i j : ℕ} (a : 2 ≤ i) (b : i+2≤j) :
    target (1+2^i+2^j)=[(0,true),(i,true),(j,true)] := by
  apply target_of_separated
  · simp [a,b,show 2≤j by omega]
  · simp [value,term,sign,add_assoc]

private theorem possibilities {x y z S T : ℤ} {fa fb fc ga gb gc : Bool}
    (da : fa=true → ga=false) (db : fb=true → gb=false) (dc : fc=true → gc=false)
    (sf : S=(if fa then x else 0)+(if fb then y else 0)+(if fc then z else 0))
    (tg : T=(if ga then x else 0)+(if gb then y else 0)+(if gc then z else 0))
    (s0 : S≠0) (t0 : T≠0) (rest : S+T≠x+y+z) :
    (S*T=x*y ∧ x+y+z-S-T=z) ∨ (S*T=x*z ∧ x+y+z-S-T=y) ∨
    (S*T=y*z ∧ x+y+z-S-T=x) := by
  cases fa <;> cases fb <;> cases fc <;> cases ga <;> cases gb <;> cases gc <;>
    simp_all [mul_comm,add_assoc,add_comm,add_left_comm] <;> omega

private theorem three_equations {i j : ℕ} (a : 2 ≤ i) (b : i+2≤j) (f : ℕ → Bool) :
    selected f (1+2^i+2^j)=(if f 0 then 1 else 0)+(if f i then (2:ℤ)^i else 0)+
      (if f j then (2:ℤ)^j else 0) := by
  rw [selected,target_three a b]
  cases h : f 0 <;> cases h' : f i <;> cases h'' : f j <;> simp [h,h',h'',value,term,sign,add_assoc]

/-- With three positive occupied positions, a certificate exists precisely
when the middle digit is the cross term of (1+2^(i-1)) squared. -/
theorem three_positive_hit_iff {i j : ℕ} (a : 2 ≤ i) (b : i+2 ≤ j) :
    Hit (1+2^i+2^j) ↔ j+2=i+i := by
  let n : ℕ := 1+2^i+2^j
  have asInt : (n:ℤ)=1+2^i+2^j := by simp [n]
  have word := target_three a b
  constructor
  · rintro ⟨f,g,apart,sn,tn,w,eq⟩
    let S := selected f n
    let T := selected g n
    have nonneg (h : ℕ → Bool) : 0≤selected h n := by
      rw [three_equations a b]
      split_ifs <;> positivity
    have sp : 0<S := lt_of_le_of_ne (nonneg f) sn.symm
    have tp : 0<T := lt_of_le_of_ne (nonneg g) tn.symm
    have sq : (1+(2:ℤ)^i+2^j-S-T)^2-4*(S*T)=w^2 := by
      change ((n:ℤ)-S-T)^2-4*S*T=w^2 at eq
      rwa [asInt,mul_assoc] at eq
    have rest : S+T≠1+2^i+2^j := by
      intro h
      rw [←h,show S+T-S-T=0 by ring] at sq
      nlinarith [mul_pos sp tp,sq_nonneg w]
    have di := apart (i,true) (by simp [word])
    have dj := apart (j,true) (by simp [word])
    have d0 := apart (0,true) (by simp [word])
    rcases possibilities d0 di dj (three_equations a b f) (three_equations a b g) sn tn rest with
      ⟨prod,res⟩|⟨prod,res⟩|⟨prod,res⟩
    · rw [res,prod,one_mul] at sq
      have := square_power_difference (r:=j) (t:=i+2) (w:=w) (by
        rw [pow_add]; norm_num; linear_combination sq)
      omega
    · rw [res,prod,one_mul] at sq
      exact square_power_difference (r:=i) (t:=j+2) (w:=w) (by
        rw [pow_add]; norm_num; linear_combination sq)
    · rw [res,prod] at sq
      have := square_power_difference (r:=0) (t:=i+j+2) (w:=w) (by
        rw [pow_add,pow_add]; norm_num; linear_combination sq)
      omega
  · intro jEq
    let f := fun t : ℕ => decide (t=0)
    let g := fun t : ℕ => decide (t=j)
    have one : selected f n=1 := by rw [three_equations a b]; simp [f,show i≠0 by omega,show j≠0 by omega]
    have top : selected g n=(2:ℤ)^j := by rw [three_equations a b]; simp [g,show 0≠j by omega,show i≠j by omega]
    change Hit n
    refine ⟨f,g,?_,one ▸ (by decide : (1:ℤ)≠0),top ▸ (by positivity : (2:ℤ)^j≠0),0,?_⟩
    · intro x _ hx
      simp only [f,decide_eq_true_eq] at hx
      simp [g,hx,show 0≠j by omega]
    · have cross : ((2:ℤ)^i)^2=2^j*4 := by
        rw [pow_two,←pow_add,←jEq,pow_add]; norm_num
      rw [discriminant,one,top,asInt,show 1+(2:ℤ)^i+2^j-1-2^j=2^i by ring]
      linear_combination cross

theorem three_positive_value {i j : ℕ} (a : 2 ≤ i) (jEq : j+2=i+i) :
    1+2^i+2^j=(1+2^(i-1))^2 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le a
  have mid : i=(i-1)+1 := by omega
  have top : j=(i-1)+(i-1) := by omega
  conv_lhs => rw [mid]
  rw [top,pow_succ,pow_add]
  ring

/-- The successful three-digit instance directly returns the binomial square root. -/
theorem three_positive_readout {i j : ℕ} (a : 2 ≤ i) (jEq : j+2=i+i) :
    readouts (1+2^i+2^j) 1 ((2:ℤ)^j)={1+2^(i-1)} := by
  let c : ℕ := 2^(i-1)
  have P : ((1+c:ℕ):ℤ)=(c:ℤ)+1 := by push_cast; ring
  have Q : ((1+c:ℕ):ℤ)=1+(c:ℤ) := by simp
  have top : j=(i-1)+(i-1) := by omega
  have sq : (2:ℤ)^j=(c:ℤ)*(c:ℤ) := by simp [c,top,pow_add]
  rw [three_positive_value a jEq,pow_two,sq]
  simpa only [one_mul,Int.natAbs_one,Nat.gcd_one_right,mul_one,Finset.pair_eq_singleton] using gcd_table P Q

/-- A semiprime and a prime square can both have three positive digits and
still miss. The square 81 illustrates the exceptional shape. -/
theorem controls : (21=3*7 ∧ ¬Hit 21) ∧ (529=23^2 ∧ ¬Hit 529) ∧
    (81=9^2 ∧ Hit 81) ∧ (511=7*73 ∧ ¬Hit 511) ∧ (65=5*13 ∧ ¬Hit 65) := by
  refine ⟨⟨by decide,?_⟩,⟨by decide,?_⟩,⟨by decide,?_⟩,⟨by decide,?_⟩,⟨by decide,?_⟩⟩
  · exact fun h => (by decide : ¬4+2=2+2) ((three_positive_hit_iff (i:=2) (j:=4) (by decide) (by decide)).mp h)
  · exact fun h => (by decide : ¬9+2=4+4) ((three_positive_hit_iff (i:=4) (j:=9) (by decide) (by decide)).mp h)
  · exact (three_positive_hit_iff (i:=4) (j:=6) (by decide) (by decide)).mpr (by decide)
  · exact (minus_composites 0).2.2
  · exact plus_no_hit (m:=6) (by decide)

end PrimeFactors.SignedBandObstruction
