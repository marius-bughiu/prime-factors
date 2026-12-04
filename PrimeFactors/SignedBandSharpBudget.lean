import PrimeFactors.SignedBandSquareCertificate
import PrimeFactors.SignedBandObstruction

/-! A sharp digit-independent sufficient condition for two signed integer sums.
The boundary of possible saturation depends explicitly on the unselected
remainder. It applies to positional expansions and to arbitrary integer parts. -/
namespace PrimeFactors.SignedBandSharpBudget

open SignedBandQuadratic SignedBandSquareSaturation
open private PrimeFactors.SignedBandSquareCertificate.proper_or_whole from
  PrimeFactors.SignedBandSquareCertificate

noncomputable def weight (N S T : ℤ) := |S|+|T|+|N-S-T|

/-- Under the broader bound weight<2N, any root divisible by N forces a
single equality involving the weight and the signed remainder. -/
theorem saturation_surface {N S T X Y : ℤ} (pos : 0<N) (sn : S≠0) (tn : T≠0)
    (budget : weight N S T<2*N) (sum : X+Y=N+S-T) (prod : X*Y=N*S) (sat : N∣X) :
    3*weight N S T=5*N+3*|N-S-T|-(N-S-T) := by
  have limits := group_bounds (show S+T+(N-S-T)=N by ring) budget
  rcases classify pos sn tn budget sum prod sat with first|second
  · have one : 0≤S := by omega
    have two : T≤0 := by omega
    rw [weight,abs_of_nonneg one,abs_of_nonpos two]
    omega
  · have one : S≤0 := by omega
    have two : 0≤T := by omega
    rw [weight,abs_of_nonpos one,abs_of_nonneg two]
    omega

private theorem saturated_third {n : ℕ} (big : 3<n) {S T X Y : ℤ} (sn : S≠0) (tn : T≠0)
    (budget : 3*weight n S T≤5*n) (sum : X+Y=n+S-T) (prod : X*Y=n*S) (sat : (n:ℤ)∣X) :
    1<n.gcd Y.natAbs ∧ n.gcd Y.natAbs<n := by
  have pos : (0:ℤ)<n := by omega
  have size : weight n S T<2*n := by omega
  have forced := saturation_surface pos sn tn size sum prod sat
  have rem : (n:ℤ)-S-T=0 := by
    have := le_abs_self ((n:ℤ)-S-T)
    have := abs_nonneg ((n:ℤ)-S-T)
    omega
  obtain ⟨k,hk⟩ := sat
  have sEq : S=k*Y := mul_left_cancel₀ pos.ne' (by rw [←prod,hk]; ring)
  have both : 3*Y=2*(n:ℤ) ∨ 3*Y=(n:ℤ) := by
    rcases root_multiple pos sn tn size sum prod hk with rfl|rfl
    · left; linarith
    · right; linarith
  have nrep : n=3*(n/3) := by rcases both with a|b <;> omega
  have mag : (Y.natAbs:ℤ)=Y := Int.natAbs_of_nonneg (by rcases both with a|b <;> omega)
  have found : n.gcd Y.natAbs=n/3 := by
    rcases both with a|b
    · have eq : Y.natAbs=2*(n/3) := by omega
      exact (congrArg₂ Nat.gcd nrep eq).trans (by rw [Nat.gcd_mul_right]; simp)
    · have eq : Y.natAbs=1*(n/3) := by omega
      exact (congrArg₂ Nat.gcd nrep eq).trans (by rw [Nat.gcd_mul_right]; simp)
  omega

private theorem split_if {n : ℕ} (big : 3<n) {S T : ℤ}
    (square : (Int.sqrt (discriminant n S T))^2=discriminant n S T)
    (handle : ∀ X Y : ℤ, X+Y=n+S-T → X*Y=n*S → (n:ℤ)∣X → 1<n.gcd Y.natAbs ∧ n.gcd Y.natAbs<n) :
    ∃ d∈readouts n S T, 1<d ∧ d<n := by
  let X := high n S T+S
  let Y := low n S T+S
  have prod : X*Y=(n:ℤ)*S := square_shifted_product square
  have sum : X+Y=n+S-T := by dsimp only [X,Y]; linear_combination square_sum square
  have dn : n∣X.natAbs*Y.natAbs := by
    rw [←Int.natAbs_mul,prod,Int.natAbs_mul,Int.natAbs_natCast]
    exact dvd_mul_right ..
  have left (h : 1<n.gcd X.natAbs ∧ n.gcd X.natAbs<n) :
      ∃ d∈readouts n S T, 1<d ∧ d<n := ⟨_,Finset.mem_insert_self ..,h⟩
  have right (h : 1<n.gcd Y.natAbs ∧ n.gcd Y.natAbs<n) :
      ∃ d∈readouts n S T, 1<d ∧ d<n :=
    ⟨_,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),h⟩
  rcases PrimeFactors.SignedBandSquareCertificate.proper_or_whole (by omega : 1<n) dn with p|q|p|q
  · exact left p
  · exact right q
  · exact right (handle X Y sum prod (Int.natAbs_dvd_natAbs.mp (by simpa using p)))
  · exact left (handle Y X ((add_comm Y X).trans sum) ((mul_comm Y X).trans prod)
      (Int.natAbs_dvd_natAbs.mp (by simpa using q)))

/-- The factor 5/3 works inclusively for arbitrary nonzero integer S and T. -/
theorem square_splits {n : ℕ} (big : 3<n) {S T : ℤ} (sn : S≠0) (tn : T≠0)
    (budget : 3*weight n S T≤5*n)
    (square : (Int.sqrt (discriminant n S T))^2=discriminant n S T) :
    ∃ d∈readouts n S T, 1<d ∧ d<n :=
  split_if big square (fun _ _ => saturated_third big sn tn budget)

/-- Some partitions above the uniform 5/3 threshold are certified too. -/
theorem splits_off_surface {n : ℕ} (big : 3<n) {S T : ℤ} (sn : S≠0) (tn : T≠0)
    (budget : weight n S T<2*n)
    (off : 3*weight n S T≠5*n+3*|(n:ℤ)-S-T|-(n-S-T))
    (square : (Int.sqrt (discriminant n S T))^2=discriminant n S T) :
    ∃ d∈readouts n S T, 1<d ∧ d<n :=
  split_if big square (fun _ _ sum prod sat => False.elim
    (off (saturation_surface (by omega) sn tn budget sum prod sat)))

/-- All positive disjoint portions of an unsigned expansion satisfy the
budget, in any base and for any choice of how to split its coefficients. -/
theorem unsigned {n : ℕ} (big : 3<n) {S T : ℤ} (sp : 0<S) (tp : 0<T)
    (remain : S+T≤n) (square : (Int.sqrt (discriminant n S T))^2=discriminant n S T) :
    ∃ d∈readouts n S T, 1<d ∧ d<n := by
  apply square_splits big sp.ne' tp.ne' _ square
  rw [weight,abs_of_nonneg sp.le,abs_of_nonneg tp.le,abs_of_nonneg (by omega : 0≤(n:ℤ)-S-T)]
  omega

/-- S=4m+2, T=-m, N=3m+1 gives the exact roots 2m and -2m-1. The
shifted roots are 2N and 2m+1, the latter coprime to N by Bézout. -/
theorem sharp_example (m : ℕ) :
    let n := 3*m+1
    let S : ℤ := 4*m+2
    let T : ℤ := -(m:ℤ)
    discriminant n S T=(4*(m:ℤ)+1)^2 ∧
    3*weight n S T=5*(n:ℤ)+4 ∧ readouts n S T={n,1} := by
  dsimp only
  have den : ((3*m+1:ℕ):ℤ)=3*(m:ℤ)+1 := by push_cast; ring
  have rem : 3*(m:ℤ)+1-(4*m+2)- -m= -1 := by ring
  have disc : discriminant (3*(m:ℤ)+1) (4*m+2) (-m)=(4*m+1)^2 := by unfold discriminant; ring
  have sqrt : Int.sqrt (discriminant (3*(m:ℤ)+1) (4*m+2) (-m))=4*m+1 := by
    rw [disc,pow_two,Int.sqrt_eq,Int.natCast_natAbs,abs_of_nonneg (by positivity)]
  have g : (3*m+1).gcd (2*m+1)=1 := by
    apply Nat.isCoprime_iff_coprime.mp
    exact ⟨-2,3,by push_cast; ring⟩
  have hi : high (3*(m:ℤ)+1) (4*m+2) (-m)=2*m := by rw [high,sqrt,rem]; omega
  have lo : low (3*(m:ℤ)+1) (4*m+2) (-m)= -(2*m+1) := by rw [low,sqrt,rem]; omega
  refine ⟨by rw [den,disc],?_,?_⟩
  · rw [den,weight,rem,abs_of_nonneg (by positivity : 0≤4*(m:ℤ)+2),abs_neg,
      abs_of_nonneg (Int.natCast_nonneg _)]
    norm_num; ring
  · rw [readouts,den,hi,lo,
      show 2*(m:ℤ)+(4*m+2)=((2*(3*m+1):ℕ):ℤ) by push_cast; ring,
      show -(2*(m:ℤ)+1)+(4*m+2)=((2*m+1:ℕ):ℤ) by push_cast; ring,
      Int.natAbs_natCast,Int.natAbs_natCast,g,Nat.gcd_eq_left (dvd_mul_left ..)]

/-- Odd composite failures occur arbitrarily close above the bound. The
ratio of the weight to N is below 5/3 + 1/(3k) for every k>0. -/
theorem odd_composite_sharp (k : ℕ) :
    let m := 10*k+8
    let n := 3*m+1
    let S : ℤ := 4*m+2
    let T : ℤ := -(m:ℤ)
    Odd n ∧ 5∣n ∧ 5<n ∧ S≠0 ∧ T≠0 ∧
    discriminant n S T=(4*(m:ℤ)+1)^2 ∧ readouts n S T={n,1} ∧
    5*(n:ℤ)<3*weight n S T ∧ (k:ℤ)*(3*weight n S T)<(5*(k:ℤ)+1)*n := by
  dsimp only
  obtain ⟨sq,excess,out⟩ := sharp_example (10*k+8)
  refine ⟨⟨15*k+12,by omega⟩,⟨6*k+5,by omega⟩,by omega,by omega,by omega,sq,out,by omega,?_⟩
  rw [excess]; push_cast; nlinarith


/-- Positional contributions of signed digits in little-endian order. -/
noncomputable def radixTerms (B : ℤ) : List ℤ → List ℤ
  | [] => []
  | d::ds => d :: (radixTerms B ds).map (fun c => B*c)

noncomputable def absMass (xs : List ℤ) : ℤ := (xs.map (fun x => |x|)).sum

private theorem abs_sum_le (xs : List ℤ) : |xs.sum|≤absMass xs := by
  induction xs with
  | nil => simp [absMass]
  | cons x xs ih =>
    change |x+xs.sum|≤|x|+absMass xs
    exact (abs_add_le ..).trans (by omega)

private theorem absMass_map (B : ℤ) (bs : 0≤B) (xs : List ℤ) :
    absMass (xs.map (B*·))=B*absMass xs := by
  simp only [absMass,List.map_map,Function.comp_def,abs_mul,abs_of_nonneg bs,List.sum_map_mul_left]

/-- Every possible choice of lower digits, including adjacent and zero
digits, has less than one quarter of the value of the next place. -/
theorem lower_radix_mass {B c : ℤ} (c0 : 0≤c) (base : 4*c+1≤B) (xs : List ℤ)
    (digits : ∀ d∈xs, |d|≤c) : 4*absMass (radixTerms B xs)<B^xs.length := by
  induction xs with
  | nil => simp [radixTerms,absMass]
  | cons d xs ih =>
    have prev := ih (fun z hz => digits z (List.mem_cons_of_mem _ hz))
    have head := digits d (by simp)
    change 4*(|d|+absMass ((radixTerms B xs).map (B*·)))<B^(xs.length+1)
    rw [absMass_map _ (by omega),pow_succ]
    have room : 0≤B^xs.length-1-4*absMass (radixTerms B xs) := by omega
    nlinarith only [mul_nonneg (show 0≤B by omega) room, base, head]

/-- A positive leading digit in base B and arbitrary lower coefficients
bounded by c satisfy the sharp budget whenever B≥4c+1. -/
theorem signed_radix_weight {B c lead : ℤ} (c0 : 0≤c) (base : 4*c+1≤B)
    (pos : 0<lead) (xs : List ℤ) (digits : ∀ d∈xs, |d|≤c) :
    let ws := radixTerms B xs ++ [lead*B^xs.length]
    3*absMass ws < 5*ws.sum := by
  dsimp only
  have B0 : 0≤B := by omega
  have powpos := pow_nonneg B0 xs.length
  have lead0 : 0≤lead*B^xs.length := mul_nonneg pos.le powpos
  have top : B^xs.length≤lead*B^xs.length := by
    nlinarith only [mul_nonneg (show 0≤lead-1 by omega) powpos]
  have low := lower_radix_mass c0 base xs digits
  have signed := (neg_abs_le (radixTerms B xs).sum).trans' (neg_le_neg (abs_sum_le _))
  simp only [absMass,List.map_append,List.map_cons,List.map_nil,List.sum_append,
    List.sum_cons,List.sum_nil,add_zero,abs_of_nonneg lead0]
  change 3*(absMass (radixTerms B xs)+_)<_
  omega

/-- A check on the total digit mass suffices for any three-way partition of
the positions. The selection can therefore precede the square test. -/
theorem chunks_split {n : ℕ} (big : 3<n) (xs ys zs : List ℤ)
    (rep : (xs++ys++zs).sum=n) (budget : 3*absMass (xs++ys++zs)≤5*n)
    (sn : xs.sum≠0) (tn : ys.sum≠0)
    (square : (Int.sqrt (discriminant n xs.sum ys.sum))^2=discriminant n xs.sum ys.sum) :
    ∃ d∈readouts n xs.sum ys.sum, 1<d ∧ d<n := by
  apply square_splits big sn tn _ square
  simp only [List.sum_append] at rep
  rw [weight,show (n:ℤ)-xs.sum-ys.sum=zs.sum by omega]
  simp only [absMass,List.map_append,List.sum_append] at budget
  change 3*(absMass xs+absMass ys+absMass zs)≤5*n at budget
  have := abs_sum_le xs
  have := abs_sum_le ys
  have := abs_sum_le zs
  omega

/-- The selected positions may be any partition of a bounded-coefficient
signed expansion. The digit bound controls the budget for every partition. -/
theorem signed_radix_splits {n : ℕ} (big : 3<n) {B c lead : ℤ} (c0 : 0≤c)
    (base : 4*c+1≤B) (pos : 0<lead) (digits : List ℤ)
    (bound : ∀ d∈digits, |d|≤c) (xs ys zs : List ℤ)
    (partition : (xs++ys++zs).Perm (radixTerms B digits ++ [lead*B^digits.length]))
    (rep : (radixTerms B digits ++ [lead*B^digits.length]).sum=n)
    (sn : xs.sum≠0) (tn : ys.sum≠0)
    (square : (Int.sqrt (discriminant n xs.sum ys.sum))^2=discriminant n xs.sum ys.sum) :
    ∃ d∈readouts n xs.sum ys.sum, 1<d ∧ d<n := by
  apply chunks_split big xs ys zs (partition.sum_eq.trans rep) _ sn tn square
  have mass : absMass (xs++ys++zs)=absMass (radixTerms B digits ++ [lead*B^digits.length]) :=
    (partition.map (fun x => |x|)).sum_eq
  have strict := signed_radix_weight c0 base pos digits bound
  dsimp only at strict
  rw [mass,←rep]
  exact strict.le

/-- 133 has ternary digits 1,2,2,1,1 from the units upward. Its second
and third positions split 133, although every canonical NAF partition misses. -/
theorem ternary_control : Nat.digits 3 133=[1,2,2,1,1] ∧
    ¬SignedBandObstruction.Hit 133 ∧ discriminant 133 6 18=107^2 ∧
    readouts 133 6 18={19,7} := by
  refine ⟨?_,fun h => ?_,by norm_num [discriminant],?_⟩
  · exact Nat.digits_ofDigits 3 (by decide) [1,2,2,1,1] (by simp) (by decide +revert)
  · have := (SignedBandObstruction.three_positive_hit_iff (i:=2) (j:=7) (by decide) (by decide)).1 h
    omega
  · exact gcd_table (p:=19) (q:=7) (A:=18) (a:=1) (B:=6) (b:=1) (by decide) (by decide)

/-- All nine ordinary binary digits of 511 are one. Select positions
{2,5} and {6,7}. Its two canonical NAF digits cannot yield a square. -/
theorem binary_control : Nat.digits 2 511=List.replicate 9 1 ∧
    ¬SignedBandObstruction.Hit 511 ∧ discriminant 511 36 192=229^2 ∧
    readouts 511 36 192={73,7} := by
  refine ⟨?_,(SignedBandObstruction.minus_composites 0).2.2,by norm_num [discriminant],?_⟩
  · exact Nat.digits_ofDigits 2 (by decide) (List.replicate 9 1) (by simp) (by decide +revert)
  exact gcd_table (p:=73) (q:=7) (A:=64) (a:=9) (B:=4) (b:=3) (by decide) (by decide)

end PrimeFactors.SignedBandSharpBudget
