import PrimeFactors.NegativeEightMoments

/-! # A paired congruence for the tame quadratic character at minus eight

The normalized moment differences have a common finite description using
the odd part of their conductors. Symmetry of the tame character supplies
an extra factor two. The sum of the dyadic twists is supported on the
two residue classes where eighth powers are one modulo 64. -/

namespace PrimeFactors.NegativeEightTamePair

open Finset NegativeEightMoments
open private PrimeFactors.EighthClassNumberTransform.blocks PrimeFactors.EighthClassNumberTransform.complete_zero
  from PrimeFactors.EighthClassNumberTransform

private noncomputable abbrev J (n a : ℕ) := jacobiSym (a:ℤ) n

/-- The untwisted integer first moment along one arithmetic progression. -/
noncomputable def weightAt (U n j : ℕ) : ℤ := ∑ t∈range n,(t:ℤ)*J n (j+U*t)

/-- First moment at the common step used for the degree-eight proof. -/
noncomputable abbrev weight (n j : ℕ) := weightAt 512 n j

theorem progression_zero_of_coprime {n U : ℕ} (cop : n.Coprime U) (odd : Odd n) (ns : ¬IsSquare n) (j : ℕ) :
    ∑ t∈range n,J n (j+U*t)=0 := by
  let f (t : ℕ) := (j+U*t)%n
  have inj : Set.InjOn f (range n) := by
    intro x hx y hy eq
    have same : j+U*x≡j+U*y [MOD n] := eq
    exact (Nat.ModEq.cancel_left_of_coprime cop (same.add_left_cancel' j)).eq_of_lt_of_lt
      (mem_range.mp hx) (mem_range.mp hy)
  have cover : (range n).image f=range n := by
    apply eq_of_subset_of_card_le _ (by rw [card_image_of_injOn inj])
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (Nat.mod_lt _ odd.pos)
  have perm := sum_image (f:=fun x => J n x) inj
  rw [cover] at perm
  rw [←PrimeFactors.EighthClassNumberTransform.complete_zero odd ns,perm]
  apply sum_congr rfl
  intro t _
  exact (jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _))).symm

theorem weightAt_neg {n U j : ℕ} (cop : n.Coprime U) (one : n%8=1) (ns : ¬IsSquare n) (le : j≤U) :
    weightAt U n (U-j) = -weightAt U n j := by
  have odd : Odd n := Nat.odd_iff.mpr (by omega)
  have sym (t : ℕ) (small : t<n) :
      J n (U-j+U*(n-1-t))=J n (j+U*t) := by
    have eq : ((U-j+U*(n-1-t):ℕ):ℤ) = U*(n:ℤ)-((j:ℤ)+U*t) := by
      push_cast [Nat.cast_sub le,Nat.cast_sub (by omega : t≤n-1),Nat.cast_sub (by omega : 1≤n)]
      ring
    have modeq : (U*(n:ℤ)-((j:ℤ)+U*t))≡-((j:ℤ)+U*t) [ZMOD (n:ℤ)] := by
      rw [Int.modEq_iff_dvd]; exact ⟨-U,by ring⟩
    unfold J
    rw [eq,jacobiSym.mod_left' modeq,jacobiSym.neg _ odd]
    simp [ZMod.χ₄_nat_one_mod_four (by omega : n%4=1)]
  unfold weightAt
  conv_lhs => rw [←sum_range_reflect _ n]
  calc
    _ = ∑ t∈range n,(((n:ℤ)-1)*J n (j+U*t)-(t:ℤ)*J n (j+U*t)) := by
      apply sum_congr rfl
      intro t ht
      rw [sym t (mem_range.mp ht),show ((n-1-t:ℕ):ℤ)=n-1-t by have := mem_range.mp ht; omega]
      ring
    _ = _ := by rw [sum_sub_distrib,←mul_sum,progression_zero_of_coprime cop odd ns]; ring

private theorem progression_zero {n : ℕ} (odd : Odd n) (ns : ¬IsSquare n) (j : ℕ) :
    ∑ t∈range n,J n (j+512*t)=0 :=
  progression_zero_of_coprime ((Nat.coprime_two_right.mpr odd).pow_right 9) odd ns j

private theorem weight_neg {n j : ℕ} (one : n%8=1) (ns : ¬IsSquare n) (le : j≤512) :
    weight n (512-j) = -weight n j :=
  weightAt_neg ((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).pow_right 9) one ns le

private theorem taylor (j h : ℤ) (k : ℕ) : ∃ u : ℤ,
    (j+h)^(k+1)=j^(k+1)+(k+1:ℕ)*j^k*h+h^2*u := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨u,eq⟩ := ih
    refine ⟨((k+1:ℕ):ℤ)*j^k+u*(j+h),?_⟩
    rw [pow_succ (j+h),eq]
    push_cast
    ring

private def tail (d a : ℤ) := -60*a^7+42*d^2*a^5-20*d^4*a^3+3*d^6*a

private theorem expansion (n j t : ℤ) :
    (262144:ℤ) ∣ (power9 (512*n) (j+512*t)+90*(j+512*t))-
      ((power9 (512*n) j+90*j)+90*512*t*(1-j^8)) := by
  have P (d a : ℤ) : power9 d a= -10*a^9+45*d*a^8+d^2*tail d a := by unfold power9 tail; ring
  obtain ⟨u,h9⟩ := taylor j (512*t) 8
  obtain ⟨v,h8⟩ := taylor j (512*t) 7
  norm_num at h9 h8
  refine ⟨-10*t^2*u+45*n*t*(8*j^7+512*t*v)+n^2*(tail (512*n) (j+512*t)-tail (512*n) j),?_⟩
  rw [P,P,h9,h8]
  ring

noncomputable def measure (n : ℕ) (c : ℕ → ℤ) : ℤ :=
  ∑ j∈range 512,c j*weight n j*((j:ℤ)^8-1)

noncomputable def twist (n : ℕ) (c : ℕ → ℤ) (a : ℕ) : ℤ := c a*J n a

/-- Refining to a common period isolates an integral tame moment. The
congruence has numerator modulus 512² before any divisions. -/
theorem scaled_moment {n : ℕ} (odd : Odd n) (ns : ¬IsSquare n) (c : ℕ → ℤ)
    (period : ∀ j t, c (j+512*t)=c j) :
    (262144:ℤ) ∣ moment (512*n) (twist n c)+90*first (512*n) (twist n c)+
      90*512*measure n c := by
  let P (x : ℕ) := power9 (512*(n:ℤ)) x+90*(x:ℤ)
  let Q (j t : ℕ) := P j+90*512*(t:ℤ)*(1-(j:ℤ)^8)
  let X (j t : ℕ) := c j*J n (j+512*t)
  have hsum : moment (512*n) (twist n c)+90*first (512*n) (twist n c)=
      ∑ j∈range 512,∑ t∈range n,X j t*P (j+512*t) := by
    unfold moment first
    rw [mul_sum,←sum_add_distrib,show 512*n=n*512 by omega,
      PrimeFactors.EighthClassNumberTransform.blocks]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro t _
    simp only [twist,P,X,Nat.cast_mul,Nat.cast_ofNat,Nat.mul_comm t 512,period]
    ring_nf
  have comparison (j : ℕ) : ∑ t∈range n,X j t*Q j t=
      (-90*512)*(c j*weight n j*((j:ℤ)^8-1)) := by
    have eq (t : ℕ) : X j t*Q j t=c j*P j*J n (j+512*t)+
        (90*512*c j*(1-(j:ℤ)^8))*((t:ℤ)*J n (j+512*t)) := by dsimp [X,Q]; ring
    simp_rw [eq,sum_add_distrib,←mul_sum,progression_zero odd ns]
    unfold weight weightAt
    ring
  have divisible : (262144:ℤ) ∣
      ∑ j∈range 512,∑ t∈range n,X j t*(P (j+512*t)-Q j t) := by
    apply dvd_sum
    intro j _
    apply dvd_sum
    intro t _
    apply dvd_mul_of_dvd_right
    simpa [P,Q] using expansion (n:ℤ) j t
  simp_rw [mul_sub,sum_sub_distrib,comparison] at divisible
  rw [←mul_sum] at divisible
  rw [hsum]
  unfold measure
  simpa only [sub_eq_add_neg,neg_mul,neg_neg] using divisible

noncomputable abbrev c4 (j : ℕ) : ℤ := ZMod.χ₄ j
noncomputable abbrev c8 (j : ℕ) : ℤ := ZMod.χ₈' j

private theorem split_sum (f : ℕ → ℤ) (f0 : f 0=0) (fm : f 256=0) :
    ∑ j∈range 512,f j=∑ i∈range 256,(f (i+1)+f (512-(i+1))) := by
  have slide : ∑ i∈range 256,f (i+1)=∑ i∈range 256,f i := by
    have h := sum_range_succ' f 256
    rw [sum_range_succ,f0,fm] at h
    omega
  rw [show 512=256+256 by decide,sum_range_add,sum_add_distrib,slide]
  congr 1
  conv_lhs => rw [←sum_range_reflect _ 256]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  congr 1
  omega

/-- Integer checks at 256 dyadic representatives, independent of n.
The tuple consists of the two reflections, the individual factors 64,
and the factor 256 when the two dyadic characters are added. -/
private noncomputable def localCheck (j : ℕ) : Prop :=
  let u := (j:ℤ)^8+((512-j:ℕ):ℤ)^8-2
  c4 (512-j)= -c4 j ∧ c8 (512-j)= -c8 j ∧
    64 ∣ c4 j*u ∧ 64 ∣ c8 j*u ∧ 256 ∣ (c4 j+c8 j)*u

private noncomputable instance (j : ℕ) : Decidable (localCheck j) := by unfold localCheck; infer_instance

private theorem local_table : ∀ i : Fin 256, localCheck (i.val+1) := by decide +kernel

private theorem measure_divisor {n : ℕ} (one : n%8=1) (ns : ¬IsSquare n)
    {c : ℕ → ℤ} {m : ℤ} (z0 : c 0=0) (zm : c 256=0)
    (row : ∀ i : Fin 256, let j:=i.val+1
      c (512-j)= -c j ∧ m∣c j*((j:ℤ)^8+((512-j:ℕ):ℤ)^8-2)) :
    m∣measure n c := by
  unfold measure
  rw [split_sum _ (by simp [z0]) (by simp [zm])]
  apply dvd_sum
  intro i hi
  let j := i+1
  have fit := mem_range.mp hi
  obtain ⟨opposite,factor⟩ := row ⟨i,fit⟩
  change m∣c j*weight n j*((j:ℤ)^8-1)+c (512-j)*weight n (512-j)*(((512-j:ℕ):ℤ)^8-1)
  rw [opposite,weight_neg one ns (by dsimp [j]; omega)]
  convert dvd_mul_of_dvd_right factor (weight n j) using 1
  ring

theorem measure_congruences {n : ℕ} (one : n%8=1) (ns : ¬IsSquare n) :
    64∣measure n c4 ∧ 64∣measure n c8 ∧ 256∣measure n c4+measure n c8 := by
  have both := measure_divisor (c:=fun j => c4 j+c8 j) (m:=256) one ns (by decide) (by decide)
    (fun i => by obtain ⟨a,b,_,_,e⟩ := local_table i; exact ⟨by dsimp only; rw [a,b]; ring,e⟩)
  simp only [measure,add_mul,sum_add_distrib] at both
  exact ⟨measure_divisor one ns (by decide) (by decide)
    (fun i => ⟨(local_table i).1,(local_table i).2.2.1⟩),
    measure_divisor one ns (by decide) (by decide)
    (fun i => ⟨(local_table i).2.1,(local_table i).2.2.2.1⟩),both⟩

/-- Difference of the two normalized finite Bernoulli moments. -/
noncomputable def gap (d : ℕ) (χ : ℕ → ℤ) : ℚ :=
  value d χ+(first d χ:ℚ)/(d:ℚ)

private theorem expression {n : ℕ} (odd : Odd n) (ns : ¬IsSquare n) (c : ℕ → ℤ)
    (period : ∀ j t, c (j+512*t)=c j) :
    ∃ u : ℤ, (45*(n:ℚ))*gap (512*n) (twist n c)=(256:ℚ)*u-45*measure n c := by
  obtain ⟨u,eq⟩ := scaled_moment odd ns c period
  have n0 : (n:ℚ) ≠ 0 := by exact_mod_cast odd.pos.ne'
  have q := congrArg (fun z : ℤ => (z:ℚ)) eq
  push_cast at q
  refine ⟨u,?_⟩
  calc
    _ = ((moment (512*n) (twist n c):ℚ)+90*first (512*n) (twist n c))/1024 := by
      unfold gap value
      push_cast
      field_simp
      ring
    _ = _ := by linarith only [q]

private theorem c4_period (j t : ℕ) : c4 (j+512*t)=c4 j := by
  apply congrArg ZMod.χ₄
  push_cast
  rw [show (512:ZMod 4)=0 by decide,zero_mul,add_zero]
private theorem c8_period (j t : ℕ) : c8 (j+512*t)=c8 j := by
  apply congrArg ZMod.χ₈'
  push_cast
  rw [show (512:ZMod 8)=0 by decide,zero_mul,add_zero]

/-- For every odd nonsquare n≡1 mod 8, the individual gaps vanish modulo
64, and their sum vanishes modulo 256 in the rationals with odd
denominator. The explicit common odd denominator is 45n. -/
theorem common_congruences {n : ℕ} (one : n%8=1) (ns : ¬IsSquare n) :
    let g₄ := gap (512*n) (twist n c4)
    let g₈ := gap (512*n) (twist n c8)
    Delta 6 g₄ 0 ∧ Delta 6 g₈ 0 ∧ Delta 8 (g₄+g₈) 0 := by
  have odd : Odd n := Nat.odd_iff.mpr (by omega)
  have w : Odd (45*(n:ℤ)) := (by decide : Odd (45:ℤ)).mul (by exact_mod_cast odd)
  obtain ⟨u,hu⟩ := expression odd ns c4 c4_period
  obtain ⟨v,hv⟩ := expression odd ns c8 c8_period
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := measure_congruences one ns
  have qa := congrArg (fun z : ℤ => (z:ℚ)) ha
  have qb := congrArg (fun z : ℤ => (z:ℚ)) hb
  have qc := congrArg (fun z : ℤ => (z:ℚ)) hc
  push_cast at qa qb qc
  refine ⟨⟨4*u-45*a,45*n,w,?_⟩,⟨4*v-45*b,45*n,w,?_⟩,⟨u+v-45*c,45*n,w,?_⟩⟩
  · push_cast; rw [sub_zero,hu]; linarith only [qa]
  · push_cast; rw [sub_zero,hv]; linarith only [qb]
  · push_cast; rw [sub_zero,mul_add,hu,hv]; linarith only [qc]

private theorem refinement {d : ℕ} {χ : ℕ → ℤ} (period : Function.Periodic χ d)
    (zero : ∑ a∈range d,χ a=0) (r : ℕ) : gap (2^r*d) χ=gap d χ := by
  obtain ⟨m,f⟩ := refine_dyadic period zero r
  unfold gap value
  rw [m,f]
  push_cast
  by_cases eq : d=0
  · simp [eq]
  · have nz : (d:ℚ)≠0 := by exact_mod_cast eq
    field_simp
    ring

private theorem anti_twist {n k : ℕ} {c : ℕ → ℤ}
    (anti : ∀ a, c (a+k*n)= -c a) :
    Function.Periodic (twist n c) (2*(k*n)) ∧ ∑ a∈range (2*(k*n)),twist n c a=0 := by
  have flip (a : ℕ) : twist n c (a+k*n)= -twist n c a := by
    have same : a+k*n≡a [MOD n] := by simp [Nat.ModEq]
    unfold twist J
    rw [jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr same),anti]
    ring
  constructor
  · intro x
    rw [two_mul,←Nat.add_assoc,flip,flip,neg_neg]
  · rw [two_mul,sum_range_add]
    simp_rw [Nat.add_comm (k*n) _,flip,sum_neg_distrib,add_neg_cancel]

private theorem anti4 {n : ℕ} (one : n%8=1) (a : ℕ) : c4 (a+2*n)= -c4 a := by
  have c : ((a+2*n:ℕ):ZMod 4)=((a+2:ℕ):ZMod 4) :=
    (ZMod.natCast_eq_natCast_iff ..).mpr (by change (a+2*n)%4=(a+2)%4; omega)
  have tab : ∀ z : ZMod 4, ZMod.χ₄ (z+2)= -ZMod.χ₄ z := by decide
  unfold c4
  rw [c]
  push_cast
  exact tab _
private theorem anti8 {n : ℕ} (one : n%8=1) (a : ℕ) : c8 (a+4*n)= -c8 a := by
  have c : ((a+4*n:ℕ):ZMod 8)=((a+4:ℕ):ZMod 8) :=
    (ZMod.natCast_eq_natCast_iff ..).mpr (by change (a+4*n)%8=(a+4)%8; omega)
  have tab : ∀ z : ZMod 8, ZMod.χ₈' (z+4)= -ZMod.χ₈' z := by decide
  unfold c8
  rw [c]
  push_cast
  exact tab _

/-- The finite congruences directly on the original periods 4n and 8n.
Only the separate interpretation as L-values and class numbers uses the
analytic Bernoulli and class-number formulas. -/
theorem native_periods {n : ℕ} (one : n%8=1) (ns : ¬IsSquare n) :
    let g₄ := gap (4*n) (twist n c4)
    let g₈ := gap (8*n) (twist n c8)
    Delta 6 g₄ 0 ∧ Delta 6 g₈ 0 ∧ Delta 8 (g₄+g₈) 0 := by
  obtain ⟨p4,z4⟩ := anti_twist (anti4 one)
  obtain ⟨p8,z8⟩ := anti_twist (anti8 one)
  have r4 := refinement p4 z4 7
  have r8 := refinement p8 z8 6
  rw [show 2^7*(2*(2*n))=512*n by ring,show 2*(2*n)=4*n by ring] at r4
  rw [show 2^6*(2*(4*n))=512*n by ring,show 2*(4*n)=8*n by ring] at r8
  simpa only [r4,r8] using common_congruences one ns

end PrimeFactors.NegativeEightTamePair
