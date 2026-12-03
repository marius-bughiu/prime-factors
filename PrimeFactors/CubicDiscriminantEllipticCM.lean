import PrimeFactors.CubicDiscriminantElliptic
import PrimeFactors.FrobeniusFixedCounts

/-! The two rational integral-j fibers give one signed reading, including
the exact split/inert criterion for its vanishing. -/
namespace PrimeFactors.CubicDiscriminantEllipticCM

open Finset CubicDiscriminantElliptic CubicDiscriminantGate
open scoped Classical
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

private theorem three (np : p≠3) : (3:ZMod p)≠0:=by
  intro h;exact np ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_three).mp
    ((ZMod.natCast_zmod_eq_zero_iff_dvd 3 p).mp h))

private noncomputable def cubes {p : ℕ} [Fact p.Prime] (t : ZMod p) := univ.filter fun x : ZMod p=>x^3=t

private theorem kernel_card (dv : 3∣p-1) : (cubes (1:ZMod p)).card=3 := by
  let U:=univ.filter fun u : (ZMod p)ˣ=>u^3=1
  have E : cubes (1:ZMod p)=U.image Units.val := by
    ext x; simp only [cubes,U,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro h
      have nz:x≠0:=by rintro rfl;simp at h
      exact ⟨Units.mk0 x nz,Units.ext h,rfl⟩
    · rintro ⟨u,h,rfl⟩;exact congrArg Units.val h
  rw [E,card_image_of_injective _ (fun _ _ h=>Units.ext h)]
  simpa only [U,ZMod.card_units,Nat.gcd_eq_left dv] using FrobeniusFixedCounts.cyclic_count (ZMod p)ˣ 3

private theorem square_neg (dv : 3∣p-1) : IsSquare (-3:ZMod p) := by
  have diff : ¬ cubes (1:ZMod p)⊆{1}:=by
    intro sub;have c:=card_le_card sub;rw [kernel_card dv,card_singleton] at c;omega
  obtain ⟨u,mem,ne⟩:=not_subset.mp diff
  have eq:=(mem_filter.mp mem).2
  have quad : (u-1)*(u^2+u+1)=0:=by linear_combination eq
  have zero:=(mul_eq_zero.mp quad).resolve_left (sub_ne_zero.mpr (fun h=>ne (mem_singleton.mpr h)))
  exact ⟨2*u+1,by linear_combination -4*zero⟩

private theorem weighted_cubes (dv : 3∣p-1) (f : ZMod p→ℤ) :
    3∣(∑x : ZMod p,f (x^3))-f 0 := by
  have mult (t : ZMod p) (nz : t≠0) : 3∣(cubes t).card:=by
    by_cases hit:(cubes t).Nonempty
    · obtain ⟨u,hu⟩:=hit
      have eq:=(mem_filter.mp hu).2
      have un:u≠0:=by rintro rfl;simp at eq;exact nz eq.symm
      let e:=Equiv.mulLeft₀ u un
      have E:(cubes (1:ZMod p)).map e.toEmbedding=cubes t:=by
        ext z;obtain ⟨x,rfl⟩:=e.surjective z
        rw [mem_map_equiv,e.symm_apply_apply]
        simp only [cubes,mem_filter,mem_univ,true_and,e,Equiv.mulLeft₀_apply,mul_pow,eq]
        exact ⟨fun h=>by rw [h,mul_one],fun h=>mul_left_cancel₀ nz (h.trans (mul_one t).symm)⟩
      rw [←E,card_map,kernel_card dv]
    · rw [not_nonempty_iff_eq_empty.mp hit,card_empty];exact dvd_zero _
  let u:=fun t : ZMod p => ((cubes t).card:ℤ)*f t
  have E : (∑x : ZMod p,f (x^3))=∑t,u t:=by
    rw [←sum_fiberwise univ (fun x : ZMod p=>x^3) (fun x=>f (x^3))]
    apply sum_congr rfl;intro t _
    rw [sum_congr rfl (fun x hx=>congrArg f (mem_filter.mp hx).2),sum_const,nsmul_eq_mul];rfl
  have zero : cubes (0:ZMod p)={0}:=by ext x;simp [cubes]
  rw [E,←sum_erase_add _ u (mem_univ (0:ZMod p)),show u 0=f 0 by simp [u,zero],add_sub_cancel_right]
  apply Finset.dvd_sum
  intro t ht
  exact dvd_mul_of_dvd_left (show (3:ℤ)∣(cubes t).card by exact_mod_cast mult t (ne_of_mem_erase ht)) _

private theorem inert (op : p≠2) (nd : ¬3∣p-1) : bias (0:ZMod p)=0 := by
  have cp:(Nat.card (ZMod p)ˣ).Coprime 3:=by
    rw [Nat.card_eq_fintype_card,ZMod.card_units,Nat.coprime_comm,Nat.prime_three.coprime_iff_not_dvd];exact nd
  have sur : Function.Surjective (fun x : ZMod p=>x^3):=by
    intro y;by_cases zero:y=0
    · exact ⟨0,by simp [zero]⟩
    obtain ⟨u,h⟩:=cp.pow_left_bijective.surjective (Units.mk0 y zero)
    exact ⟨u,congrArg Units.val h⟩
  let e:=Equiv.ofBijective (fun x : ZMod p=>x^3) ⟨Finite.injective_iff_surjective.mpr sur,sur⟩
  have four : (-4:ZMod p)≠0:=neg_ne_zero.mpr (by rw [show (4:ZMod p)=2^2 by ring];exact pow_ne_zero _ (two_ne op))
  let a:=(Equiv.mulLeft₀ (-4:ZMod p) four).trans (Equiv.subRight 27)
  have norm (s : ZMod p) : disc 0 s=a (e s):=by change disc 0 s=(-4)*s^3-27;unfold disc;ring
  unfold bias;simp_rw [norm];rw [Equiv.sum_comp e (fun x=>quadraticChar (ZMod p) (a x)),Equiv.sum_comp a]
  exact quadraticChar_sum_zero (by rwa [ZMod.ringChar_zmod_n])

/-- Conversely a split prime has signed row sum 1 modulo 3. -/
theorem split (np : p≠3) (dv : 3∣p-1) : 3∣bias (0:ZMod p)-1 := by
  let χ:=quadraticChar (ZMod p)
  have h:=weighted_cubes dv (fun x=>χ (-4*x-27))
  have square : χ (-27)=1:=by
    rw [show (-27:ZMod p)= -3*3^2 by ring,map_mul,quadraticChar_sq_one' (three np),
      (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr (three np))).mpr (square_neg dv),mul_one]
  simpa only [bias,disc,zero_pow (by decide : 2≠0),zero_pow (by decide : 3≠0),zero_mul,mul_zero,
    zero_sub,sub_zero,add_zero,neg_mul,zero_add,square,χ] using h

/-- Two apparently different rational CM fibers have precisely the same trace. -/
theorem same (op : p≠2) (np : p≠3) : bias (-6:ZMod p)=bias (0:ZMod p) := by
  let χ:=quadraticChar (ZMod p)
  let e:=(Equiv.mulLeft₀ (-3:ZMod p) (neg_ne_zero.mpr (three np))).trans (Equiv.addLeft 3)
  have row (s : ZMod p) : disc (-6) (e s)= -27*disc 0 s:=by
    change disc (-6) (3+(-3)*s)=_;unfold disc;ring
  have twist : bias (-6:ZMod p)=χ (-27)*bias (0:ZMod p):=by
    unfold bias;rw [←Equiv.sum_comp e (fun s=>χ (disc (-6) s))]
    simp only [row,map_mul,←mul_sum,χ]
  rw [twist]
  by_cases dv:3∣p-1
  · rw [show (-27:ZMod p)= -3*3^2 by ring,map_mul,quadraticChar_sq_one' (three np),
      (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr (three np))).mpr (square_neg dv)]
    ring
  · rw [inert op dv,mul_zero]

theorem vanishes (op : p≠2) (np : p≠3) : bias (0:ZMod p)=0 ↔ p%3=2 := by
  have n3 : ¬3∣p:=fun h=>np ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (Fact.out : p.Prime)).mp h).symm
  have pos:=(Fact.out : p.Prime).pos
  by_cases dv:3∣p-1
  · have h:=split np dv
    have ne : bias (0:ZMod p)≠0:=by intro z;rw [z] at h;norm_num at h
    omega
  · rw [inert op dv];omega

/-- Both rational CM specializations give one observation on an odd semiprime;
it is zero precisely when at least one hidden prime is 2 modulo 3. -/
theorem product_law (co : p.Coprime q) (op : p≠2) (np : p≠3) (oq : q≠2) (nq : q≠3) :
    reading p q (-6)=reading p q 0 ∧ (reading p q 0=0 ↔ p%3=2 ∨ q%3=2) := by
  rw [product co,product co]
  simp only [Int.cast_neg,Int.cast_ofNat,Int.cast_zero,same op np,same oq nq,mul_eq_zero,
    vanishes op np,vanishes oq nq,true_and]

/-- A public remainder alone suffices on this branch, without visiting a row. -/
theorem public_zero (co : p.Coprime q) (op : p≠2) (np : p≠3) (oq : q≠2) (nq : q≠3)
    (visible : (p*q)%3=2) : reading p q 0=0 ∧ reading p q (-6)=0 := by
  obtain ⟨eq,criterion⟩:=product_law co op np oq nq
  have pq : p%3=2 ∨ q%3=2:=by
    rw [Nat.mul_mod] at visible
    have left := Nat.mod_lt p (by decide : 0<3)
    have right := Nat.mod_lt q (by decide : 0<3)
    interval_cases p%3 <;> interval_cases q%3 <;> norm_num at *
  exact ⟨criterion.mpr pq,eq.trans (criterion.mpr pq)⟩

end PrimeFactors.CubicDiscriminantEllipticCM
