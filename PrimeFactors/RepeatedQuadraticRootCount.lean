import PrimeFactors.MonicQuadraticRootCount
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Exact multiplicity and average for a repeated quadratic root -/
namespace PrimeFactors.RepeatedQuadraticRootCount

open Finset MonicQuadraticRootCount

private theorem square_mod {s a z : ℕ} (sp : 0<s) (sf : Squarefree a) :
    s^2*a∣z^2 ↔ s*a∣z := by
  constructor
  · intro h
    obtain ⟨k,rfl⟩:= (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp ((dvd_mul_right (s^2) a).trans h)
    rw [mul_pow] at h
    have ad : a∣k:= (sf.dvd_pow_iff_dvd (by decide : 2≠0)).mp (Nat.dvd_of_mul_dvd_mul_left (pow_pos sp _) h)
    exact Nat.mul_dvd_mul_left _ ad
  · rintro ⟨k,rfl⟩; exact ⟨a*k^2,by ring⟩

/-- In a squarefree decomposition d=s²a, every t with t²|d divides s. -/
theorem largest {s a t : ℕ} (sp : 0<s) (ap : 0<a) (sf : Squarefree a)
    (ht : t^2∣s^2*a) : t∣s := by
  obtain ⟨k,hk⟩:=ht
  have multiple : s^2*a∣(t*k)^2 := ⟨k,by rw [hk]; ring⟩
  obtain ⟨v,hv⟩:= (square_mod sp sf).mp multiple
  have eq : (s*a)*s=(s*a)*(t*v) := by
    calc (s*a)*s=s^2*a := by ring
         _ = t*(t*k) := by rw [hk]; ring
         _ = _ := by rw [hv]; ring
  exact ⟨v,Nat.eq_of_mul_eq_mul_left (Nat.mul_pos sp ap) eq⟩

private noncomputable def zeros (d : ℕ) := (range d).filter fun z=>d∣z^2

private theorem zero_card {s a : ℕ} (sp : 0<s) (ap : 0<a) (sf : Squarefree a) :
    (zeros (s^2*a)).card=s := by
  let f:=fun k : ℕ=>(s*a)*k
  have inj : Function.Injective f:=fun _ _ h=>Nat.eq_of_mul_eq_mul_left (Nat.mul_pos sp ap) h
  have bound : s^2*a=(s*a)*s:=by ring
  have eq : zeros (s^2*a)=(range s).image f := by
    ext z
    simp only [zeros,mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨hz,hd⟩
      obtain ⟨k,hk⟩:=(square_mod sp sf).mp hd
      exact ⟨k,Nat.lt_of_mul_lt_mul_left (by simpa only [←hk,←bound] using hz : (s*a)*k<(s*a)*s),hk.symm⟩
    · rintro ⟨k,hk,rfl⟩
      exact ⟨bound ▸ Nat.mul_lt_mul_of_pos_left hk (Nat.mul_pos sp ap),(square_mod sp sf).mpr (dvd_mul_right ..)⟩
  rw [eq,card_image_of_injective _ inj,card_range]

private theorem translate {d : ℕ} (dp : 0<d) (v : ℤ) :
    (roots d (2*v) (v^2)).card=(zeros d).card := by
  letI : NeZero d:=⟨dp.ne'⟩
  have test (x : ℕ) : (d:ℤ)∣(x:ℤ)^2+2*v*x+v^2 ↔ ((x:ZMod d)+v)^2=0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; ring_nf
  have qt (z : ℕ) : d∣z^2 ↔ (z:ZMod d)^2=0 := by rw [←Nat.cast_pow,ZMod.natCast_zmod_eq_zero_iff_dvd]
  apply card_bij (s:=roots d (2*v) (v^2)) (t:=zeros d) (fun x _ => ((x:ZMod d)+v).val)
  · intro x hx
    refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),(qt _).mpr ?_⟩
    rw [ZMod.natCast_zmod_val]
    exact (test x).mp (mem_filter.mp hx).2
  · intro x hx y hy he
    have hh : (x:ZMod d)+v=(y:ZMod d)+v:=ZMod.val_injective d he
    exact ((ZMod.natCast_eq_natCast_iff ..).mp (add_right_cancel hh)).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp hx).1) (mem_range.mp (mem_filter.mp hy).1)
  · intro z hz
    let x:=((z:ZMod d)-v).val
    have eq : (x:ZMod d)+v=z:=by rw [show (x:ZMod d)=(z:ZMod d)-v from ZMod.natCast_zmod_val ..]; abel
    refine ⟨x,mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),(test x).mpr ?_⟩,?_⟩
    · rw [eq]; exact (qt _).mp (mem_filter.mp hz).2
    · rw [eq,ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hz).1)]

/-- A zero integer discriminant makes the polynomial an integer square. -/
theorem repeated {d s a : ℕ} (sp : 0<s) (ap : 0<a) (sf : Squarefree a)
    (dec : d=s^2*a) {b c : ℤ} (zero : b^2-4*c=0) :
    (roots d b c).card=s := by
  have even : b%2=0:=by
    have h : b*b%2=0 := by rw [←sq,show b^2=4*c by linarith]; omega
    rw [Int.mul_emod] at h
    by_contra bad
    have rem : b%2=1:=by omega
    norm_num [rem] at h
  let v:=b/2
  have eb : b=2*v:=by dsimp [v]; omega
  have ec : c=v^2 := by rw [eb] at zero; nlinarith
  rw [eb,ec,dec,translate (Nat.mul_pos (pow_pos sp _) ap),zero_card sp ap sf]

private theorem spread (U : ℕ) (f : ℕ→ℕ) (root : ∀ i<U, 0<f i ∧ f i^2∣i+1) :
    (∑ i∈range U,f i)≤∑ t∈Icc 1 U.sqrt,t*(U/t^2) := by
  have maps : Set.MapsTo f (range U : Finset ℕ) (Icc 1 U.sqrt) := by
    intro i hi
    have lt:=mem_range.mp hi
    have ⟨fp,hf⟩:=root i lt
    exact mem_Icc.mpr ⟨fp,Nat.le_sqrt'.mpr ((Nat.le_of_dvd (by omega) hf).trans (by omega))⟩
  rw [←sum_fiberwise_of_maps_to maps]
  apply sum_le_sum; intro t ht
  have sub : ((range U).filter fun i=>f i=t)⊆(range U).filter fun i=>t^2∣i+1 := by
    intro i hi; obtain ⟨h,hh⟩:= mem_filter.mp hi
    exact mem_filter.mpr ⟨h,hh ▸ (root i (mem_range.mp h)).2⟩
  calc _ = ((range U).filter fun i=>f i=t).card*t := by
         apply (sum_congr rfl fun i hi=>(mem_filter.mp hi).2).trans
         simp
       _ ≤ _ := by rw [mul_comm t,←Nat.card_multiples U (t^2)]; exact Nat.mul_le_mul_right _ (card_le_card sub)

/-- Average root count is at most the harmonic number through sqrt U.
Moduli are exactly 1 through U, all with equal weight. -/
theorem harmonic_total (U : ℕ) {b c : ℤ} (zero : b^2-4*c=0) :
    (∑ i∈range U,((roots (i+1) b c).card:ℝ))≤(U:ℝ)*(harmonic U.sqrt:ℝ) := by
  let f:=fun i=>(roots (i+1) b c).card
  have h:=spread U f (by
    intro i _
    obtain ⟨a,s,ap,sp,dec,sf⟩:=Nat.sq_mul_squarefree_of_pos (Nat.succ_pos i)
    have eq : f i=s:=repeated sp ap sf dec.symm zero
    rw [eq]; exact ⟨sp,⟨a,dec.symm⟩⟩)
  have hc : (∑ i∈range U,(f i:ℝ))≤∑ t∈Icc 1 U.sqrt,(t:ℝ)*(U/t^2:ℕ) := by exact_mod_cast h
  apply hc.trans
  rw [harmonic_eq_sum_Icc,Rat.cast_sum,mul_sum]
  apply sum_le_sum; intro t ht
  have tpos : (0:ℝ)<t:=by exact_mod_cast (mem_Icc.mp ht).1
  have div:=Nat.cast_div_le (α:=ℝ) (m:=U) (n:=t^2)
  rw [Nat.cast_pow] at div
  simp only [Rat.cast_inv,Rat.cast_natCast]
  exact (mul_le_mul_of_nonneg_left div tpos.le).trans_eq (by field_simp; ring)

end PrimeFactors.RepeatedQuadraticRootCount
