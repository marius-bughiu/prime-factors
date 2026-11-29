import PrimeFactors.PlusGridAffineSpan
import PrimeFactors.PlusGridNewtonInversion

/-! # The ordinary dot product on the positive-grid input words

The recursive reflection ordering lists every allowed site exactly once.
This expresses the affine independence test using standard finite vectors. -/

namespace PrimeFactors.PlusGridAffineCoordinates

open Finset HalfIndicatorKernel PlusGridAffineLifts PlusGridAffineSpan

/-- Original numerator for a coordinate in the recursive reflection ordering. -/
def site : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d+1, i => if i%2=0 then site d (i/2) else width d-site d (i/2)

theorem site_mem (d i : ℕ) : site d i<width d/2 ∧ (site d i%8=1 ∨ site d i%8=7) := by
  induction d generalizing i with
  | zero => change 1<4 ∧ (1%8=1 ∨ 1%8=7); decide
  | succ d ih =>
    obtain ⟨lo,hit⟩:=ih (i/2)
    have bound : 0<2^d:=by positivity
    simp only [site,width,pow_succ] at *
    split <;> omega

theorem site_inj (d : ℕ) : Set.InjOn (site d) (range (2^d) : Finset ℕ) := by
  induction d with
  | zero =>
    intro a ha b hb _
    change a∈range 1 at ha
    change b∈range 1 at hb
    simp_all
  | succ d ih =>
    intro a ha b hb eq
    have alo:=mem_range.mp ha
    have blo:=mem_range.mp hb
    rw [pow_succ] at alo blo
    have aa:=site_mem d (a/2)
    have bb:=site_mem d (b/2)
    simp only [site] at eq
    split at eq <;> split at eq
    · have h:=ih (mem_range.mpr (by omega : a/2<2^d)) (mem_range.mpr (by omega : b/2<2^d)) eq
      omega
    · omega
    · omega
    · have h:=ih (mem_range.mpr (by omega : a/2<2^d)) (mem_range.mpr (by omega : b/2<2^d))
        (show site d (a/2)=site d (b/2) by omega)
      omega

/-- The reflection ordering and the selected plus-grid sample are the same set. -/
theorem sites_eq (d : ℕ) : (range (2^d)).image (site d)=PlusGridNewtonInversion.sample d := by
  apply eq_of_subset_of_card_le
  · intro b hb
    obtain ⟨i,_,rfl⟩:=mem_image.mp hb
    have h:=site_mem d i
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_,h.2⟩
    rw [show H (d+1)=width d by dsimp [H,width]; rw [pow_succ]; ring]
    exact h.1
  · rw [card_image_of_injOn (site_inj d),card_range,PlusGridNewtonInversion.card_sample]

private theorem parity_split (n : ℕ) (f : ℕ → Bit) :
    ∑ i∈range (2*n),f i = (∑ i∈range n,f (2*i))+(∑ i∈range n,f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=(2*n+1)+1 by omega,sum_range_succ,sum_range_succ,ih,
      sum_range_succ (fun i=>f (2*i)),sum_range_succ (fun i=>f (2*i+1))]
    abel

theorem weighted_eq (d : ℕ) (w f : ℕ → Bit) :
    weighted d w f=∑ i∈range (2^d),w i*f (site d i) := by
  induction d generalizing w f with
  | zero => simp [weighted,site]
  | succ d ih =>
    rw [pow_succ',parity_split,weighted,ih,ih]
    simp [site,show ∀ x : ℕ, (2*x+1)/2=x by intro x; omega]

/-- All factor-floor parities at width 8·2^d in a finite coordinate vector. -/
noncomputable def word (d p q : ℕ) (i : Fin (2^d)) : Bit := raw (width d) p q (site d i)

/-- Trivial annihilator, in the ordinary finite-vector coordinates. -/
theorem constant_iff {d n : ℕ} (one : n%8=1) (w : Fin (2^d) → Bit) (c : Bit) :
    (∀ p q, Odd p → Odd q → p*q≡n [MOD width d] → ∑ i,w i*word d p q i=c) ↔
      w=0 ∧ c=0 := by
  constructor
  · intro all
    let w' (i : ℕ) := if h:i<2^d then w ⟨i,h⟩ else 0
    have zero:=PlusGridAffineSpan.independent d n one w' c (fun p q po qo prod=>by
      rw [weighted_eq,←Fin.sum_univ_eq_sum_range]
      simpa only [w',dif_pos,Fin.isLt,Fin.eta,word] using all p q po qo prod)
    refine ⟨funext (fun i=>?_ ),zero.2⟩
    simpa only [w',dif_pos i.isLt,Fin.eta,Pi.zero_apply] using zero.1 i i.isLt
  · rintro ⟨rfl,rfl⟩ p q _ _ _
    simp

end PrimeFactors.PlusGridAffineCoordinates
