import PrimeFactors.CubicHasseDegreeGap

/-! Three possible factors from a surviving local degree, for any cubic. -/
namespace PrimeFactors.CubicHasseDegreeGapDecoder

open Finset CubicHasseDegreeGap CubicHasseCoefficient
open scoped Polynomial

/-- An even gap can only be the ordinary gap between odd primes. An odd
gap can only be the difference of twice one prime and the other. -/
def fromGap (N g : ℕ) :=
  if g%2=0 then (Nat.sqrt (g^2+4*N)-g)/2 else (Nat.sqrt (g^2+8*N)-g)/2

noncomputable def candidates (N D : ℕ) : Finset ℕ :=
  insert (2*D+1) ((range 2).image fun j=>fromGap N (D+j))

theorem card (N D : ℕ) : (candidates N D).card≤3 := by
  have bound:=card_image_le (s:=range 2) (f:=fun j=>fromGap N (D+j))
  simpa only [candidates] using (card_insert_le ..).trans (Nat.add_le_add_right bound 1) |>.trans_eq (by simp)

private theorem ordinary {p q : ℕ} (po : Odd p) (qo : Odd q) (order : p<q) :
    fromGap (p*q) (q-p)=p := by
  let g:=q-p
  have sum : q=p+g:=by dsimp [g];omega
  obtain ⟨i,hi⟩:=po
  obtain ⟨j,hj⟩:=qo
  have square : g^2+4*(p*q)=(p+q)^2:=by rw [sum];ring
  change fromGap (p*q) g=p
  rw [fromGap,if_pos (by omega),square,Nat.sqrt_eq'];omega

private theorem weighted {p q : ℕ} (po : Odd p) (fit : p<2*q) :
    fromGap (p*q) (2*q-p)=p := by
  let g:=2*q-p
  have sum : 2*q=p+g:=by dsimp [g];omega
  obtain ⟨i,hi⟩:=po
  have square : g^2+8*(p*q)=(2*q+p)^2 := by
    nlinarith [congrArg (·^2) sum,congrArg (p*·) sum]
  change fromGap (p*q) g=p
  rw [fromGap,if_neg (by omega),square,Nat.sqrt_eq'];omega

/-- The measured degree can be the partner half-index, or at most one
below one of the two gaps. Testing three integer candidates suffices. -/
theorem recover {p q h : ℕ} [Fact q.Prime] (half : p=2*h+1) (qo : Odd q)
    (diff : p≠q) (band : p<2*q) {F : (ZMod q)[X]} (deg : F.natDegree=3)
    (live : shift F h≠0) : p∈candidates (p*q) (shift F h).natDegree := by
  let D:=(shift F h).natDegree
  obtain ⟨upper,lower,endpoint⟩:=degree deg (by omega : h<q) live
  by_cases equal : cap q h=h
  · have eq:=endpoint equal
    exact mem_insert.mpr (Or.inl (by omega))
  have gap : cap q h=q-1-(2*h)%q := by unfold cap at equal ⊢;omega
  let j:=cap q h-D
  have offset : D+j=cap q h:=by dsimp [D,j];omega
  apply mem_insert.mpr
  right
  apply mem_image.mpr
  refine ⟨j,mem_range.mpr (by dsimp [j,D];omega),?_⟩
  change fromGap (p*q) (D+j)=p
  rw [offset,gap]
  have po : Odd p:=⟨h,by omega⟩
  by_cases small : p<q
  · rw [Nat.mod_eq_of_lt (by omega),show q-1-2*h=q-p by omega]
    exact ordinary po qo small
  · rw [Nat.mod_eq_sub_mod (by omega : q≤2*h),Nat.mod_eq_of_lt (by omega),
      show q-1-(2*h-q)=2*q-p by omega]
    exact weighted po band

end PrimeFactors.CubicHasseDegreeGapDecoder
