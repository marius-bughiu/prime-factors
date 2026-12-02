import PrimeFactors.AdaptiveDyadicPair

/-! # A direct first-quarter separating numerator

The two public candidate rows can be compared at a single chosen numerator.
The modular inverse is lifted by one bit per recursion step, and an odd
integer in a short explicit interval supplies the separator. -/

namespace PrimeFactors.DyadicQuarterSeparator

open JacobiResidueLift (half)
open NinthPrefixRefinement (raw)
open private PrimeFactors.HalfIndicatorKernel.other_lift from PrimeFactors.HalfIndicatorKernel
open private PrimeFactors.JacobiResidueLift.half_congr PrimeFactors.JacobiResidueLift.factor_shift
  from PrimeFactors.JacobiResidueLift

/-- After k lifts, the first coordinate is 2^k and the second is an inverse
of a modulo 2^k. One bounded multiplication decides each lift. -/
def inverseState (a : ℕ) : ℕ→ℕ×ℕ
  | 0 => (1,0)
  | k+1 =>
    let (m,u):=inverseState a k
    (2*m,if a*u%(2*m)=1%(2*m) then u else u+m)

private theorem odd_offset {m u : ℕ} (uo : Odd u) : m*u≡m [MOD 2*m] := by
  obtain ⟨t,ht⟩:=uo
  rw [ht,show m*(2*t+1)=m+(2*m)*t by ring]
  simp [Nat.ModEq]

theorem inverse_correct (a k : ℕ) (odd : Odd a) :
    (inverseState a k).1=2^k ∧ (inverseState a k).2<2^k ∧ a*(inverseState a k).2≡1 [MOD 2^k] := by
  induction k with
  | zero => simp [inverseState,Nat.ModEq]
  | succ k ih =>
    obtain ⟨width,small,correct⟩:=ih
    let m:=2^k
    let u:=(inverseState a k).2
    have pos : 0<m:=Nat.two_pow_pos _
    change u<m at small
    change a*u≡1 [MOD m] at correct
    have st : inverseState a k=(m,u):=Prod.ext width rfl
    simp only [inverseState,st,pow_succ',true_and]
    refine ⟨rfl,?_⟩
    by_cases ok : a*u%(2*m)=1%(2*m)
    · rw [if_pos ok]; exact ⟨by omega,ok⟩
    · rw [if_neg ok]; refine ⟨by omega,?_⟩
      have flip:=PrimeFactors.HalfIndicatorKernel.other_lift pos correct ok
      have sh : a*m≡m [MOD 2*m]:=by simpa only [Nat.mul_comm m a] using odd_offset (m:=m) odd
      rw [Nat.mul_add]
      exact (flip.add sh).trans (by change (1+m+m)%(2*m)=1%(2*m); rw [show 1+m+m=1+2*m by omega,Nat.add_mod_right])

private def nextOdd (n : ℕ) := n+1+n%2

private theorem nextOdd_props (n : ℕ) : n<nextOdd n ∧ nextOdd n≤n+2 ∧ Odd (nextOdd n) := by
  unfold nextOdd
  rw [Nat.odd_iff]
  omega

/-- Use a supplied inverse of the first ending to separate the two halves. -/
def multiplierUsing (h b u : ℕ) : ℕ :=
  let c:=b*u%(2*h)
  if h≤c then u else
    let v:=min c (h-c)
    nextOdd (h/v)*u%(2*h)

/-- A raw separator for the lower halves at 2h, h=2^k. The numerator is
positive and less than 2h outside the equal and complementary cases. -/
def multiplierAt (k h a b : ℕ) : ℕ :=
  multiplierUsing h b (inverseState a (k+1)).2

def multiplier (k a b : ℕ) : ℕ := multiplierAt k (2^k) a b

private theorem half_low {m x : ℕ} (lt : x<m) : x/m%2=0 := by rw [Nat.div_eq_of_lt lt]

private theorem half_high {m x : ℕ} (lo : m≤x) (hi : x<2*m) : x/m%2=1 := by
  have pos : 0<m:=by omega
  have a : 1≤x/m:=(Nat.le_div_iff_mul_le pos).mpr (by simpa using lo)
  have b : x/m<2:=(Nat.div_lt_iff_lt_mul pos).mpr hi
  omega

theorem multiplier_correct {k a b : ℕ} (depth : 2≤k) (al : a<2^k) (bl : b<2^k)
    (ao : Odd a) (bo : Odd b) (ne : a≠b) (nc : a+b≠2^k) :
    let j:=multiplier k a b
    j<2*2^k ∧ Odd j ∧ half (2^k) j a≠half (2^k) j b := by
  let h:=2^k
  let m:=2*h
  let u:=(inverseState a (k+1)).2
  let c:=b*u%m
  have hp : 0<h:=Nat.two_pow_pos _
  have four : 4∣h:=pow_dvd_pow 2 depth
  have two : 2∣m:=dvd_mul_right ..
  have inv:=inverse_correct a (k+1) ao
  have width : 2^(k+1)=m:=pow_succ' ..
  rw [width] at inv
  have ul : u<m:=inv.2.1
  have au : a*u≡1 [MOD m]:=inv.2.2
  have ua : u*a≡1 [MOD m]:=by simpa only [Nat.mul_comm u a] using au
  have ub : u*b≡c [MOD m]:=by rw [Nat.mul_comm]; exact (Nat.mod_modEq _ _).symm
  have pairOdd : Odd (a*u):=Nat.odd_iff.mpr (au.of_dvd two)
  have uo:= (Nat.odd_mul.mp pairOdd).2
  have cop : m.Coprime u:=by rw [←width]; exact uo.coprime_two_left.pow_left _
  have co : Odd c:=Nat.odd_iff.mpr ((Nat.mod_mod_of_dvd _ two).trans (Nat.odd_iff.mp (bo.mul uo)))
  have cl : c<m:=Nat.mod_lt _ (by change 0<2*h; omega)
  let j0:=if h≤c then u else nextOdd (h/min c (h-c))*u%m
  change j0<m ∧ Odd j0 ∧ half h j0 a≠half h j0 b
  by_cases high : h≤c
  · simp only [j0,if_pos high]
    refine ⟨ul,uo,?_⟩
    unfold half
    rw [PrimeFactors.JacobiResidueLift.half_congr ua,PrimeFactors.JacobiResidueLift.half_congr ub,
      half_low (by obtain ⟨t,ht⟩:=four; omega),half_high high cl]
    decide
  · have clo : c<h:=by omega
    have notOne : c≠1 := by
      intro one
      have ba : b*u≡a*u [MOD m]:=by
        apply (Nat.mod_modEq (b*u) m).symm.trans
        change c≡a*u [MOD m]; rw [one]; exact au.symm
      have := (Nat.ModEq.cancel_right_of_coprime cop ba).eq_of_lt_of_lt
        (show b<m by change b<2*h; change b<h at bl; omega) (show a<m by change a<2*h; change a<h at al; omega)
      exact ne this.symm
    have notEnd : c≠h-1 := by
      intro last
      have bu : b*u≡c [MOD m]:=(Nat.mod_modEq _ _).symm
      have hua := odd_offset (m:=h) uo
      have sh : (a+b)*u≡h*u [MOD m] := by
        rw [Nat.add_mul]
        apply (au.add bu).trans
        rw [last,show 1+(h-1)=h by omega]
        exact hua.symm
      apply nc
      exact (Nat.ModEq.cancel_right_of_coprime cop sh).eq_of_lt_of_lt
        (by change a+b<2*h; change a<h at al; change b<h at bl; omega) (by change h<2*h; omega)
    let v:=min c (h-c)
    have vo : Odd v:=by
      have oc:=Nat.odd_iff.mp co
      obtain ⟨s,hs⟩:=four
      change Odd (min c (h-c))
      rcases le_total c (h-c) with le|le
      · rw [min_eq_left le]; exact co
      · rw [min_eq_right le]; exact Nat.odd_iff.mpr (by omega)
    have vp : 3≤v:=by
      have oc:=Nat.odd_iff.mp co
      have ov:=Nat.odd_iff.mp vo
      change 3≤min c (h-c)
      omega
    have room : 2*v<h:=by
      obtain ⟨s,hs⟩:=four
      have oc:=Nat.odd_iff.mp co
      change 2*min c (h-c)<h
      omega
    let t:=nextOdd (h/v)
    obtain ⟨greater,near,tOdd⟩:=nextOdd_props (h/v)
    have lo : h<t*v:= (Nat.lt_mul_div_succ h (by omega : 0<v)).trans_le
      (by rw [Nat.mul_comm v]; exact Nat.mul_le_mul_right _ greater)
    have hi : t*v<2*h:=by
      have le:=Nat.mul_le_mul_right v near
      rw [Nat.add_mul] at le
      have left:=Nat.div_mul_le_self h v
      change t*v≤_ at le
      omega
    have ts : t<h:=by
      have le:=Nat.mul_le_mul_left t vp
      omega
    let j:=t*u%m
    have ja : j*a≡t [MOD m]:=by
      apply ((Nat.mod_modEq (t*u) m).mul_right a).trans
      simpa only [Nat.mul_assoc,Nat.mul_one] using ua.mul_left t
    have jb : j*b≡t*c [MOD m]:=by
      apply ((Nat.mod_modEq (t*u) m).mul_right b).trans
      simpa only [Nat.mul_assoc] using ub.mul_left t
    have jl : j<m:=Nat.mod_lt _ (by change 0<2*h; omega)
    have jo : Odd j:=Nat.odd_iff.mpr ((Nat.mod_mod_of_dvd _ two).trans (Nat.odd_iff.mp (tOdd.mul uo)))
    have eqv : half h t c=half h t v:=by
      change half h t c=half h t (min c (h-c))
      rcases le_total c (h-c) with le|le
      · rw [min_eq_left le]
      · rw [min_eq_right le]
        exact JacobiResidueLift.complementary_halves hp four tOdd co (by omega)
    have dif : half h j a≠half h j b := by
      unfold half
      rw [PrimeFactors.JacobiResidueLift.half_congr ja,PrimeFactors.JacobiResidueLift.half_congr jb,half_low ts]
      change 0≠half h t c
      rw [eqv,half,half_high lo.le hi]; decide
    change (if h≤c then u else j)<m ∧ Odd (if h≤c then u else j) ∧
      half h (if h≤c then u else j) a≠half h (if h≤c then u else j) b
    rw [if_neg high]; exact ⟨jl,jo,dif⟩

private theorem half_reduce {h j a : ℕ} (hp : 0<h) (jo : Odd j) :
    half h j a=(half h j (a%h)+a/h)%2 := by
  have eq : j*a=j*(a%h)+h*(j*(a/h)) := by
    conv_lhs => rw [←Nat.mod_add_div a h]
    ring
  have parity : j*(a/h)≡a/h [MOD 2]:=by
    simpa only [one_mul] using (show j≡1 [MOD 2] from Nat.odd_iff.mp jo).mul_right (a/h)
  unfold half
  rw [eq,Nat.add_mul_div_left _ _ hp]
  exact ((Nat.ModEq.refl _).add parity).trans
    ((Nat.mod_modEq _ 2).symm.add_right _)

private theorem half_comm (h j a : ℕ) : half h j a=half h a j := by simp only [half,Nat.mul_comm j a]

def fold (h j : ℕ) := min (j%h) (h-j%h)

theorem fold_correct {h j a b : ℕ} (hp : 0<h) (four : 4∣h) (jo : Odd j) (ao : Odd a)
    (bo : Odd b) (diff : half h j a≠half h j b) :
    0<fold h j ∧ 4*fold h j<2*h ∧ Odd (fold h j) ∧ half h (fold h j) a≠half h (fold h j) b := by
  let i:=j%h
  have two : 2∣h:=(by decide : 2∣4).trans four
  have io : Odd i:=Nat.odd_iff.mpr ((Nat.mod_mod_of_dvd j two).trans (Nat.odd_iff.mp jo))
  have ip:=Nat.odd_iff.mp io
  have il : i<h:=Nat.mod_lt j hp
  have reduce (x : ℕ) (xo : Odd x) : half h j x=(half h i x+j/h)%2:=by
    rw [half_comm h j x,half_reduce hp xo,half_comm h x i]
  have low : half h i a≠half h i b:=by
    intro same; apply diff; rw [reduce a ao,reduce b bo,same]
  obtain ⟨r,hr⟩:=four
  change 0<min i (h-i) ∧ 4*min i (h-i)<2*h ∧ Odd (min i (h-i)) ∧ _
  by_cases le : i≤h-i
  · rw [show fold h j=i from min_eq_left le,min_eq_left le]
    exact ⟨by omega,by omega,io,low⟩
  · have right : min i (h-i)=h-i:=min_eq_right (by omega)
    rw [show fold h j=h-i from right,right]
    refine ⟨by omega,by omega,Nat.odd_iff.mpr (by omega),?_⟩
    have comp (x : ℕ) (xo : Odd x) : half h i x=half h (h-i) x:=by
      rw [half_comm h i x,half_comm h (h-i) x]
      exact JacobiResidueLift.complementary_halves hp (show 4∣h from ⟨r,hr⟩) xo io (by omega)
    rwa [←comp a ao,←comp b bo]

private theorem shift_response {h A B j : ℕ} (hp : 0<h) (two : 2∣h) (ao : Odd A) (bo : Odd B) (jo : Odd j) :
    raw (2*h) (A+h) (B+h) j =
      (raw (2*h) A B j+(A+B+h)/2 + half h j A + half h j B)%2 := by
  have ea:=Nat.odd_iff.mp ao
  have eb:=Nat.odd_iff.mp bo
  have ej:=Nat.odd_iff.mp jo
  have even : A+B+h=2*((A+B+h)/2):=by omega
  have prod : j*((A+h)*(B+h))=j*(A*B)+(2*h)*(j*((A+B+h)/2)) := by
    calc
      _ = j*(A*B)+j*h*(A+B+h) := by ring
      _ = _ := by
        conv_lhs => rw [even]
        ring
  have add (a : ℕ) : j*(a+h)/(2*h)=j*a/(2*h)+(j/2+half h j a) := by
    simpa [JacobiResidueLift.lift] using PrimeFactors.JacobiResidueLift.factor_shift hp jo a true
  have weight := (show j≡1 [MOD 2] from ej).mul_right ((A+B+h)/2)
  change j*((A+B+h)/2)%2=(1*((A+B+h)/2))%2 at weight
  rw [one_mul] at weight
  unfold NinthPrefixRefinement.raw TripledDyadicPrefix.raw
  rw [prod,Nat.add_mul_div_left _ _ (by omega : 0<2*h),add A,add B]
  omega

private theorem score_bit {h A B j : ℕ} (hp : 0<h) (two : 2∣h) (ao : Odd A) (bo : Odd B) (jo : Odd j)
    (miss : raw (2*h) A B 1=raw (2*h) (A+h) (B+h) 1) :
    raw (2*h) A B j=raw (2*h) (A+h) (B+h) j ↔ half h j (A%h)=half h j (B%h) := by
  have one:=shift_response (j:=1) hp two ao bo (by decide)
  rw [←miss] at one
  have lowA : half h 1 A=A/h%2:=by simp [half]
  have lowB : half h 1 B=B/h%2:=by simp [half]
  rw [lowA,lowB] at one
  rw [shift_response hp two ao bo jo,half_reduce (a:=A) hp jo,half_reduce (a:=B) hp jo]
  have bound : raw (2*h) A B j<2:=Nat.mod_lt _ (by decide)
  have al : half h j (A%h)<2:=Nat.mod_lt _ (by decide)
  have bl : half h j (B%h)<2:=Nat.mod_lt _ (by decide)
  omega

/-- Select a proper first-quarter numerator or certify that the two public
candidate readings coincide on every odd numerator. -/
def chooseUsing (h A B : ℕ) (mult : ℕ→ℕ→ℕ) (charge : ℕ) : Option ℕ × ℕ :=
  let a:=A%h
  let b:=B%h
  if raw (2*h) A B 1 != raw (2*h) (A+h) (B+h) 1 then (some 1,0)
  else if a=b ∨ a+b=h then (none,0)
  else (some (fold h (mult a b)),charge)

def chooseAt (k h A B : ℕ) : Option ℕ × ℕ :=
  chooseUsing h A B (multiplierAt k h) (k+1)

def choose (k A B : ℕ) : Option ℕ := (chooseAt k (2^k) A B).1

theorem choose_correct {k A B : ℕ} (depth : 2≤k) (ao : Odd A) (bo : Odd B) :
    let h:=2^k
    match choose k A B with
    | none => ∀j, Odd j → raw (2*h) A B j=raw (2*h) (A+h) (B+h) j
    | some j => 0<j ∧ 4*j<2*h ∧ Odd j ∧ raw (2*h) A B j≠raw (2*h) (A+h) (B+h) j := by
  let h:=2^k
  let a:=A%h
  let b:=B%h
  have hp : 0<h:=Nat.two_pow_pos _
  have four : 4∣h:=pow_dvd_pow 2 depth
  have two : 2∣h:=(by decide : 2∣4).trans four
  have lowOdd (x : ℕ) (xo : Odd x) : Odd (x%h):=Nat.odd_iff.mpr ((Nat.mod_mod_of_dvd x two).trans (Nat.odd_iff.mp xo))
  have aOdd:=lowOdd A ao
  have bOdd:=lowOdd B bo
  by_cases miss : raw (2*h) A B 1=raw (2*h) (A+h) (B+h) 1
  · have test : (raw (2*h) A B 1 != raw (2*h) (A+h) (B+h) 1)=false := by simpa using miss
    by_cases special : a=b ∨ a+b=h
    · change (match choose k A B with | none => _ | some j => _)
      simp only [choose,chooseAt,chooseUsing,show (2^k)=h from rfl, test,Bool.false_eq_true,if_false,if_pos (show A%h=B%h ∨ A%h+B%h=h from special)]
      intro j jo
      apply (score_bit hp two ao bo jo miss).mpr
      rcases special with eq|sum
      · change half h j a=half h j b; rw [eq]
      · exact JacobiResidueLift.complementary_halves hp four jo aOdd sum
    · have cross:=multiplier_correct depth (Nat.mod_lt A hp) (Nat.mod_lt B hp) aOdd bOdd
          (fun eq=>special (Or.inl eq)) (fun eq=>special (Or.inr eq))
      obtain ⟨jp,jl,jo,sep⟩:=fold_correct hp four cross.2.1 aOdd bOdd cross.2.2
      simp only [choose,chooseAt,chooseUsing,show (2^k)=h from rfl,test,Bool.false_eq_true,if_false,if_neg (show ¬(A%h=B%h ∨ A%h+B%h=h) from special)]
      exact ⟨jp,jl,jo,fun eq=>sep ((score_bit hp two ao bo jo miss).mp eq)⟩
  · have test : (raw (2*h) A B 1 != raw (2*h) (A+h) (B+h) 1)=true := by simpa using miss
    simp only [choose,chooseAt,chooseUsing,show (2^k)=h from rfl,test,if_true]
    obtain ⟨v,hv⟩:=four
    exact ⟨by decide,by omega,by decide,miss⟩

private theorem same_row {m A B C D : ℕ} (pos : 0<m) (two : 2∣m)
    (ao : Odd A) (bo : Odd B) (co : Odd C) (do_ : Odd D)
    (left : A≡C [MOD m]) (right : B≡D [MOD m]) (j : ℕ) :
    raw m A B j=raw m C D j := by
  rw [show raw m A B j=raw m (A%m) (B%m) j from DyadicParityLaneCollapse.reduce_factors pos two ao bo j,
      show raw m C D j=raw m (C%m) (D%m) j from DyadicParityLaneCollapse.reduce_factors pos two co do_ j]
  change A%m=C%m at left
  change B%m=D%m at right
  rw [left,right]

private theorem even_read {h A B j : ℕ} (hp : 0<h) (two : 2∣h) (ao : Odd A) (bo : Odd B) (ev : Even j) :
    raw (2*h) A B j=raw (2*h) (A+h) (B+h) j := by
  obtain ⟨i,rfl⟩:=ev
  have he:=even_iff_two_dvd.mpr two
  rw [←two_mul,NinthPrefixRefinement.scale h 2 A B i (by decide),
    NinthPrefixRefinement.scale h 2 (A+h) (B+h) i (by decide)]
  apply same_row hp two ao bo (ao.add_even he) (bo.add_even he)
  · exact (Nat.add_mod_right A h).symm
  · exact (Nat.add_mod_right B h).symm

/-- Public entry point. The initial reduction bounds operands even for a
state kept as noncanonical representatives. -/
def selectAt (k h A B : ℕ) : Option ℕ × ℕ :=
  let m:=2*h
  chooseAt k h (A%m) (B%m)

/-- The counter records zero on the two cheap branches and k+1 inverse
lift tests on the multiplier branch. -/
theorem tests_le (k h A B : ℕ) : (selectAt k h A B).2≤k+1 := by
  simp only [selectAt,chooseAt,chooseUsing]
  split_ifs <;> simp

def selector (k A B : ℕ) : Option ℕ := (selectAt k (2^k) A B).1

theorem selector_correct {k A B : ℕ} (depth : 2≤k) (ao : Odd A) (bo : Odd B) :
    let h:=2^k
    match selector k A B with
    | none => ∀j,raw (2*h) A B j=raw (2*h) (A+h) (B+h) j
    | some j => 0<j ∧ 4*j<2*h ∧ Odd j ∧ raw (2*h) A B j≠raw (2*h) (A+h) (B+h) j := by
  let h:=2^k
  let m:=2*h
  have hp : 0<h:=Nat.two_pow_pos _
  have halfTwo : 2∣h:=pow_dvd_pow 2 (show 1≤k from by omega)
  have he:=even_iff_two_dvd.mpr halfTwo
  have two : 2∣m:=dvd_mul_right ..
  have pos : 0<m:=by change 0<2*h; omega
  have lowOdd (x : ℕ) (xo : Odd x) : Odd (x%m):=Nat.odd_iff.mpr ((Nat.mod_mod_of_dvd x two).trans (Nat.odd_iff.mp xo))
  have aOdd:=lowOdd A ao
  have bOdd:=lowOdd B bo
  have low:=same_row pos two ao bo aOdd bOdd (Nat.mod_modEq A m).symm (Nat.mod_modEq B m).symm
  have shifted:=same_row pos two (ao.add_even he) (bo.add_even he) (aOdd.add_even he) (bOdd.add_even he)
    ((Nat.mod_modEq A m).symm.add_right h) ((Nat.mod_modEq B m).symm.add_right h)
  have answer:=choose_correct depth aOdd bOdd
  change (match choose k (A%m) (B%m) with | none => _ | some j => _)
  cases pick : choose k (A%m) (B%m) with
  | none =>
    rw [pick] at answer
    intro j
    by_cases jo : Odd j
    · exact (low j).trans ((answer j jo).trans (shifted j).symm)
    · exact even_read hp halfTwo ao bo (Nat.not_odd_iff_even.mp jo)
  | some j =>
    rw [pick] at answer
    exact ⟨answer.1,answer.2.1,answer.2.2.1,fun eq=>answer.2.2.2 ((low j).symm.trans (eq.trans (shifted j)))⟩

/-- The scan and this selector both skip a reading exactly when it is
unnecessary. Their successful numerators may differ. -/
theorem none_iff {k A B : ℕ} (depth : 2≤k) (ao : Odd A) (bo : Odd B) :
    selector k A B=none ↔ AdaptiveDyadicPair.firstDifference (2^k) A B=none := by
  let h:=2^k
  have four : 4∣h:=pow_dvd_pow 2 depth
  have ans:=selector_correct depth ao bo
  change _ ↔ AdaptiveDyadicPair.firstDifference h A B=none
  constructor
  · intro no
    rw [no] at ans
    apply List.find?_eq_none.mpr
    intro j _
    simpa using ans j
  · intro no
    cases yes : selector k A B with
    | none => rfl
    | some j =>
      rw [yes] at ans
      have jl : j<(2*h)/4:=by obtain ⟨t,ht⟩:=four; have le:=ans.2.1; change 4*j<2*h at le; omega
      have eq:=List.find?_eq_none.mp no j (List.mem_range.mpr jl)
      exact (ans.2.2.2 (by simpa using eq)).elim

/-- Use the selected bit exactly once when needed to choose the next public
row. The returned coordinates and the predicted operands are reduced. -/
def pick (k A B : ℕ) (read : ℕ→ℕ) : ℕ×ℕ :=
  let h:=2^k
  let m:=2*h
  let base:=(A%m,B%m)
  match selector k A B with
  | none => base
  | some j => if read j=raw m base.1 base.2 j then base else ((A+h)%m,(B+h)%m)

theorem pick_correct {k A B : ℕ} (depth : 2≤k) (ao : Odd A) (bo : Odd B) (read : ℕ→ℕ)
    (compatible : (∀j<2*2^k,read j=raw (2*2^k) A B j) ∨
      (∀j<2*2^k,read j=raw (2*2^k) (A+2^k) (B+2^k) j)) :
    ∀j<2*2^k,read j=raw (2*2^k) (pick k A B read).1 (pick k A B read).2 j := by
  let h:=2^k
  let m:=2*h
  have hp : 0<h:=Nat.two_pow_pos _
  have pos : 0<m:=by change 0<2*h; omega
  have two : 2∣m:=dvd_mul_right ..
  have he := even_iff_two_dvd.mpr (show 2∣h from pow_dvd_pow 2 (show 1≤k by omega))
  have base (j : ℕ) : raw m A B j=raw m (A%m) (B%m) j :=
    DyadicParityLaneCollapse.reduce_factors pos two ao bo j
  have shift (j : ℕ) : raw m (A+h) (B+h) j=raw m ((A+h)%m) ((B+h)%m) j :=
    DyadicParityLaneCollapse.reduce_factors pos two (ao.add_even he) (bo.add_even he) j
  have truth:=selector_correct depth ao bo
  cases hit : selector k A B with
  | none =>
    rw [hit] at truth
    simp only [pick,hit]
    rcases compatible with w|w
    · exact fun i il=>(w i il).trans (base i)
    · exact fun i il=>(w i il).trans ((truth i).symm.trans (base i))
  | some t =>
    rw [hit] at truth
    have tl : t<m:=by have small:=truth.2.1; change 4*t<2*h at small; change t<2*h; omega
    by_cases got : read t=raw m (A%m) (B%m) t
    · simp only [pick,hit,if_pos (show read t=raw (2*2^k) (A%(2*2^k)) (B%(2*2^k)) t from got)]
      rcases compatible with w|w
      · exact fun i il=>(w i il).trans (base i)
      · exact (truth.2.2.2 ((base t).trans (got.symm.trans (w t tl)))).elim
    · simp only [pick,hit,if_neg (show ¬read t=raw (2*2^k) (A%(2*2^k)) (B%(2*2^k)) t from got)]
      rcases compatible with w|w
      · exact (got ((w t tl).trans (base t))).elim
      · exact fun i il=>(w i il).trans (shift i)

/-- In the modular inverse, the tested product at every stage has fewer
than two grid-widths of bits, up to rounding the bit length. -/
theorem inverse_product_bound {k i a : ℕ} (low : a<2^k) (ao : Odd a) (step : i≤k+1) :
    a*(inverseState a i).2 < (2*2^k)^2 := by
  have ul:= (inverse_correct a i ao).2.1.trans_le (Nat.pow_le_pow_right (by decide : 0<2) step)
  rw [pow_succ'] at ul
  have al : a<2*2^k:=by omega
  rw [pow_two]
  exact Nat.mul_lt_mul_of_le_of_lt al.le ul (by positivity)

/-- The direct site can coincide with the first differing site, lie later
than it, or certify an empty inquiry. -/
theorem controls :
    selector 12 1 3=some 1367 ∧ selector 12 5 7=some 819 ∧ selector 12 5 4091=none ∧
    raw 8192 5 7 587 ≠ raw 8192 (5+4096) (7+4096) 587 := by decide +kernel

/-- The previous public scan examines each of 0 through 1366 before the
first differing site for the first width-8192 control. -/
theorem before_control {j : ℕ} (jl : j<1367) :
    raw 8192 1 3 j=raw 8192 (1+4096) (3+4096) j := by
  by_cases jo : Odd j
  · apply (score_bit (h:=4096) (by decide) (by decide) (by decide : Odd 1)
      (by decide : Odd 3) jo (by decide)).mpr
    have low:=Nat.odd_iff.mp jo
    change j*1/4096%2=j*3/4096%2
    rw [half_low (by omega : j*1<4096),half_low (by omega : j*3<4096)]
  · exact even_read (h:=4096) (by decide) (by decide) (by decide) (by decide) (Nat.not_odd_iff_even.mp jo)

end PrimeFactors.DyadicQuarterSeparator
