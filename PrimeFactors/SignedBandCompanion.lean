import PrimeFactors.SignedBandSquareCertificate

/-! Flipping the signs of the unselected digits preserves a two-group
square. The resulting integer has the same absolute digit positions and the
same discriminant. A prime companion excludes an entire choice of remainder. -/
namespace PrimeFactors.SignedBandCompanion
open SignedBinaryWeight SignedMaskEncoding SignedBandQuadratic SignedBandSquareSaturation
open private PrimeFactors.SignedBandSquareSaturation.abs_term
  PrimeFactors.SignedBandSquareSaturation.abs_value from PrimeFactors.SignedBandSquareSaturation

private noncomputable def read (f : ℕ→Bool) (xs : List Digit) : ℤ :=
  value (xs.filter fun x=>f x.1)

private noncomputable def change (f g : ℕ→Bool) (b : Bool) (x : Digit) : Digit :=
  (x.1, if (f x.1 || g x.1) == b then x.2 else !x.2)

private theorem read_cons (f : ℕ→Bool) (x : Digit) (xs : List Digit) :
    read f (x::xs)=(if f x.1 then term x else 0)+read f xs := by
  cases h : f x.1 <;> simp [read,List.filter_cons,h,value]

private theorem sums (f g : ℕ→Bool) (b : Bool) (xs : List Digit)
    (apart : ∀ a∈xs, f a.1=true → g a.1=false) :
    value (xs.map (change f g b))=sign b*(2*(read f xs+read g xs)-value xs) ∧
    read f (xs.map (change f g b))=sign b*read f xs ∧
    read g (xs.map (change f g b))=sign b*read g xs := by
  induction xs with
  | nil => simp [read,value]
  | cons x xs ih =>
    obtain ⟨eq,hf,hg⟩ := ih (fun a ha=>apart a (List.mem_cons_of_mem _ ha))
    have no := apart x List.mem_cons_self
    simp only [List.map_cons,read_cons,show ∀ x : Digit, ∀ xs : List Digit,
      value (x::xs)=term x+value xs from fun _ _=>rfl,eq,hf,hg]
    cases a : f x.1 <;> cases c : g x.1 <;> cases b <;> cases d : x.2 <;>
      simp [change,a,c,d,term,sign] at no ⊢ <;> omega

/-- Flip every remainder digit and take the absolute value. -/
noncomputable def companion (n : ℕ) (f g : ℕ→Bool) : ℕ :=
  (2*(selected f n+selected g n)-(n:ℤ)).natAbs

private theorem orientation (z : ℤ) : ∃ b : Bool, (z.natAbs:ℤ)=sign b*z := by
  rw [Int.natCast_natAbs]
  rcases le_or_gt 0 z with pos|neg
  · exact ⟨true,by simp [sign,abs_of_nonneg pos]⟩
  · exact ⟨false,by simp [sign,abs_of_neg neg]⟩

private theorem represented (n : ℕ) (f g : ℕ→Bool)
    (apart : ∀ a∈target n, f a.1=true → g a.1=false) :
    ∃ b : Bool, target (companion n f g)=(target n).map (change f g b) ∧
      (companion n f g:ℤ)=sign b*(2*(selected f n+selected g n)-(n:ℤ)) ∧
      selected f (companion n f g)=sign b*selected f n ∧
      selected g (companion n f g)=sign b*selected g n := by
  obtain ⟨b,eq⟩ := orientation (2*(selected f n+selected g n)-(n:ℤ))
  obtain ⟨total,hf,hg⟩ := sums f g b (target n) apart
  rw [(target_spec n).1] at total
  have rep := SignedDigitResidueRead.target_of_separated ((target n).map (change f g b))
    (List.pairwise_map.mpr (target_spec n).2.2.1) (total.trans eq.symm)
  change target (companion n f g)=_ at rep
  refine ⟨b,rep,eq,?_,?_⟩ <;> unfold selected <;> rw [rep]
  · exact hf
  · exact hg

/-- Both words have precisely the same occupied exponents, in the same order. -/
theorem positions (n : ℕ) (f g : ℕ→Bool)
    (apart : ∀ a∈target n, f a.1=true → g a.1=false) :
    (target (companion n f g)).map Prod.fst=(target n).map Prod.fst := by
  obtain ⟨b,rep,_⟩ := represented n f g apart
  rw [rep,List.map_map]; rfl

theorem same_discriminant (n : ℕ) (f g : ℕ→Bool)
    (apart : ∀ a∈target n, f a.1=true → g a.1=false) :
    discriminant (companion n f g) (selected f (companion n f g)) (selected g (companion n f g))=
      discriminant n (selected f n) (selected g n) := by
  obtain ⟨b,_,total,hf,hg⟩ := represented n f g apart
  rw [total,hf,hg]
  cases b <;> simp only [sign,if_true,Bool.false_eq_true,if_false] <;> unfold discriminant <;> ring

/-- Flipping the same remainder twice returns the input, even when the
first flip reversed the sign of the leading digit. -/
theorem involution (n : ℕ) (f g : ℕ→Bool)
    (apart : ∀ a∈target n, f a.1=true → g a.1=false) :
    companion (companion n f g) f g=n := by
  obtain ⟨b,_,total,hf,hg⟩ := represented n f g apart
  unfold companion at ⊢
  change (2*(selected f (companion n f g)+selected g (companion n f g))-(companion n f g:ℤ)).natAbs=n
  rw [total,hf,hg,show 2*(sign b*selected f n+sign b*selected g n)-
    sign b*(2*(selected f n+selected g n)-(n:ℤ))=sign b*n by ring]
  cases b <;> simp [sign]

/-- Every sign choice on the same separated support has magnitude within a
factor of two of the original. -/
theorem comparable {n : ℕ} (pos : 0<n) (f g : ℕ→Bool)
    (apart : ∀ a∈target n, f a.1=true → g a.1=false) :
    n<2*companion n f g ∧ companion n f g<2*n := by
  let m := companion n f g
  have same := positions n f g apart
  have mass_eq : mass (target m)=mass (target n) := by
    simpa only [mass,PrimeFactors.SignedBandSquareSaturation.abs_term,List.map_map,Function.comp_def]
      using congrArg (fun xs : List ℕ=>(xs.map fun e=>(2:ℤ)^e).sum) same
  have nonempty : target n≠[] := by
    intro eq
    have := (target_spec n).1
    rw [eq] at this
    simp [value] at this
    omega
  have mne : target m≠[] := by
    intro eq
    apply nonempty
    change (target m).map Prod.fst=(target n).map Prod.fst at same
    rw [eq,List.map_nil] at same
    exact List.map_eq_nil_iff.mp same.symm
  have both (k : ℕ) (ne : target k≠[]) :
      (k:ℤ)≤mass (target k) ∧ mass (target k)<2*(k:ℤ) := by
    have lt := word_budget _ ne (target_spec k).2.2.1
    have le := PrimeFactors.SignedBandSquareSaturation.abs_value (target k)
    rw [(target_spec k).1,abs_of_nonneg (Int.natCast_nonneg k)] at lt le
    exact ⟨le,lt⟩
  obtain ⟨nl,nh⟩ := both n nonempty
  obtain ⟨ml,mh⟩ := both m mne
  rw [mass_eq] at ml mh
  change n<2*m ∧ m<2*n
  omega

theorem companion_splits {n : ℕ} (big : 6≤n) (f g : ℕ→Bool)
    (apart : ∀ a∈target n, f a.1=true → g a.1=false)
    (sn : selected f n≠0) (tn : selected g n≠0)
    (square : (Int.sqrt (discriminant n (selected f n) (selected g n)))^2=
      discriminant n (selected f n) (selected g n)) :
    let m := companion n f g
    ∃ d∈readouts m (selected f m) (selected g m), 1<d ∧ d<m := by
  obtain ⟨b,rep,_,hf,hg⟩ := represented n f g apart
  have size := (comparable (by omega : 0<n) f g apart).1
  have signed : sign b≠0 := by cases b <;> decide
  have apart' : ∀ a∈target (companion n f g), f a.1=true → g a.1=false := by
    intro a ha
    rw [rep] at ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact apart x hx
  exact SignedBandSquareCertificate.square_splits (by omega) f g apart'
    (hf ▸ mul_ne_zero signed sn) (hg ▸ mul_ne_zero signed tn)
    (by simpa only [same_discriminant n f g apart] using square)

/-- The same two groups and square split two distinct coprime composites. -/
theorem simultaneous_example :
    companion 205 (fun i=>i==0) (fun i=>i==2 || i==8)=301 ∧
    discriminant 205 1 252=36^2 ∧ discriminant 301 1 252=36^2 ∧
    readouts 205 1 252={5,41} ∧ readouts 301 1 252={7,43} := by
  have ds : discriminant ((205:ℕ):ℤ) 1 252=36*36 := by decide
  have dt : discriminant ((301:ℕ):ℤ) 1 252=36*36 := by decide
  have rep : target 205=[(0,true),(2,false),(4,true),(6,false),(8,true)] :=
    SignedDigitResidueRead.target_of_separated _ (by decide) (by decide)
  refine ⟨?_,by decide,by decide,?_,?_⟩
  · simp only [companion,selected,rep]; decide
  · unfold readouts high low
    rw [ds,Int.sqrt_eq]; decide
  · unfold readouts high low
    rw [dt,Int.sqrt_eq]; decide

end PrimeFactors.SignedBandCompanion
