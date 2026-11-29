import PrimeFactors.JacobiResidueLift

/-! # The binary kernel of the complete half-indicator vector

The first M translates of any binary profile which flips after M=2^d
steps are linearly independent together with the constant profile. The
proof descends to the sum of the two half-translates. As a result, a
binary relation among the full 2M shifts consists of antipodal pairs and
contains an even number of those pairs. -/

namespace PrimeFactors.HalfIndicatorKernel

open Finset

abbrev Bit := ZMod 2

/-- The observed vector is indexed by the translating position x. -/
noncomputable def observe (n : ℕ) (f v : ℕ → Bit) (x : ℕ) : Bit :=
  ∑ i∈range n,v i*f (x+i)

private theorem fold (m : ℕ) (f v : ℕ → Bit) (anti : ∀ x, f (x+m)=f x+1) (x : ℕ) :
    observe (m+m) f v x =
      observe m f (fun i => v i+v (i+m)) x + ∑ i∈range m,v (i+m) := by
  simp only [observe,sum_range_add]
  simp_rw [Nat.add_comm m _]
  simp_rw [←Nat.add_assoc,anti,mul_add,mul_one,add_mul]
  rw [sum_add_distrib,sum_add_distrib]
  abel

/-- No nonzero affine relation on the first half of the translates. -/
theorem independent (d : ℕ) (f v : ℕ → Bit) (c : Bit)
    (anti : ∀ x, f (x+2^d)=f x+1) (rel : ∀ x, c+observe (2^d) f v x=0) :
    c=0 ∧ ∀ i<2^d, v i=0 := by
  induction d generalizing f v c with
  | zero =>
    have a := rel 0
    have b := rel 1
    have e := anti 0
    simp [observe] at a b e
    rw [e,mul_add,mul_one,←add_assoc,a,zero_add] at b
    simp [b] at a
    refine ⟨a,fun i hi => ?_⟩
    have zero : i=0 := by simpa using hi
    simpa [zero] using b
  | succ d ih =>
    let m := 2^d
    have size : 2^(d+1)=m+m := by simp [m,pow_succ,Nat.mul_two]
    let g (x : ℕ) := f x+f (x+m)
    have gAnti (x : ℕ) : g (x+m)=g x+1 := by
      dsimp [g]
      rw [Nat.add_assoc,←size,anti]
      abel
    have zeroG (x : ℕ) : observe (m+m) g v x = 0 := by
      have diff : observe (m+m) g v x = observe (2^(d+1)) f v x+observe (2^(d+1)) f v (x+m) := by
        simp only [size,observe,g,mul_add,sum_add_distrib]
        congr 1
        apply sum_congr rfl
        intro i _
        rw [show x+i+m=x+m+i by omega]
      rw [diff]
      have l := rel x
      have r := rel (x+m)
      have eq := add_left_cancel (l.trans r.symm)
      rw [eq,CharTwo.add_self_eq_zero]
    obtain ⟨_,same⟩ := ih g (fun i => v i+v (i+m)) (∑ i∈range m,v (i+m)) gAnti
      (fun x => by rw [←zeroG x,fold m g v gAnti,add_comm])
    have eqHalf (i : ℕ) (hi : i<m) : v (i+m)=v i := by
      apply sub_eq_zero.mp
      simpa only [CharTwo.sub_eq_add,add_comm] using same i hi
    have reduce (x : ℕ) : observe (2^(d+1)) f v x = observe m g v x := by
      rw [size,observe,sum_range_add,observe]
      simp_rw [Nat.add_comm m _]
      dsimp only [g]
      simp_rw [mul_add,sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [eqHalf i (mem_range.mp hi),Nat.add_assoc]
    obtain ⟨out,low⟩ := ih g v c gAnti (fun x => by rw [←reduce]; exact rel x)
    refine ⟨out,fun i hi => ?_⟩
    by_cases first : i<m
    · exact low i first
    · have fit : i-m<m := by omega
      rw [show i=i-m+m by omega,eqHalf (i-m) fit]
      exact low _ fit

/-- Complete kernel for the 2M cyclic translations. Coefficients at
opposite positions agree, and their value has zero sum over one half. -/
theorem kernel (d : ℕ) (f v : ℕ → Bit) (anti : ∀ x, f (x+2^d)=f x+1) :
    (∀ x, observe (2^d+2^d) f v x=0) ↔
      (∀ i<2^d, v i=v (i+2^d)) ∧ ∑ i∈range (2^d),v i=0 := by
  let m := 2^d
  constructor
  · intro rel
    obtain ⟨sum,all⟩ := independent d f (fun i => v i+v (i+m)) (∑ i∈range m,v (i+m)) anti
      (fun x => by rw [add_comm,←fold m f v anti]; exact rel x)
    have eq (i : ℕ) (hi : i<m) : v i=v (i+m) := by
      apply sub_eq_zero.mp
      simpa only [CharTwo.sub_eq_add] using all i hi
    exact ⟨eq,(sum_congr rfl (fun i hi => eq i (mem_range.mp hi))).trans sum⟩
  · rintro ⟨eq,sum⟩ x
    rw [fold _ _ _ anti]
    have zeros : observe m f (fun i => v i+v (i+m)) x=0 := by
      apply sum_eq_zero
      intro i hi
      change (v i+v (i+2^d))*f (x+i)=0
      rw [←eq i (mem_range.mp hi),CharTwo.add_self_eq_zero,zero_mul]
    rw [zeros,zero_add]
    exact (sum_congr rfl (fun i hi => (eq i (mem_range.mp hi)).symm)).trans sum

/-- Translating any observed row by an antipode toggles it by the total
input coefficient. The first M readings and the reading at M therefore
determine the full list of 2M readings. -/
theorem antipodal_reading (m n : ℕ) (f v : ℕ → Bit) (anti : ∀ x, f (x+m)=f x+1) (x : ℕ) :
    observe n f v (x+m)=observe n f v x+∑ i∈range n,v i := by
  unfold observe
  simp_rw [show ∀ i, x+m+i=x+i+m by intro i; omega,anti,mul_add,mul_one,sum_add_distrib]

theorem sufficient_rows {m n : ℕ} (pos : 0<m) (f v w : ℕ → Bit) (anti : ∀ x, f (x+m)=f x+1)
    (first : ∀ j<m, observe n f v j=observe n f w j) (last : observe n f v m=observe n f w m) :
    ∀ j<2*m, observe n f v j=observe n f w j := by
  have atZero := first 0 pos
  have atM := antipodal_reading m n f v anti 0
  have atM' := antipodal_reading m n f w anti 0
  simp only [zero_add] at atM atM'
  rw [atM,atM',atZero] at last
  have weight := add_left_cancel last
  intro j hi
  by_cases small : j<m
  · exact first j small
  · have e : j=j-m+m := by omega
    rw [e,antipodal_reading _ _ _ _ anti,antipodal_reading _ _ _ _ anti,weight,
      first (j-m) (by omega)]

private noncomputable def spike (a i : ℕ) : Bit := if i=a then 1 else 0

private theorem spikes {m a : ℕ} (inside : a<m) (f : ℕ → Bit) (x : ℕ) :
    observe m f (spike a) x=f (x+a) := by simp [observe,spike,ite_mul,Finset.mem_range.mpr inside]

private theorem observe_add (m : ℕ) (f v w : ℕ → Bit) (x : ℕ) :
    observe m f (fun i => v i+w i) x=observe m f v x+observe m f w x := by
  simp [observe,add_mul,sum_add_distrib]

/-- After writing each column as a first-half shift plus a constant, an
unordered pair is determined by its parity of orientations and by its two
indices, with all repeated-index pairs having the same zero index vector. -/
theorem pairs (d : ℕ) (f : ℕ → Bit) (anti : ∀ x, f (x+2^d)=f x+1)
    {a b c e : ℕ} (al : a<2^d) (bl : b<2^d) (cl : c<2^d) (el : e<2^d)
    (s t : Bit) :
    (∀ x, s+f (x+a)+f (x+b)=t+f (x+c)+f (x+e)) ↔
      s=t ∧ ((a=b ∧ c=e) ∨ (a=c ∧ b=e) ∨ (a=e ∧ b=c)) := by
  constructor
  · intro readings
    let v (i : ℕ) := (spike a i+spike b i)+(spike c i+spike e i)
    have rel (x : ℕ) : (s+t)+observe (2^d) f v x=0 := by
      have eq := readings x
      have add : (s+f (x+a)+f (x+b))+(t+f (x+c)+f (x+e))=0 := by rw [eq,CharTwo.add_self_eq_zero]
      unfold v
      rw [observe_add,observe_add,observe_add,spikes al,spikes bl,spikes cl,spikes el]
      convert add using 1
      abel
    obtain ⟨zero,all⟩ := independent d f v (s+t) anti rel
    have st : s=t := sub_eq_zero.mp (by simpa only [CharTwo.sub_eq_add] using zero)
    refine ⟨st,?_⟩
    by_cases ab : a=b
    · left
      refine ⟨ab,?_⟩
      by_contra ce
      have h := all c cl
      simp [v,spike,ab,ce,CharTwo.add_self_eq_zero] at h
    · by_cases ac : a=c
      · right; left
        refine ⟨ac,?_⟩
        by_contra be
        have h := all b bl
        simp [v,spike,←ac,Ne.symm ab,be] at h
      · have ae : a=e := by
          by_contra ae
          have h := all a al
          simp [v,spike,ac,ae,ab] at h
        right; right
        refine ⟨ae,?_⟩
        by_contra bc
        have h := all b bl
        simp [v,spike,←ae,Ne.symm ab,bc] at h
  · rintro ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ x
    · simp [add_assoc,CharTwo.add_self_eq_zero]
    · rfl
    · abel

open private PrimeFactors.JacobiResidueLift.squared_difference PrimeFactors.JacobiResidueLift.half_congr
  PrimeFactors.JacobiResidueLift.odd_cast PrimeFactors.JacobiResidueLift.one_lift from PrimeFactors.JacobiResidueLift

/-- Half of the modulus at depth d; d=0 means the modulus is eight. -/
def H (d : ℕ) := 4*2^d

private theorem five_power (d : ℕ) : ∃ u : ℕ, Odd u ∧ 5^(2^d)=1+H d*u := by
  obtain ⟨u,odd,eq⟩ := PrimeFactors.JacobiResidueLift.squared_difference
    (a:=5) (b:=1) (t:=2) (c:=1) (by decide) (by decide) (by decide) (by decide) (by decide) d
  exact ⟨u,odd,by simpa [pow_add,H] using eq⟩

private theorem five_flip (d i : ℕ) {j : ℕ} (jo : Odd j) :
    (JacobiResidueLift.half (H d) j (5^(i+2^d)):Bit) =
      (JacobiResidueLift.half (H d) j (5^i):Bit)+1 := by
  obtain ⟨u,odd,eq⟩ := five_power d
  have hpos : 0<H d := by unfold H; positivity
  have mult : j*5^(i+2^d)=j*5^i+H d*(j*5^i*u) := by rw [pow_add,eq]; ring
  unfold JacobiResidueLift.half
  rw [mult,Nat.add_mul_div_left _ _ hpos]
  have o : Odd (j*5^i*u) := (jo.mul (show Odd (5^i) from (by decide : Odd 5).pow)).mul odd
  simp [PrimeFactors.JacobiResidueLift.odd_cast o]

/-- The columns are indexed by powers of five modulo 2H; the input vector
represents the parity of the multiplicity of each column. -/
noncomputable def vector (d : ℕ) (v : ℕ → Bit) (j : ℕ) : Bit :=
  ∑ i∈range (2^d+2^d),v i*(JacobiResidueLift.half (H d) j (5^i):Bit)

/-- Exact kernel for the complete list of proper odd multiplier readings
on the powers-of-five columns. -/
theorem vector_kernel (d : ℕ) (v : ℕ → Bit) :
    (∀ j<2*H d, Odd j → vector d v j=0) ↔
      (∀ i<2^d, v i=v (i+2^d)) ∧ ∑ i∈range (2^d),v i=0 := by
  let f (i : ℕ) : Bit := JacobiResidueLift.half (H d) 1 (5^i)
  have anti (x : ℕ) : f (x+2^d)=f x+1 := five_flip d x (by decide)
  have pos : 0<2*H d := by unfold H; positivity
  constructor
  · intro readings
    apply (kernel d f v anti).mp
    intro x
    let j := (5^x)%(2*H d)
    have odd : Odd (5^x) := (by decide : Odd 5).pow
    have jo : Odd j := Nat.odd_iff.mpr (by
      rw [show j=(5^x)%(2*H d) by rfl,Nat.mod_mod_of_dvd _ (dvd_mul_right 2 _)]
      exact Nat.odd_iff.mp odd)
    have eq : observe (2^d+2^d) f v x=vector d v j := by
      apply sum_congr rfl
      intro i _
      congr 2
      apply congrArg (fun u : ℕ => (u:Bit))
      change 1*5^(x+i)/(H d)%2=j*5^i/(H d)%2
      rw [one_mul,pow_add]
      exact PrimeFactors.JacobiResidueLift.half_congr ((Nat.mod_modEq (5^x) (2*H d)).mul_right (5^i)).symm
    exact eq.trans (readings j (Nat.mod_lt _ pos) jo)
  · intro balanced j _ odd
    let F (i : ℕ) : Bit := JacobiResidueLift.half (H d) j (5^i)
    have h := (kernel d F v (fun x => five_flip d x odd)).mpr balanced 0
    simpa only [observe,zero_add,F,vector] using h

private theorem five_shift (d i : ℕ) :
    5^(i+2^d) ≡ 5^i+H d [MOD 2*H d] := by
  obtain ⟨u,odd,eq⟩ := five_power d
  obtain ⟨w,ew⟩ := (show Odd (5^i*u) from (show Odd (5^i) from (by decide : Odd 5).pow).mul odd)
  rw [pow_add,eq,show 5^i*(1+H d*u)=5^i+H d*(5^i*u) by ring,ew,
    show 5^i+H d*(2*w+1)=(5^i+H d)+(2*H d)*w by ring]
  simp [Nat.ModEq]

private theorem other_lift {a b m : ℕ} (pos : 0<m) (same : a≡b [MOD m])
    (different : ¬a≡b [MOD 2*m]) : a≡b+m [MOD 2*m] := by
  obtain ⟨e,ae⟩ := PrimeFactors.JacobiResidueLift.one_lift a pos
  obtain ⟨f,bf⟩ := PrimeFactors.JacobiResidueLift.one_lift b pos
  have equal : a%m=b%m := same
  have addb := (Nat.mod_modEq b (2*m)).add_right m
  apply Nat.ModEq.trans _ addb
  change a%(2*m)=(b%(2*m)+m)%(2*m)
  change ¬a%(2*m)=b%(2*m) at different
  have low := Nat.mod_lt b pos
  cases e <;> cases f <;> simp_all [JacobiResidueLift.lift]
  · rw [show b%m+m+m=b%m+2*m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (show b%m<2*m by omega)]
  · exact (Nat.mod_eq_of_lt (by omega : b%m+m<2*m)).symm

/-- Every odd residue equal to one modulo four has a powers-of-five
representative. The induction chooses one of the two possible lifts
at each extra dyadic digit. -/
theorem five_representative (d : ℕ) {a : ℕ} (one : a%4=1) :
    ∃ i<2*2^d, a≡5^i [MOD 2*H d] := by
  induction d with
  | zero =>
    rcases (show a%8=1 ∨ a%8=5 by omega) with first|second
    · exact ⟨0,by decide,by simpa [H,Nat.ModEq] using first⟩
    · exact ⟨1,by decide,by simpa [H,Nat.ModEq] using second⟩
  | succ d ih =>
    obtain ⟨i,il,eq⟩ := ih
    have double : H (d+1)=2*H d := by simp [H,pow_succ]; ring
    by_cases keep : a≡5^i [MOD 2*H (d+1)]
    · exact ⟨i,by rw [pow_succ]; omega,keep⟩
    · have lower : a≡5^i [MOD H (d+1)] := double ▸ eq
      have alt := other_lift (by unfold H; positivity : 0<H (d+1)) lower keep
      exact ⟨i+2^(d+1),by rw [pow_succ]; omega,alt.trans (five_shift (d+1) i).symm⟩

private theorem translated_half {h j r : ℕ} (pos : 0<h) (jo : Odd j) :
    JacobiResidueLift.half h j (r+h)=(JacobiResidueLift.half h j r+1)%2 := by
  unfold JacobiResidueLift.half
  rw [show j*(r+h)=j*r+h*j by ring,Nat.add_mul_div_left _ _ pos]
  have odd := Nat.odd_iff.mp jo
  omega

/-- Every odd column, including upper-half representatives, agrees at
every odd multiplier with one of the powers-of-five columns of the kernel
theorem. Reflection r↔H−r supplies the other residue modulo four. -/
theorem all_columns (d : ℕ) {a : ℕ} (ao : Odd a) :
    ∃ i<2*2^d, ∀ j : ℕ, Odd j →
      JacobiResidueLift.half (H d) j a=JacobiResidueLift.half (H d) j (5^i) := by
  let h := H d
  have four : 4∣h := dvd_mul_right _ _
  have hp : 0<h := by dsimp [h,H]; positivity
  have compare {r i : ℕ} (pr : r≡5^i [MOD 2*h]) (j : ℕ) :
      JacobiResidueLift.half h j r=JacobiResidueLift.half h j (5^i) :=
    PrimeFactors.JacobiResidueLift.half_congr (pr.mul_left j)
  by_cases one : a%4=1
  · obtain ⟨i,il,pr⟩ := five_representative d one
    exact ⟨i,il,fun j _ => compare pr j⟩
  · let r := a%h
    let b := h-r
    have ro : Odd r := Nat.odd_iff.mpr (by
      rw [show r=a%h by rfl,Nat.mod_mod_of_dvd _ (dvd_trans (by decide : 2∣4) four)]
      exact Nat.odd_iff.mp ao)
    have rl : r<h := Nat.mod_lt _ hp
    have r4 : r%4=a%4 := Nat.mod_mod_of_dvd _ four
    have sum : r+b=h := by dsimp [b]; omega
    have ab := Nat.odd_iff.mp ao
    have oneB : b%4=1 := by obtain ⟨t,ht⟩ := four; omega
    obtain ⟨e,ae⟩ := PrimeFactors.JacobiResidueLift.one_lift a hp
    let z := JacobiResidueLift.lift h b e
    have zm : z%4=1 := by
      obtain ⟨t,ht⟩ := four
      cases e <;> simp_all [z,JacobiResidueLift.lift]
    obtain ⟨i,il,pr⟩ := five_representative d zm
    refine ⟨i,il,fun j jo => ?_⟩
    have original := (PrimeFactors.JacobiResidueLift.half_congr
      ((Nat.mod_modEq a (2*h)).mul_left j).symm)
    change JacobiResidueLift.half h j a=JacobiResidueLift.half h j (5^i)
    calc
      _ = JacobiResidueLift.half h j (a%(2*h)) := original
      _ = JacobiResidueLift.half h j z := by
        rw [ae]
        have comp := JacobiResidueLift.complementary_halves hp four jo ro sum
        change JacobiResidueLift.half h j (JacobiResidueLift.lift h r e)=_
        cases e <;> simp [z,JacobiResidueLift.lift,translated_half hp jo,comp]
      _ = _ := compare pr j

/-- The half-indicator column of the power with exponent i. -/
noncomputable def column (d i j : ℕ) : Bit := JacobiResidueLift.half (H d) j (5^i)

/-- The actual odd-multiplier readings of any two first-half power labels
plus an orientation bit classify the pair, apart from the repeated-label
case. The other orientations add one by five_flip, and all_columns
covers the remaining odd residues. -/
theorem column_pairs (d : ℕ) {a b c e : ℕ} (al : a<2^d) (bl : b<2^d) (cl : c<2^d)
    (el : e<2^d) (s t : Bit) :
    (∀ j : ℕ, Odd j → s+column d a j+column d b j=t+column d c j+column d e j) ↔
      s=t ∧ ((a=b ∧ c=e) ∨ (a=c ∧ b=e) ∨ (a=e ∧ b=c)) := by
  let f (i : ℕ) : Bit := column d i 1
  have anti (x : ℕ) : f (x+2^d)=f x+1 := five_flip d x (by decide)
  constructor
  · intro h
    apply (pairs d f anti al bl cl el s t).mp
    intro x
    have reads := h (5^x) ((by decide : Odd 5).pow)
    simpa [f,column,JacobiResidueLift.half,pow_add] using reads
  · rintro ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ j _
    · simp [add_assoc,CharTwo.add_self_eq_zero]
    · rfl
    · abel

/-- Once the sum of the power indices is fixed modulo their period, a
repeated-index signature also recovers its index. For canonical power
indices the largest possible sum is smaller than that period. -/
theorem column_pairs_with_sum (d : ℕ) {a b c e : ℕ} (al : a<2^d) (bl : b<2^d)
    (cl : c<2^d) (el : e<2^d) (s t : Bit) (sum : a+b≡c+e [MOD 2*2^d]) :
    (∀ j : ℕ, Odd j → s+column d a j+column d b j=t+column d c j+column d e j) ↔
      s=t ∧ ((a=c ∧ b=e) ∨ (a=e ∧ b=c)) := by
  rw [column_pairs d al bl cl el]
  have eq : a+b=c+e := by
    change (a+b)%(2*2^d)=(c+e)%(2*2^d) at sum
    simpa only [Nat.mod_eq_of_lt (by omega : a+b<2*2^d),
      Nat.mod_eq_of_lt (by omega : c+e<2*2^d)] using sum
  constructor
  · rintro ⟨st,same|rest⟩
    · exact ⟨st,Or.inl (by obtain ⟨ab,ce⟩ := same; omega)⟩
    · exact ⟨st,rest⟩
  · exact fun ⟨st,rest⟩ => ⟨st,Or.inr rest⟩

private noncomputable def packed (h a : ℕ) : ℕ :=
  ((List.range h).map (fun i => JacobiResidueLift.half h (2*i+1) a * 2^i)).sum

private noncomputable def words (h labels : ℕ) : List ℕ :=
  (List.range labels).map (fun i => packed h (2*i+1))

private noncomputable def countPairs (words : List ℕ) : ℕ :=
  (words.flatMap (fun a => words.map (Nat.xor a))).eraseDups.length

/-- Independent direct enumeration on the full and the lower domains,
for the moduli eight and sixteen. Bitmap positions use every odd j. -/
theorem small_counts :
    countPairs (words 4 4)=2 ∧ countPairs (words 4 2)=1 ∧
    countPairs (words 8 8)=4 ∧ countPairs (words 8 4)=2 := by
  rw [show words 4 4=[12,12,3,3] by decide +kernel,show words 4 2=[12,12] by decide +kernel,
    show words 8 8=[240,150,150,240,15,105,105,15] by decide +kernel,
    show words 8 4=[240,150,150,240] by decide +kernel]
  decide +kernel

end PrimeFactors.HalfIndicatorKernel
