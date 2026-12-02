import PrimeFactors.ThirdGridFlatProfiles

/-! # A local test for discrepancy between two odd-grid profiles

The shift identity for complete profiles localizes to sixteen evaluations.
Its centers and test sites depend on the four candidate unit endings. -/

namespace PrimeFactors.OddGridLocalDifferences

open OddPrefixShiftKernel
open private PrimeFactors.OddPrimePrefixRecovery.opposite from PrimeFactors.OddPrimePrefixRecovery
open private PrimeFactors.OddPrefixShiftKernel.diff PrimeFactors.OddPrefixShiftKernel.diff_add
  PrimeFactors.OddPrefixShiftKernel.diff_comm PrimeFactors.OddPrefixShiftKernel.diff_column
  PrimeFactors.OddPrefixShiftKernel.triple PrimeFactors.OddPrefixShiftKernel.atom
  PrimeFactors.OddPrefixShiftKernel.core PrimeFactors.OddPrefixShiftKernel.eq_of_inverse
  PrimeFactors.OddPrefixShiftKernel.neg_of_inverse from PrimeFactors.OddPrefixShiftKernel

/-- All translated sites used in a finite iterated difference, with
multiplicities. At depth four there are sixteen entries. -/
def sites {A : Type*} [Sub A] : List A → A → List A
  | [], j => [j]
  | x::xs, j => sites xs (j-x) ++ sites xs j

theorem sites_length {A : Type*} [Sub A] (xs : List A) (j : A) :
    (sites xs j).length=2^xs.length := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih => simp only [sites,List.length_append,ih,List.length_cons,pow_succ]; omega

private noncomputable def delta {A : Type*} [AddCommGroup A] : List A → (A→Bit) → A → Bit
  | [], f => f
  | x::xs, f => PrimeFactors.OddPrefixShiftKernel.diff x (delta xs f)

private theorem local_eq {A : Type*} [AddCommGroup A] {f g : A→Bit} (xs : List A) (j : A)
    (same : ∀ i∈sites xs j, f i=g i) : delta xs f j=delta xs g j := by
  induction xs generalizing j with
  | nil => exact same j (by simp [sites])
  | cons a xs ih =>
    simp only [delta,PrimeFactors.OddPrefixShiftKernel.diff]
    rw [ih (j-a) (fun i hi=>same i (List.mem_append_left _ hi)),
      ih j (fun i hi=>same i (List.mem_append_right _ hi))]

noncomputable abbrev invSite {d : ℕ} (a : (ZMod d)ˣ) := (a⁻¹ : (ZMod d)ˣ).val

noncomputable def mass {d : ℕ} (u v w z j : ZMod d) : Bit :=
  (if j=u then 1 else 0)+(if j=v then 1 else 0)+(if j=w then 1 else 0)+(if j=z then 1 else 0)

/-- At any proposed center, agreement at the sixteen translated sites gives
the reflected-atom identity at that specific center. -/
theorem local_reflection {d : ℕ} [NeZero d] (odd : Odd d) (a b c e : (ZMod d)ˣ) (j : ZMod d)
    (same : ∀ i∈sites [invSite a, invSite b, invSite c, invSite e] j,
      column a i+column b i=column c i+column e i) :
    let u:=invSite a; let v:=invSite b; let w:=invSite c; let z:=invSite e
    mass u v w z j=mass u v w z (u+v+w+z-j) := by
  let u:=invSite a; let v:=invSite b; let w:=invSite c; let z:=invSite e
  let H (f:ZMod d→Bit):=delta [u,v,w,z] f
  have addH (f g : ZMod d→Bit) : H (f+g)=H f+H g := by
    simp only [H,delta,PrimeFactors.OddPrefixShiftKernel.diff_add]
  have h : H (column a+column b) j=H (column c+column e) j := local_eq [u,v,w,z] j same
  rw [addH,addH] at h
  have A : H (column a)=delta [v,w,z] (fun x=>1+PrimeFactors.OddPrefixShiftKernel.atom 0 x) := by
    dsimp only [H,delta]
    rw [PrimeFactors.OddPrefixShiftKernel.diff_comm u v,PrimeFactors.OddPrefixShiftKernel.diff_comm u w,
      PrimeFactors.OddPrefixShiftKernel.diff_comm u z,PrimeFactors.OddPrefixShiftKernel.diff_column odd a]
  have B : H (column b)=delta [u,w,z] (fun x=>1+PrimeFactors.OddPrefixShiftKernel.atom 0 x) := by
    dsimp only [H,delta]
    rw [PrimeFactors.OddPrefixShiftKernel.diff_comm v w,PrimeFactors.OddPrefixShiftKernel.diff_comm v z,
      PrimeFactors.OddPrefixShiftKernel.diff_column odd b]
  have C : H (column c)=delta [u,v,z] (fun x=>1+PrimeFactors.OddPrefixShiftKernel.atom 0 x) := by
    dsimp only [H,delta]
    rw [PrimeFactors.OddPrefixShiftKernel.diff_comm w z,PrimeFactors.OddPrefixShiftKernel.diff_column odd c]
  have E : H (column e)=delta [u,v,w] (fun x=>1+PrimeFactors.OddPrefixShiftKernel.atom 0 x) := by
    dsimp only [H,delta]; rw [PrimeFactors.OddPrefixShiftKernel.diff_column odd e]
  simp only [Pi.add_apply,A,B,C,E,delta,PrimeFactors.OddPrefixShiftKernel.triple] at h
  dsimp only
  change mass u v w z j=mass u v w z (u+v+w+z-j)
  have changeAt (x : ZMod d) : (u+v+w+z-j=x) ↔ (j=u+v+w+z-x) := by
    constructor <;> intro eq <;> linear_combination -eq
  simp only [mass,changeAt]
  change PrimeFactors.OddPrefixShiftKernel.atom u j+PrimeFactors.OddPrefixShiftKernel.atom v j+
      PrimeFactors.OddPrefixShiftKernel.atom w j+PrimeFactors.OddPrefixShiftKernel.atom z j=
    PrimeFactors.OddPrefixShiftKernel.atom (u+v+w+z-u) j+PrimeFactors.OddPrefixShiftKernel.atom (u+v+w+z-v) j+
      PrimeFactors.OddPrefixShiftKernel.atom (u+v+w+z-w) j+PrimeFactors.OddPrefixShiftKernel.atom (u+v+w+z-z) j
  rw [show u+v+w+z-u=v+w+z by abel,show u+v+w+z-v=u+w+z by abel,
      show u+v+w+z-w=u+v+z by abel,show u+v+w+z-z=u+v+w by abel]
  linear_combination (norm := (ring_nf; simp only [show (2:Bit)=0 by decide,mul_zero,zero_add,sub_zero,add_zero,neg_zero])) h

/-- The full-word equivalence classes, including both flat families. -/
def Matches {d : ℕ} (a b c e : (ZMod d)ˣ) :=
  Equivalent a b c e ∨ (a=b ∧ c=e) ∨ (a= -b ∧ c= -e)

private theorem classify_centers {d : ℕ} [NeZero d] (size : 1<d) (odd : Odd d)
    (a b c e : (ZMod d)ˣ)
    (atCenter : ∀j∈[invSite a, invSite b, invSite c, invSite e],
      mass (invSite a) (invSite b) (invSite c) (invSite e) j =
      mass (invSite a) (invSite b) (invSite c) (invSite e) (invSite a+invSite b+invSite c+invSite e-j)) :
    Matches a b c e := by
  letI : Fact (1<d):=⟨size⟩
  let s:=invSite a+invSite b+invSite c+invSite e
  let xs:=[invSite a, invSite b, invSite c, invSite e]
  have zero {j : ZMod d} (absent : j∉xs) : mass (invSite a) (invSite b) (invSite c) (invSite e) j=0 := by
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false,not_or] at absent
    simp [mass,absent.1,absent.2.1,absent.2.2.1,absent.2.2.2]
  have allj (j : ZMod d) : mass (invSite a) (invSite b) (invSite c) (invSite e) j =
      mass (invSite a) (invSite b) (invSite c) (invSite e) (s-j) := by
    by_cases inJ : j∈xs
    · exact atCenter _ inJ
    by_cases inR : s-j∈xs
    · have h:=atCenter _ inR
      change _=mass _ _ _ _ (s-(s-j)) at h
      rw [sub_sub_cancel] at h; exact h.symm
    rw [zero inJ,zero inR]
  have result:=PrimeFactors.OddPrefixShiftKernel.core odd (show invSite a≠0 from (a⁻¹).ne_zero)
      (show invSite b≠0 from (b⁻¹).ne_zero) (show invSite c≠0 from (c⁻¹).ne_zero) (z:=invSite e) allj
  have eq (x y : (ZMod d)ˣ) : invSite x=invSite y ↔ x=y :=
    ⟨PrimeFactors.OddPrefixShiftKernel.eq_of_inverse,by rintro rfl; rfl⟩
  have neg (x y : (ZMod d)ˣ) : invSite x= -invSite y ↔ x= -y :=
    ⟨PrimeFactors.OddPrefixShiftKernel.neg_of_inverse,by rintro rfl; simp [invSite]⟩
  simpa only [Matches,Equivalent,eq,neg] using result

/-- Two inequivalent rows always admit a center specified by the four
endings alone. At least one of its sixteen sites detects their difference. -/
theorem one_stencil {d : ℕ} [NeZero d] (size : 1<d) (odd : Odd d) (a b c e : (ZMod d)ˣ)
    (different : ¬Matches a b c e) :
    let xs:=[invSite a, invSite b, invSite c, invSite e]
    ∃ j∈xs, mass (invSite a) (invSite b) (invSite c) (invSite e) j ≠
      mass (invSite a) (invSite b) (invSite c) (invSite e) (invSite a+invSite b+invSite c+invSite e-j) ∧
      ∃ i∈sites xs j, column a i+column b i≠column c i+column e i := by
  have h:=mt (classify_centers size odd a b c e) different
  push_neg at h
  obtain ⟨j,hj,bad⟩:=h
  refine ⟨j,hj,bad,?_⟩
  by_contra! no
  exact bad (local_reflection odd a b c e j no)

private noncomputable def lower (xs : List ℤ) := (xs.map (fun x=>min x 0)).sum
private noncomputable def upper (xs : List ℤ) := (xs.map (fun x=>max x 0)).sum

private theorem width (xs : List ℤ) : upper xs-lower xs = ((xs.map Int.natAbs).sum:ℤ) := by
  induction xs with
  | nil => simp [upper,lower]
  | cons x xs ih =>
    simp only [upper,lower,List.map_cons,List.sum_cons,Nat.cast_add] at ih ⊢
    rw [Int.natCast_natAbs]
    by_cases h : 0≤x
    · simp only [max_eq_left h,min_eq_right h,abs_of_nonneg h]; omega
    · simp only [max_eq_right (by omega : x≤0),min_eq_left (by omega : x≤0),abs_of_neg (by omega : x<0)]; omega

private theorem bounds (xs : List ℤ) (y i : ℤ) (hi : i∈sites xs y) :
    y-upper xs ≤ i ∧ i≤y-lower xs := by
  induction xs generalizing y with
  | nil => simp [sites] at hi; simp [hi,upper,lower]
  | cons x xs ih =>
    rcases List.mem_append.mp hi with a|b
    · have h:=ih (y-x) a
      change y-(max x 0+upper xs) ≤ i ∧ i≤y-(min x 0+lower xs)
      omega
    · have h:=ih y b
      change y-(max x 0+upper xs) ≤ i ∧ i≤y-(min x 0+lower xs)
      omega

private theorem site_self (xs : List ℤ) (j : ℤ) : j∈sites xs j := by
  induction xs with
  | nil => simp [sites]
  | cons x xs ih => exact List.mem_append_right _ ih

private theorem singleton_site (xs : List ℤ) (y : ℤ) (mem : y∈xs) (j : ℤ) :
    j-y∈sites xs j := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with eq|later
    · subst y; exact List.mem_append_left _ (site_self xs _)
    · exact List.mem_append_right _ (ih later)

private theorem radius (xs : List ℤ) (y i : ℤ) (yc : y∈xs) (ir : i∈sites xs y) :
    i.natAbs≤(xs.map Int.natAbs).sum := by
  have iy:=bounds xs y i ir
  have cy:=bounds xs 0 (0-y) (singleton_site xs y yc 0)
  have w:=width xs
  omega

private theorem cast_sites {d : ℕ} (xs : List ℤ) (y : ℤ) :
    sites (xs.map (fun x : ℤ=>(x:ZMod d))) (y:ZMod d)=(sites xs y).map (fun x : ℤ=>(x:ZMod d)) := by
  induction xs generalizing y with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,sites,List.map_append,←Int.cast_sub,ih]

private theorem at_signed {d K : ℕ} [NeZero d] (odd : Odd d) (a b c e : (ZMod d)ˣ)
    (same : ∀ j : ℕ, 0<j → j≤K → column a (j:ZMod d)+column b (j:ZMod d)=column c (j:ZMod d)+column e (j:ZMod d))
    {i : ℤ} (small : i.natAbs≤K) :
    column a (i:ZMod d)+column b (i:ZMod d)=column c (i:ZMod d)+column e (i:ZMod d) := by
  by_cases zero : (i:ZMod d)=0
  · simp [zero,column]
  have pos : 0 < i.natAbs:=by
    by_contra! h
    have iz : i=0:=by omega
    exact zero (by simp [iz])
  have eq:=same _ pos small
  rcases Int.natAbs_eq i with ip|im
  · rw [ip,Int.cast_natCast]; exact eq
  · have zi : (i:ZMod d) = -((i.natAbs:ℕ):ZMod d) := by
      simpa only [Int.cast_neg,Int.cast_natCast] using congrArg (Int.cast : ℤ→ZMod d) im
    have nz : ((i.natAbs:ℕ):ZMod d)≠0:=by
      intro bad; apply zero
      calc (i:ZMod d) = -((i.natAbs:ℕ):ZMod d) := zi
           _ = 0 := by simp [bad]
    have refl (x : (ZMod d)ˣ) : column x (i:ZMod d)=1+column x (i.natAbs:ZMod d) := by
      rw [zi]
      exact PrimeFactors.OddPrimePrefixRecovery.opposite odd x nz
    rw [refl,refl,refl,refl]
    linear_combination eq

/-- Sufficient uniform condition on four candidate rows. Signed representatives
of their inverse endings of total magnitude K need only the first K sites.
This also covers four distinct nonflat endings at any odd modulus. -/
theorem short_inverses {d K : ℕ} [NeZero d] (size : 1<d) (odd : Odd d)
    (a b c e : (ZMod d)ˣ) (A B C E : ℤ)
    (ca : (A:ZMod d)=invSite a) (cb : (B:ZMod d)=invSite b)
    (cc : (C:ZMod d)=invSite c) (ce : (E:ZMod d)=invSite e)
    (len : A.natAbs+B.natAbs+C.natAbs+E.natAbs≤K)
    (same : ∀ j : ℕ, 0<j → j≤K → column a (j:ZMod d)+column b (j:ZMod d)=column c (j:ZMod d)+column e (j:ZMod d)) :
    Matches a b c e := by
  by_contra diff
  obtain ⟨j,hj,_,i,hit,bad⟩:=one_stencil size odd a b c e diff
  let xs:=[A,B,C,E]
  have cast : xs.map (fun x : ℤ=>(x:ZMod d))=[invSite a,invSite b,invSite c,invSite e] := by simp [xs,ca,cb,cc,ce]
  rw [←cast] at hj hit
  obtain ⟨y,yc,rfl⟩:=List.mem_map.mp hj
  rw [cast_sites] at hit
  obtain ⟨z,zc,rfl⟩:=List.mem_map.mp hit
  apply bad (at_signed odd a b c e same ?_)
  apply (radius xs y z yc zc).trans
  simpa only [xs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc] using len

private def pairBit (a b j : ℕ) := ((j*a%233)+(j*b%233))%2

/-- Two nonflat rows with equal public product and four distinct signed
inverse endings. Their first 24 readings agree and their 25th differs. -/
theorem control :
    29*69%466=137 ∧ 207*165%466=137 ∧
    ((-8:ℤ)*29)%233=1 ∧ ((-27:ℤ)*69)%233=1 ∧
    ((-9:ℤ)*207)%233=1 ∧ ((-24:ℤ)*165)%233=1 ∧ 8+27+9+24≤ThirdGridFlatProfiles.cutoff 233 ∧
    (∀j : Fin 25, pairBit 29 69 j.val=pairBit 207 165 j.val) ∧
    pairBit 29 69 25≠pairBit 207 165 25 := by decide +kernel

end PrimeFactors.OddGridLocalDifferences
