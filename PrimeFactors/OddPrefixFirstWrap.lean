import PrimeFactors.OddPrefixTernarySeparation

/-! # The first wrap of an unmatched folded magnitude -/

namespace PrimeFactors.OddPrefixFirstWrap

open OddPrefixShiftKernel OddPrefixTernarySeparation
open private PrimeFactors.OddPrefixTernarySeparation.negative from PrimeFactors.OddPrefixTernarySeparation
open private PrimeFactors.OddPrimePrefixRecovery.odd_cast from PrimeFactors.OddPrimePrefixRecovery

private def has (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => if x=y then true else has x ys

private def remove (x : ℕ) : List ℕ → List ℕ
  | [] => []
  | y :: ys => if x=y then ys else y :: remove x ys

private theorem has_eq (x : ℕ) (xs : List ℕ) : has x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [has]
  | cons y ys ih => by_cases eq : x=y <;> simp [has,eq,ih]

private theorem remove_eq (x : ℕ) (xs : List ℕ) : remove x xs = xs.erase x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases eq : x=y
    · simp [eq,remove]
    · simp [remove,List.erase_cons,eq,Ne.symm eq,ih]

/-- Cancel equal magnitudes in pairs. A list of four input entries needs only
comparisons, insertion and deletion on lists of at most three prior entries. -/
def support : List ℕ→List ℕ
  | []=>[]
  | x::xs=>let s:=support xs; if has x s then remove x s else x::s

private theorem nodup (xs : List ℕ) : (support xs).Nodup:=by
  induction xs with
  | nil=>simp [support]
  | cons x xs ih=>
    simp only [support,has_eq,remove_eq]
    split
    · exact ih.erase _
    · exact List.nodup_cons.mpr ⟨‹_›,ih⟩

private theorem subset (xs : List ℕ) {x : ℕ} (hx : x∈support xs) : x∈xs:=by
  induction xs with
  | nil=>simp [support] at hx
  | cons y ys ih=>
    simp only [support,has_eq,remove_eq] at hx
    split at hx
    · exact List.mem_cons_of_mem _ (ih (List.mem_of_mem_erase hx))
    · rcases List.mem_cons.mp hx with same|z
      · exact List.mem_cons.mpr (Or.inl same)
      · exact List.mem_cons_of_mem _ (ih z)

private theorem summed (xs : List ℕ) (f : ℕ→Bit) :
    ((support xs).map f).sum=(xs.map f).sum:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    simp only [support,has_eq,remove_eq]
    split
    · rename_i h
      have e:=((List.perm_cons_erase h).map f).sum_eq
      simp only [List.map_cons,List.sum_cons] at e ⊢
      rw [←ih,e,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
    · simp [ih]

def magnitude (d x : ℕ) := min x (d-x)
def entries (d a b c e : ℕ) := [magnitude d a,magnitude d b,magnitude d c,magnitude d e]
def active (d a b c e : ℕ) := support (entries d a b c e)
def highest : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (highest xs)
def site (d m : ℕ) := (d-1)/m+1

private theorem highest_le {xs : List ℕ} {n : ℕ} : highest xs≤n ↔ ∀x∈xs,x≤n:=by
  induction xs with
  | nil=>simp [highest]
  | cons x xs ih=>
    change max x (highest xs)≤n ↔ _
    simp [max_le_iff,ih]

private theorem highest_mem {xs : List ℕ} (ne : xs≠[]) : highest xs∈xs:=by
  induction xs with
  | nil=>exact (ne rfl).elim
  | cons x xs ih=>
    by_cases empty : xs=[]
    · simp [empty,highest]
    · change max x (highest xs)∈x::xs
      rcases le_total x (highest xs) with h|h
      · rw [max_eq_right h]; exact List.mem_cons_of_mem _ (ih empty)
      · simp [max_eq_left h]

private theorem member_le {xs : List ℕ} {x : ℕ} (h : x∈xs) : x≤highest xs :=
  highest_le.mp le_rfl _ h

private theorem site_bounds {d m : ℕ} (dp : 0<d) (mp : 0<m) :
    d≤site d m*m ∧ site d m*m<d+m := by
  have below:=Nat.div_mul_le_self (d-1) m
  have above:=Nat.lt_mul_div_succ (d-1) mp
  rw [Nat.mul_comm m] at above
  unfold site
  constructor
  · omega
  · rw [Nat.add_mul,one_mul]; omega

private theorem mag {d : ℕ} [prime : Fact d.Prime] (odd : Odd d) {x : ZMod d} (xn : x≠0) :
    0<magnitude d x.val ∧ 2*magnitude d x.val<d := by
  have xp:=Nat.pos_of_ne_zero ((ZMod.val_eq_zero x).not.mpr xn)
  have xd:=x.val_lt
  have := Nat.odd_iff.mp odd
  dsimp [magnitude]
  omega

private noncomputable def sign {d : ℕ} (x : ZMod d) : Bit := if x.val≤d-x.val then 0 else 1

private theorem single {d : ℕ} [prime : Fact d.Prime] (odd : Odd d)
    {x : ZMod d} (xn : x≠0) {j : ℕ} (jp : 0<j) (jd : j<d) :
    bit x j=(j:Bit)*(magnitude d x.val:ℕ)+((j*magnitude d x.val/d:ℕ):Bit)+sign x:=by
  have base (y : ZMod d) : bit y j=(j:Bit)*y.val+((j*y.val/d:ℕ):Bit):=by
    have e:=congrArg (Nat.cast : ℕ→Bit) (Nat.mod_add_div (j*y.val) d)
    simp only [Nat.cast_add,Nat.cast_mul,PrimeFactors.OddPrimePrefixRecovery.odd_cast odd,one_mul] at e
    have vals : j*y.val%d=((j:ZMod d)*y).val:=by rw [←ZMod.val_natCast,Nat.cast_mul,ZMod.natCast_zmod_val]
    rw [vals] at e
    change bit y j+((j*y.val/d:ℕ):Bit)=_ at e
    linear_combination e - CharTwo.add_self_eq_zero ((j*y.val/d:ℕ):Bit)
  haveI : NeZero x:=⟨xn⟩
  have neg:=ZMod.val_neg_of_ne_zero x
  by_cases side : x.val≤d-x.val
  · simpa [sign,magnitude,side] using base x
  · have opposite:=PrimeFactors.OddPrefixTernarySeparation.negative odd xn jp jd
    rw [base (-x),neg] at opposite
    rw [sign,if_neg side,magnitude,min_eq_right (by omega)]
    linear_combination -opposite - CharTwo.add_self_eq_zero (1:Bit)

abbrev U (d : ℕ) := (ZMod d)ˣ
def slopes {d : ℕ} (a b c e : U d) := active d a.val.val b.val.val c.val.val e.val.val
private noncomputable def parity {d : ℕ} (a b c e : U d) : Bit :=
  ((slopes a b c e).map (fun n : ℕ=>(n:Bit))).sum
private noncomputable def orientation {d : ℕ} (a b c e : U d) : Bit :=
  sign a.val+sign b.val+sign c.val+sign e.val
private noncomputable def jumps (d j : ℕ) (xs : List ℕ) : Bit :=
  (xs.map (fun x=>((j*x/d:ℕ):Bit))).sum

/-- A normalized reading comparison at a natural site. -/
def Agrees {d : ℕ} (a b c e : U d) (j : ℕ) :=
  column a (j:ZMod d)+column b (j:ZMod d)=column c (j:ZMod d)+column e (j:ZMod d)

private theorem formula {d : ℕ} [prime : Fact d.Prime] (odd : Odd d) (a b c e : U d)
    {j : ℕ} (jp : 0<j) (jd : j<d) :
    Agrees a b c e j ↔ (j:Bit)*parity a b c e+orientation a b c e+jumps d j (slopes a b c e)=0:=by
  have sum (f : ℕ→Bit) : ((slopes a b c e).map f).sum=
      f (magnitude d a.val.val)+f (magnitude d b.val.val)+f (magnitude d c.val.val)+f (magnitude d e.val.val):=by
    rw [slopes,active,summed]; simp [entries,add_assoc]
  rw [Agrees,←sub_eq_zero,CharTwo.sub_eq_add,parity,jumps,sum,sum,orientation]
  change ((bit a.val j+bit b.val j)+(bit c.val j+bit e.val j)=0) ↔ _
  rw [single odd a.ne_zero jp jd,single odd b.ne_zero jp jd,single odd c.ne_zero jp jd,single odd e.ne_zero jp jd]
  ring_nf

private theorem small_mag {d : ℕ} [Fact d.Prime] (odd : Odd d) {a b c e : U d}
    {x : ℕ} (h : x∈slopes a b c e) : 0<x ∧ 2*x<d:=by
  have orig:=subset _ h
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at orig
  rcases orig with rfl|rfl|rfl|rfl <;> exact mag odd (Units.ne_zero _)

private theorem jumps_zero {d j : ℕ} {xs : List ℕ} (small : ∀x∈xs,j*x<d) :
    jumps d j xs=0 := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    simp only [List.forall_mem_cons] at small
    change ((j*x/d:ℕ):Bit)+jumps d j xs=0
    rw [Nat.div_eq_of_lt small.1,ih small.2,Nat.cast_zero,zero_add]

private theorem baseline {d : ℕ} [prime : Fact d.Prime] (odd : Odd d) (sp : 2<d)
    {a b c e : U d} (one : Agrees a b c e 1) (two : Agrees a b c e 2) :
    orientation a b c e=0 ∧ parity a b c e=0:=by
  have l:=(formula odd a b c e (by decide : 0<1) (by omega)).mp one
  have h:=(formula odd a b c e (by decide : 0<2) sp).mp two
  have j1 : jumps d 1 (slopes a b c e)=0:=jumps_zero fun _ hx=>by have:=small_mag odd hx; omega
  have j2 : jumps d 2 (slopes a b c e)=0:=jumps_zero fun _ hx=>(small_mag odd hx).2
  rw [j2,show ((2:ℕ):Bit)=0 by decide,zero_mul,zero_add,add_zero] at h
  rw [j1,h,Nat.cast_one,one_mul,add_zero,add_zero] at l
  exact ⟨h,l⟩

private theorem test {d : ℕ} [Fact d.Prime] (odd : Odd d) (sp : 2<d)
    {a b c e : U d} (one : Agrees a b c e 1) (two : Agrees a b c e 2)
    {j : ℕ} (jp : 0<j) (jd : j<d) :
    Agrees a b c e j ↔ jumps d j (slopes a b c e)=0 := by
  obtain ⟨o,p⟩:=baseline odd sp one two
  simpa only [o,p,mul_zero,zero_add] using formula odd a b c e jp jd

private theorem large_max {d : ℕ} [Fact d.Prime] (odd : Odd d) (sp : 2<d)
    {a b c e : U d} (one : Agrees a b c e 1) (two : Agrees a b c e 2) (ne : slopes a b c e≠[]) :
    3≤highest (slopes a b c e) := by
  let xs:=slopes a b c e
  have nd : xs.Nodup:=nodup _
  have parity' : (xs.map (fun x : ℕ=>(x:Bit))).sum=0:=(baseline odd sp one two).2
  have even : (xs.map (fun _=> (1:Bit))).sum=0:=by
    change ((support (entries _ _ _ _ _)).map _).sum=0
    rw [summed]; change (1:Bit)+(1+(1+(1+0)))=0; decide
  apply Nat.le_of_not_gt
  intro h
  have options {x : ℕ} (hit : x∈xs) : x=1 ∨ x=2:=by
    have low:=(small_mag odd hit).1
    have hi:=member_le hit
    change x≤highest (slopes a b c e) at hi
    omega
  cases hx : xs with
  | nil=>exact ne hx
  | cons x ys=>
    rw [hx] at nd parity' even options
    cases ys with
    | nil=>simp at even
    | cons y ys=>
      have xopt:=options (List.mem_cons_self ..)
      have yopt:=options (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      obtain ⟨xnot,ynd⟩:=List.nodup_cons.mp nd
      obtain ⟨ynot,_⟩:=List.nodup_cons.mp ynd
      cases ys with
      | nil=>
        simp only [List.mem_cons,List.not_mem_nil,or_false] at xnot
        rcases xopt with rfl|rfl <;> rcases yopt with rfl|rfl <;> norm_num at parity' xnot
        all_goals exact (by decide : (3:Bit)≠0) parity'
      | cons z zs=>
        have zopt:=options (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        simp only [List.mem_cons,not_or] at xnot ynot
        omega

/-- After the first two comparisons agree, a unique unmatched magnitude
wrapping exactly once makes the words differ at that site. -/
theorem one_wrap {d : ℕ} [Fact d.Prime] (odd : Odd d) (sp : 2<d)
    {a b c e : U d} (one : Agrees a b c e 1) (two : Agrees a b c e 2)
    {m j : ℕ} (hm : m∈slopes a b c e) (jpos : 0<j) (jd : j<d)
    (wrap : d≤j*m ∧ j*m<2*d)
    (rest : ∀x∈(slopes a b c e).erase m,j*x<d) :
    ¬Agrees a b c e j := by
  have w : j*m/d=1:=Nat.div_eq_of_lt_le (by simpa using wrap.1) (by omega)
  have no:=jumps_zero rest
  have perm:=((List.perm_cons_erase hm).map (fun x=>((j*x/d:ℕ):Bit))).sum_eq
  change jumps d j (slopes a b c e)=((j*m/d:ℕ):Bit)+jumps d j ((slopes a b c e).erase m) at perm
  rw [w,no,Nat.cast_one,add_zero] at perm
  intro same
  exact one_ne_zero (perm.symm.trans ((test odd sp one two jpos jd).mp same))

/-- The ceiling of d/M, chosen from the two candidates, separates them
when its product with their second-largest unmatched magnitude is below d. -/
theorem gap {d : ℕ} [prime : Fact d.Prime] (odd : Odd d) (sp : 2<d)
    {a b c e : U d} (one : Agrees a b c e 1) (two : Agrees a b c e 2)
    (nonempty : slopes a b c e≠[]) :
    let xs:=slopes a b c e
    let m:=highest xs
    let j:=site d m
    j*highest (xs.erase m)<d → (j≤ThirdGridFlatProfiles.cutoff d ∧ ¬Agrees a b c e j) := by
  let xs:=slopes a b c e
  let m:=highest xs
  let j:=site d m
  have hm : m∈xs:=highest_mem nonempty
  have mp:=large_max odd sp one two nonempty
  change 3≤m at mp
  have bound:=site_bounds prime.out.pos (by omega : 0<m)
  change d≤j*m ∧ j*m<d+m at bound
  have third : j≤ThirdGridFlatProfiles.cutoff d:=by
    have div : (d-1)/m≤(d-1)/3:=Nat.div_le_div_left mp (by decide)
    dsimp [j,site,ThirdGridFlatProfiles.cutoff]
    omega
  have md : 2*m<d:=(small_mag odd hm).2
  change j*highest (xs.erase m)<d → j≤ThirdGridFlatProfiles.cutoff d ∧ ¬Agrees a b c e j
  intro h; refine ⟨third,?_⟩
  have jsmall : j<d:=third.trans_lt (by dsimp [ThirdGridFlatProfiles.cutoff]; omega)
  have high : j*m<2*d:=bound.2.trans_le (by omega)
  apply one_wrap (j:=j) (m:=m) odd sp one two hm (Nat.succ_pos _) jsmall ⟨bound.1,high⟩
  exact fun x hx=>(Nat.mul_le_mul_left j (member_le hx)).trans_lt h

private theorem next_smaller {d : ℕ} (a b c e : U d)
    (mp : 0<highest (slopes a b c e)) :
    let xs:=slopes a b c e
    highest (xs.erase (highest xs))<highest xs := by
  let xs:=slopes a b c e
  let m:=highest xs
  change highest (xs.erase m)<m
  by_cases empty : xs.erase m=[]
  · simpa only [empty,highest] using mp
  · have other:=highest_mem empty
    have nd : xs.Nodup:=nodup _
    obtain ⟨ne,inside⟩:=nd.mem_erase_iff.mp other
    exact lt_of_le_of_ne (member_le inside) ne

private theorem sqrt_gap {d m n : ℕ} (dp : 0<d) (mp : 0<m) (small : m^2≤d) (lt : n<m) :
    site d m*n<d:=by
  obtain ⟨reach,over⟩:=site_bounds dp mp
  have le : m≤site d m:=by
    exact Nat.le_of_mul_le_mul_right (by simpa only [pow_two] using small.trans reach) mp
  have mul := Nat.mul_le_mul_left (site d m) (Nat.succ_le_of_lt lt)
  rw [Nat.mul_succ] at mul
  omega

/-- Exact cutoff characterization within the square-root box. The size
condition need only hold for unmatched magnitudes; canceled entries can be
arbitrarily large. -/
theorem reciprocal_iff {d H : ℕ} [prime : Fact d.Prime] (odd : Odd d) (sp : 2<d)
    (hp : 0<H) (enough : 2≤d/H) {a b c e : U d}
    (box : (highest (slopes a b c e))^2≤d) :
    (∀j : ℕ, 0<j → j≤d/H → Agrees a b c e j) ↔
      Agrees a b c e 1 ∧ Agrees a b c e 2 ∧ highest (slopes a b c e)≤H := by
  let xs:=slopes a b c e
  let m:=highest xs
  constructor
  · intro read
    have one:=read 1 (by decide) (by omega)
    have two:=read 2 (by decide) enough
    refine ⟨one,two,?_⟩
    change m≤H
    apply Nat.le_of_not_gt
    intro greater
    have mp : 0<m:=hp.trans greater
    have ne : xs≠[]:=by
      intro empty
      have z : m=0:=by simp [m,highest,empty]
      omega
    let j:=site d m
    have worst : j*highest (xs.erase m)<d:=
      sqrt_gap prime.out.pos mp box (next_smaller a b c e mp)
    have cap : j*H<d:=sqrt_gap prime.out.pos mp box greater
    exact ((gap odd sp one two ne worst).2) (read j (Nat.succ_pos _) ((Nat.le_div_iff_mul_le hp).mpr cap.le))
  · rintro ⟨one,two,cap⟩ j jp jcap
    by_cases edge : j=d
    · simp [Agrees,column,edge]
    have jd : j<d:=lt_of_le_of_ne (jcap.trans (Nat.div_le_self ..)) edge
    apply (test odd sp one two jp jd).mpr
    apply jumps_zero
    intro x hx
    have xm:=member_le hx
    have small : j*x≤d:=(Nat.mul_le_mul_left j (xm.trans cap)).trans ((Nat.le_div_iff_mul_le hp).mp jcap)
    have xdata:=small_mag odd hx
    apply lt_of_le_of_ne small
    intro eq
    rcases prime.out.dvd_mul.mp (show d∣j*x by rw [eq]) with dj|dx
    · exact Nat.not_dvd_of_pos_of_lt jp jd dj
    · exact Nat.not_dvd_of_pos_of_lt xdata.1 (by omega) dx

private theorem empty_identifies {d : ℕ} [prime : Fact d.Prime] (odd : Odd d) (sp : 2<d)
    {a b c e : U d} (prod : a*b=c*e) (one : Agrees a b c e 1) (two : Agrees a b c e 2)
    (empty : slopes a b c e=[]) : Equivalent a b c e := by
  apply OddPrimePrefixRecovery.units odd a b c e prod
  intro j
  by_cases zero : j=0
  · simp [zero,column]
  have jp:=Nat.pos_of_ne_zero ((ZMod.val_eq_zero j).not.mpr zero)
  have read:=(test odd sp one two jp j.val_lt).mpr (by simp [empty,jumps])
  simpa only [Agrees,ZMod.natCast_zmod_val] using read

/-- All product-matched pairs in the folded square-root box are identified
by the ceiling-third word. The hypothesis only charges magnitudes that have
not canceled between the proposed pairs. -/
theorem identify {d : ℕ} [prime : Fact d.Prime] (odd : Odd d) (sp : 3<d)
    {a b c e : U d} (prod : a*b=c*e) (box : highest (slopes a b c e)^2≤d)
    (read : ∀j : ℕ, 0<j → j≤ThirdGridFlatProfiles.cutoff d → Agrees a b c e j) :
    Equivalent a b c e := by
  have twoSites : 2≤ThirdGridFlatProfiles.cutoff d:=by dsimp [ThirdGridFlatProfiles.cutoff]; omega
  have one:=read 1 (by decide) (by omega)
  have two:=read 2 (by decide) twoSites
  by_cases empty : slopes a b c e=[]
  · exact empty_identifies odd (by omega) prod one two empty
  · have mp:=large_max odd (by omega) one two empty
    have pos : 0<highest (slopes a b c e):=by omega
    obtain ⟨le,no⟩:=gap odd (by omega) one two empty
      (sqrt_gap prime.out.pos pos box (next_smaller a b c e pos))
    exact (no (read _ (Nat.succ_pos _) le)).elim

/-- The factor-dependent observation from two known least residues. -/
def raw (d a b j : ℕ) := ((j*a%d)+(j*b%d))%2

/-- Pick one separating site using only the two proposed rows. The gap check
can succeed outside the square-root box. An empty answer is inconclusive
there. Inputs are ordinary least nonzero residues. -/
def choose (d a b c e : ℕ) : Option ℕ :=
  if raw d a b 1≠raw d c e 1 then some 1
  else if raw d a b 2≠raw d c e 2 then some 2
  else
    let xs:=active d a b c e
    let m:=highest xs
    if m=0 then none
    else
      let j:=site d m
      if j*highest (remove m xs)<d then some j else none

private theorem raw_iff {d : ℕ} [NeZero d] (a b c e : U d) (j : ℕ) :
    raw d a.val.val b.val.val j=raw d c.val.val e.val.val j ↔ Agrees a b c e j:=by
  have col (u : U d) : column u (j:ZMod d)=((j*u.val.val%d:ℕ):Bit):=by
    simp only [column,← ZMod.val_natCast]
    rw [Nat.cast_mul,ZMod.natCast_zmod_val]
  rw [Agrees,col,col,col,col,←Nat.cast_add,←Nat.cast_add]
  exact (ZMod.natCast_eq_natCast_iff ..).symm

private theorem before {d : ℕ} [prime : Fact d.Prime] (odd : Odd d) (sp : 2<d)
    {a b c e : U d} (one : Agrees a b c e 1) (two : Agrees a b c e 2)
    {k : ℕ} (kp : 0<k) (early : k<site d (highest (slopes a b c e))) :
    Agrees a b c e k := by
  let m:=highest (slopes a b c e)
  by_cases zero : m=0
  · have ko : k<1:=by simpa only [site,show highest (slopes a b c e)=0 from zero,Nat.div_zero] using early
    omega
  have mp:=Nat.pos_of_ne_zero zero
  have kbd : k≤(d-1)/m:=Nat.le_of_lt_succ early
  have lim : k*m≤d-1:=(Nat.le_div_iff_mul_le mp).mp kbd
  have kd : k<d:=by
    have low:=(Nat.mul_le_mul_left k (show 1≤m from mp))
    have dp:=prime.out.pos
    omega
  apply (test odd sp one two kp kd).mpr
  exact jumps_zero fun x hx=>((Nat.mul_le_mul_left k (member_le hx)).trans lim).trans_lt (by have:=prime.out.pos; omega)

/-- A returned site always separates the known candidates and belongs to the
ceiling-third prefix. In the box, an empty result certifies equivalence. -/
theorem choose_spec {d : ℕ} [prime : Fact d.Prime] (odd : Odd d) (sp : 3<d)
    (a b c e : U d) (prod : a*b=c*e) :
    match choose d a.val.val b.val.val c.val.val e.val.val with
    | some j => 0<j ∧ j≤ThirdGridFlatProfiles.cutoff d ∧ (∀k, 0<k → k<j → Agrees a b c e k) ∧ ¬Agrees a b c e j
    | none => highest (slopes a b c e)^2≤d → Equivalent a b c e := by
  have twoSites : 2≤ThirdGridFlatProfiles.cutoff d:=by dsimp [ThirdGridFlatProfiles.cutoff]; omega
  unfold choose
  by_cases f : raw d a.val.val b.val.val 1≠raw d c.val.val e.val.val 1
  · rw [if_pos f]
    exact ⟨by decide,by omega,fun _ hp hl=>by omega,fun h=>f ((raw_iff a b c e 1).mpr h)⟩
  rw [if_neg f]
  have one:=(raw_iff a b c e 1).mp (not_not.mp f)
  by_cases g : raw d a.val.val b.val.val 2≠raw d c.val.val e.val.val 2
  · rw [if_pos g]
    exact ⟨by decide,twoSites,fun k kp kl=>by rwa [show k=1 by omega],fun h=>g ((raw_iff a b c e 2).mpr h)⟩
  rw [if_neg g]
  have two:=(raw_iff a b c e 2).mp (not_not.mp g)
  dsimp only
  rw [remove_eq]
  let xs:=slopes a b c e
  let m:=highest xs
  let j:=site d m
  let valid : Option ℕ→Prop := fun
    | some i => 0 < i ∧ i ≤ ThirdGridFlatProfiles.cutoff d ∧ (∀ k, 0 < k → k < i → Agrees a b c e k) ∧ ¬ Agrees a b c e i
    | none => m^2 ≤ d → Equivalent a b c e
  change valid (if m=0 then none else if j*highest (xs.erase m)<d then some j else none)
  by_cases zero : m=0
  · rw [if_pos zero]
    intro _
    apply empty_identifies odd (by omega) prod one two
    by_contra ne
    have mp:=large_max odd (by omega) one two ne
    change 3≤m at mp
    omega
  rw [if_neg zero]
  have pos : 0<m:=Nat.pos_of_ne_zero zero
  have ne : xs≠[]:=fun e=>by simp [m,e,highest] at pos
  by_cases good : j*highest (xs.erase m)<d
  · rw [if_pos good]
    obtain ⟨le,no⟩:=gap odd (by omega) one two ne good
    exact ⟨Nat.succ_pos _,le,fun _ kp kl=>before odd (by omega) one two kp kl,no⟩
  · rw [if_neg good]
    intro box
    exact (good (sqrt_gap prime.out.pos pos box (next_smaller a b c e pos))).elim

/-- A control inside the box and another using only the active gap. -/
theorem examples : choose 101 1 10 2 5=some 11 ∧ choose 101 1 1 7 29=some 4 ∧
    1*1%101=7*29%101 ∧ 29^2>101 := by decide +kernel

end PrimeFactors.OddPrefixFirstWrap
