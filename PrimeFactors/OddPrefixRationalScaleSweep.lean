import PrimeFactors.OddPrefixRationalScaleSearch

/-! # A linear number of candidate scales from overlapping short-remainder intervals -/

namespace PrimeFactors.OddPrefixRationalScaleSweep

open Finset OddPrefixRationalWrap OddPrefixRationalScaleSearch OddPrefixFirstWrap OddPrefixShiftKernel
open private PrimeFactors.OddPrefixRationalScaleSearch.canonical_when_small from PrimeFactors.OddPrefixRationalScaleSearch
open private PrimeFactors.OddPrefixRationalWrap.restore from PrimeFactors.OddPrefixRationalWrap

/-- Least unsigned remainder of vx modulo the grid width. -/
def remainder (d x v : ℕ) := magnitude d (v*x%d)

structure Interval where
  den : ℕ
  last : ℕ

/-- Bad or nonprimitive rows get the empty positive interval. -/
def interval (d x v : ℕ) : Interval :=
  let u:=remainder d x v
  ⟨v,if 0<v ∧ 0<u ∧ u.Coprime v then (d-1)/(2*u) else 0⟩

def Active (d x z v : ℕ) : Prop :=
  0<v ∧ v≤z ∧ 0<remainder d x v ∧ (remainder d x v).Coprime v ∧ 2*z*remainder d x v<d

theorem interval_spec {d x v z : ℕ} (dp : 0<d) (zp : 0<z) :
    v≤z ∧ z≤(interval d x v).last ↔ Active d x z v := by
  let u:=remainder d x v
  change v≤z ∧ z≤(if 0<v ∧ 0<u ∧ u.Coprime v then (d-1)/(2*u) else 0) ↔
    0<v ∧ v≤z ∧ 0<u ∧ u.Coprime v ∧ 2*z*u<d
  by_cases good : 0<v ∧ 0<u ∧ u.Coprime v
  · rw [if_pos good,Nat.le_div_iff_mul_le (by have:=good.2.1; omega)]
    have shape : z*(2*u)=2*z*u := by ring
    omega
  · rw [if_neg good]; simp only [Nat.le_zero,zp.ne',and_false,false_iff]; tauto

private theorem residue_sign {d x v : ℕ} [NeZero d] :
    ((remainder d x v:ℕ):ZMod d)=(v:ZMod d)*x ∨
      ((remainder d x v:ℕ):ZMod d)= -((v:ZMod d)*x) := by
  let m:=v*x%d
  have eq : (m:ZMod d)=(v:ZMod d)*x := by simp [m]
  change ((min m (d-m):ℕ):ZMod d)=_ ∨ _
  by_cases low : m≤d-m
  · exact Or.inl (by rw [min_eq_left low,eq])
  · right
    change ((min m (d-m):ℕ):ZMod d)= -((v:ZMod d)*x)
    rw [min_eq_right (by omega),Nat.cast_sub (Nat.mod_lt _ (NeZero.pos d)).le,ZMod.natCast_self,zero_sub,eq]

/-- At one ending, two reduced, short unsigned remainder intervals cannot
overlap unless the denominators are equal. -/
theorem disjoint {d x z v w : ℕ} [NeZero d] (a : Active d x z v) (b : Active d x z w) : v=w := by
  let u:=remainder d x v
  let n:=remainder d x w
  obtain ⟨_,vz,_,uv,first⟩:=a
  obtain ⟨_,wz,_,nw,second⟩:=b
  have low : u*w+n*v<d := by
    have hu:=Nat.mul_le_mul_left u wz
    have hn:=Nat.mul_le_mul_left n vz
    change 2*z*u<d at first; change 2*z*n<d at second
    nlinarith only [first,second,hu,hn]
  have congr : ((u*w:ℕ):ZMod d)=((n*v:ℕ):ZMod d) ∨
      ((u*w:ℕ):ZMod d)= -((n*v:ℕ):ZMod d) := by
    obtain av|av:=residue_sign (d:=d) (x:=x) (v:=v) <;>
      obtain bv|bv:=residue_sign (d:=d) (x:=x) (v:=w)
    all_goals dsimp [u,n]; push_cast; rw [av,bv]
    exacts [Or.inl (by ring),Or.inr (by ring),Or.inr (by ring),Or.inl (by ring)]
  have same : u*w=n*v := by
    rcases congr with eq|neg
    · exact ((ZMod.natCast_eq_natCast_iff ..).mp eq).eq_of_lt_of_lt (by omega) (by omega)
    · have mod : ((u*w+n*v:ℕ):ZMod d)=0 := by rw [Nat.cast_add,neg,neg_add_cancel]
      have z':=Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp mod) low
      omega
  apply Nat.dvd_antisymm
  · exact uv.symm.dvd_of_dvd_mul_left (show v∣u*w from same ▸ dvd_mul_left ..)
  · exact nw.symm.dvd_of_dvd_mul_left (show w∣n*v from same.symm ▸ dvd_mul_left ..)

private theorem active_fit {d s z : ℕ} [prime : Fact d.Prime] {x : U d} {f : Fraction}
    (info : Fits s x f) (lo : f.den≤z) (zs : z≤s) (sz : 2*s*f.num<d) :
    Active d x.val.val z f.den := by
  have vd : f.den≤s := lo.trans zs
  have self : Fits f.den x f:=⟨info.positive,dvd_refl _,info.reduced,info.lift⟩
  have exactLabel:=PrimeFactors.OddPrefixRationalScaleSearch.canonical_when_small info.positive self
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 vd)).trans_lt sz)
  have fval:=PrimeFactors.OddPrefixRationalWrap.restore info.positive (folded f.den x)
  change (canonical f.den x).num*(f.den/(canonical f.den x).den)=folded f.den x at fval
  rw [exactLabel,Nat.div_self info.positive,mul_one] at fval
  have rep : remainder d x.val.val f.den=f.num := by
    rw [fval]
    unfold remainder folded
    rw [ZMod.val_mul,ZMod.val_natCast,Nat.mod_mul_mod]
  rw [Active,rep]
  have pos : 0<f.num := by
    obtain ⟨y,h,_⟩:=info.lift
    apply Nat.pos_of_ne_zero
    intro fn
    have den:=info.reduced
    rw [fn,Nat.coprime_zero_left] at den
    exact y.ne_zero (by simpa only [den,fn,Nat.cast_one,one_mul,Nat.cast_zero] using h)
  exact ⟨info.positive,lo,pos,info.reduced,
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 zs)).trans_lt sz⟩

/-- Each prefix list is built once. The geometric comparison of a stored
interval and a positive start uses only its two endpoints. -/
noncomputable def table (d x : ℕ) : List Interval :=
  (List.range (steps d)).map fun i=>interval d x (denominator d x i)

open UpperConvergentDeficit (Row indexed step)

/-- Build B consecutive Euclidean intervals with at most B quotient/remainder
updates, padding with the final record after termination. -/
def buildRows (d x : ℕ) : ℕ → ℕ → ℕ → Row → Row → List Interval
  | 0,_,_,_,_ => []
  | n+1,u,v,a,b => if v=0 then
      List.replicate (n+1) (interval d x (mkRat (Int.ofNat b.a) b.b).den)
    else
      let c:=step a b (u/v)
      interval d x (mkRat (Int.ofNat c.a) c.b).den :: buildRows d x n v (u%v) b c

private theorem built_eq (d x n u v : ℕ) (a b : Row) :
    buildRows d x n u v a b=(List.range n).map (fun i=>
      let c:=indexed i u v a b
      interval d x (mkRat (Int.ofNat c.a) c.b).den) := by
  induction n generalizing u v a b with
  | zero=>rfl
  | succ n ih=>
    rw [buildRows,List.range_succ_eq_map,List.map_cons,List.map_map]
    by_cases zero : v=0
    · subst v
      have stable (i : ℕ) : indexed i u 0 a b=b := by cases i <;> simp [indexed]
      simp [stable,Function.comp_def,List.replicate_succ]
    · simp [zero,indexed,ih,Function.comp_def]

/-- Native one-pass implementation of the mathematical table. -/
def prepare (d x : ℕ) := buildRows d x (steps d) x d ⟨0,1⟩ ⟨1,0⟩

theorem prepare_eq (d x : ℕ) : prepare d x=table d x := built_eq ..

/-- Euclidean updates and interval constructions in buildRows. A final
padding block evaluates its interval once and replicates the stored record. -/
def buildCost : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0,_,_ => (0,0)
  | n+1,u,v => if v=0 then (0,1) else
      let tail:=buildCost n v (u%v)
      (tail.1+1,tail.2+1)

theorem build_cost_le (n u v : ℕ) :
    (buildCost n u v).1≤n ∧ (buildCost n u v).2≤n := by
  induction n generalizing u v with
  | zero=>simp [buildCost]
  | succ n ih=>
    rw [buildCost]; split
    · simp
    · have h:=ih v (u%v); dsimp; omega

private theorem indexed_size (f : Row→ℕ)
    (linear : ∀a b q,f (step a b q)=f a+q*f b) {d u v : ℕ} {a b : Row}
    (initial : f b≤d) (crossBound : f a*v+f b*u≤d) (i : ℕ) : f (indexed i u v a b)≤d := by
  induction i generalizing u v a b with
  | zero=>
    rw [indexed]; split_ifs with zero
    · exact initial
    · have vp:=Nat.pos_of_ne_zero zero
      have divmod:=congrArg (fun q : ℕ=>f b*q) (Nat.mod_add_div u v)
      have next : (f a+(u/v)*f b)*v+f b*(u%v)≤d := by dsimp at divmod; nlinarith only [crossBound,divmod]
      rw [linear]
      exact (Nat.le_mul_of_pos_right _ vp).trans (next.trans' (Nat.le_add_right ..))
  | succ i ih=>
    rw [indexed]; split_ifs with zero
    · exact initial
    · have vp:=Nat.pos_of_ne_zero zero
      have divmod:=congrArg (fun q : ℕ=>f b*q) (Nat.mod_add_div u v)
      have next : f (step a b (u/v))*v+f b*(u%v)≤d := by
        dsimp at divmod; rw [linear]; nlinarith only [crossBound,divmod]
      exact ih ((Nat.le_mul_of_pos_right _ vp).trans (next.trans' (Nat.le_add_right ..)))
        ((Nat.add_comm ..) ▸ next)

/-- The Euclidean numerator and denominator fields never exceed the grid
width, even at padded indices. -/
theorem row_size {d x : ℕ} (dp : 0<d) (xp : x≤d) (i : ℕ) :
    let r:=indexed i x d ⟨0,1⟩ ⟨1,0⟩
    r.a≤d ∧ r.b≤d := by
  refine ⟨indexed_size Row.a (fun _ _ _=>rfl) (by exact dp) (by simpa using xp) i,
    indexed_size Row.b (fun _ _ _=>rfl) (by simp) (by simp) i⟩

theorem denominator_size {d x : ℕ} (dp : 0<d) (xp : x≤d) (i : ℕ) : denominator d x i≤d := by
  let r:=indexed i x d ⟨0,1⟩ ⟨1,0⟩
  change (mkRat (Int.ofNat r.a) r.b).den≤d
  have bound : r.b≤d := (row_size dp xp i).2
  rcases Nat.eq_zero_or_pos r.b with z|positive
  · rw [z]; exact dp
  · apply (Nat.le_of_dvd positive _).trans bound
    rw [Rat.mkRat_eq_divInt]
    exact_mod_cast (Rat.den_dvd (Int.ofNat r.a) (r.b:ℤ))

/-- Return a covering denominator and the exact number of interval records
visited. Zero denotes a missed list. -/
def lookup (z : ℕ) : List Interval → ℕ × ℕ
  | [] => (0,0)
  | h::t => if h.den≤z ∧ z≤h.last then (h.den,1) else
      let next:=lookup z t
      (next.1,next.2+1)

theorem lookup_cost (z : ℕ) (rows : List Interval) : (lookup z rows).2≤rows.length := by
  induction rows with
  | nil=>simp [lookup]
  | cons h t ih=>simp only [lookup,List.length_cons]; split <;> simp_all

private theorem lookup_value {z v : ℕ} {rows : List Interval}
    (hasRow : ∃h∈rows,h.den≤z ∧ z≤h.last)
    (onlyRow : ∀h∈rows,h.den≤z → z≤h.last → h.den=v) : (lookup z rows).1=v := by
  induction rows with
  | nil=>simp at hasRow
  | cons h t ih=>
    rw [lookup]
    split_ifs with hit
    · exact onlyRow h (by simp) hit.1 hit.2
    · apply ih
      · obtain ⟨a,ha,lo,hi⟩:=hasRow
        exact ⟨a,(List.mem_cons.mp ha).resolve_left (fun eq=>hit (eq ▸ ⟨lo,hi⟩)),lo,hi⟩
      · exact fun a ha=>onlyRow a (List.mem_cons_of_mem _ ha)

private theorem recover {d x z v : ℕ} [NeZero d] (active : Active d x z v)
    (index : ∃i : Fin (steps d),denominator d x i=v) :
    (lookup z (table d x)).1=v := by
  have zp := active.1.trans_le active.2.1
  obtain ⟨i,hi⟩:=index
  apply lookup_value
  · have mem : interval d x v∈table d x := by
      apply List.mem_map.mpr; exact ⟨i,List.mem_range.mpr i.isLt,hi ▸ rfl⟩
    exact ⟨_,mem,(interval_spec (NeZero.pos d) zp).mpr active⟩
  · intro h mem lo limit
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp mem
    exact disjoint ((interval_spec (NeZero.pos d) zp).mp ⟨lo,limit⟩) active

/-- Three binary LCMs combine the four independently stored lookups. -/
def candidateFour (a b c e : List Interval) (z : ℕ) :=
  lcmValues (lookup z a).1 (lookup z b).1 (lookup z c).1 (lookup z e).1

noncomputable def candidate (tables : Fin 4 → List Interval) (z : ℕ) : ℕ :=
  lcm4 fun k=>(lookup z (tables k)).1

theorem candidate_eq (tables : Fin 4 → List Interval) (z : ℕ) :
    candidate tables z=candidateFour (tables 0) (tables 1) (tables 2) (tables 3) z := rfl

/-- Each possible start is specified by one of the four endings and one
of its convergent indices. -/
theorem start_count (d : ℕ) : Fintype.card (Fin 4 × Fin (steps d))=4*steps d := by simp

/-- Scanning the cached tables at one candidate start visits at most 4B
interval records, counting duplicate records and empty intervals. -/
theorem per_start_cost (d : ℕ) (xs : Fin 4 → ℕ) (z : ℕ) :
    (∑k,(lookup z (table d (xs k))).2)≤4*steps d := by
  calc _ ≤ ∑_ : Fin 4,steps d := by
             apply sum_le_sum; intro i _; simpa [table] using lookup_cost z (table d (xs i))
       _ = _ := by simp

/-- All 4B starts together cost at most 16B² interval visits after table
construction. Reading the start from its stored denominator is sufficient. -/
theorem all_starts_cost (d : ℕ) (xs : Fin 4→ℕ) :
    (∑p : Fin 4 × Fin (steps d), ∑k,(lookup (denominator d (xs p.1) p.2) (table d (xs k))).2)
      ≤ (4*steps d)^2 := by
  calc _ ≤ ∑_ : Fin 4 × Fin (steps d),4*steps d := sum_le_sum fun p _=>per_start_cost d xs _
       _ = _ := by simp [pow_two]

private theorem picked_le (z : ℕ) (rows : List Interval) : (lookup z rows).1≤z := by
  induction rows with
  | nil=>simp [lookup]
  | cons h t ih=>simp only [lookup]; split <;> simp_all

/-- All four returned denominators are at most the starting denominator;
the three binary LCMs therefore have outputs at most its fourth power. -/
theorem scale_bound (a b c e : List Interval) (z : ℕ) : candidateFour a b c e z≤z^4 := by
  have ab:=picked_le z a
  have bb:=picked_le z b
  have cb:=picked_le z c
  have eb:=picked_le z e
  have lcm_le (x y : ℕ) : x.lcm y ≤ x*y := by
    rcases Nat.eq_zero_or_pos x with rfl|xp
    · simp
    rcases Nat.eq_zero_or_pos y with rfl|yp
    · simp
    exact Nat.le_of_dvd (Nat.mul_pos xp yp) (Nat.lcm_dvd_mul x y)
  have two := (lcm_le (lookup z c).1 (lookup z e).1).trans (Nat.mul_le_mul cb eb)
  have three := (lcm_le (lookup z b).1 _).trans (Nat.mul_le_mul bb two)
  have four := (lcm_le (lookup z a).1 _).trans (Nat.mul_le_mul ab three)
  exact four.trans_eq (by ring)

/-- With d below 2^bits, a reduced Euclidean gcd on positive modulus up to
d^4 uses at most 8bits+1 levels, after reducing its other input modulo m. -/
theorem gcd_levels {d bits m : ℕ} (width : d<2^bits) (mp : 0<m) (bound : m≤d^4) (a : ℕ) :
    ReciprocalFloorMoments.euclidLevels m (a%m)≤8*bits+1 := by
  have limit : m<2^(bits*4) := by
    rw [pow_mul]; exact bound.trans_lt (Nat.pow_lt_pow_left width (by decide))
  have h:=ReciprocalFloorMoments.euclidLevels_bits (bits*4) limit (Nat.mod_lt a mp)
  omega

/-- Native traversal of all starts, keeping the prepared lists as shared
arguments. Rejected starts may return zero or fail the final width test. -/
def scan (a b c e : List Interval) : List Interval → List ℕ
  | []=>[]
  | h::t=>candidateFour a b c e h.den :: scan a b c e t

/-- Complete list before the original candidate-specific width test. -/
def candidates (d a b c e : ℕ) : List ℕ :=
  let A:=prepare d a
  let B:=prepare d b
  let C:=prepare d c
  let E:=prepare d e
  scan A B C E (A++B++C++E)

private theorem scanned_length (a b c e rows : List Interval) : (scan a b c e rows).length=rows.length := by
  induction rows <;> simp_all [scan]

theorem candidates_length (d a b c e : ℕ) : (candidates d a b c e).length=4*steps d := by
  simp [candidates,scanned_length,prepare_eq,table]; omega

private theorem scanned_mem (a b c e rows : List Interval) (h : Interval) (mem : h∈rows) :
    candidateFour a b c e h.den ∈ scan a b c e rows := by
  induction rows with
  | nil=>simp at mem
  | cons x t ih=>
    rcases List.mem_cons.mp mem with rfl|inside
    · simp [scan]
    · exact List.mem_cons_of_mem _ (ih inside)

/-- A single member of the union of four denominator menus suffices to
recover a scale dividing any successful scale, preserving all four labels. -/
theorem complete {d s : ℕ} [prime : Fact d.Prime] (sp : 0<s) (cop : s.Coprime d)
    (xs : Fin 4→U d) (small : ∀ i,2*s*(canonical s (xs i)).num<d) :
    ∃ (k : Fin 4) (q : Fin (steps d)),
      let z:=denominator d (xs k).val.val q
      let t:=candidate (fun i=>table d (xs i).val.val) z
      0<t ∧ t∣s ∧ ∀ i,canonical t (xs i)=canonical s (xs i) := by
  let f i:=canonical s (xs i)
  have fits (i) : Fits s (xs i) (f i):=canonical_fits sp cop _
  obtain ⟨k,_,largest⟩:=exists_max_image univ (fun i=>(f i).den) univ_nonempty
  have bound (i) := Nat.le_of_dvd sp (fits i).divides
  have inds (i) := menu_contains (fits i)
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (bound i))).trans_lt (small i))
  obtain ⟨q,beginning⟩:=inds k
  refine ⟨k,q,?_⟩
  dsimp only; rw [beginning]
  have recov (i : Fin 4) := recover
    (active_fit (fits i) (largest i (mem_univ i)) (bound k) (small i)) (inds i)
  simp only [candidate,recov,lcm4_eq]
  let t:=univ.lcm fun i=>(f i).den
  have dv : t∣s := lcm_dvd fun i _=>(fits i).divides
  have tp:=Nat.pos_of_dvd_of_pos dv sp
  refine ⟨tp,dv,fun i=>?_⟩
  apply PrimeFactors.OddPrefixRationalScaleSearch.canonical_when_small tp
    ⟨(fits i).positive,dvd_lcm (mem_univ i),(fits i).reduced,(fits i).lift⟩
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_of_dvd sp dv))).trans_lt (small i)

/-- The native four-integer entry point contains the least-common-multiple
representative of every successful rational-label comparison. -/
theorem candidates_complete {d s : ℕ} [Fact d.Prime] (sp : 0<s) (cop : s.Coprime d)
    (xs : Fin 4→U d) (small : ∀ i,2*s*(canonical s (xs i)).num<d) :
    ∃ t∈candidates d (xs 0).val.val (xs 1).val.val (xs 2).val.val (xs 3).val.val,
      0<t ∧ t∣s ∧ ∀ i,canonical t (xs i)=canonical s (xs i) := by
  obtain ⟨k,q,ok⟩:=complete sp cop xs small
  let z:=denominator d (xs k).val.val q
  let T (i : Fin 4):=table d (xs i).val.val
  let h:=interval d (xs k).val.val z
  have mk : h∈T k := List.mem_map.mpr ⟨q,List.mem_range.mpr q.isLt,rfl⟩
  have hasRow : h∈T 0++T 1++T 2++T 3 := by
    simp only [List.mem_append]
    fin_cases k <;> tauto
  refine ⟨candidateFour (T 0) (T 1) (T 2) (T 3) z,?_,ok⟩
  unfold candidates
  simp only [prepare_eq]
  exact scanned_mem _ _ _ _ _ h hasRow

/-- Actual cached interval lookups in the million-width control. -/
theorem control :
    buildCost (steps 1000003) 500008 1000003=(6,7) ∧ buildCost (steps 1000003) 666669 1000003=(4,5) ∧
    buildCost (steps 1000003) 666673 1000003=(7,8) ∧ buildCost (steps 1000003) 500002 1000003=(4,5) ∧
    lookup 3 (prepare 1000003 500008)=(2,3) ∧ lookup 3 (prepare 1000003 666669)=(3,3) ∧
    lookup 3 (prepare 1000003 666673)=(3,3) ∧ lookup 3 (prepare 1000003 500002)=(2,3) ∧
    candidateFour (prepare 1000003 500008) (prepare 1000003 666669)
      (prepare 1000003 666673) (prepare 1000003 500002) 3=6 := by
  have lg : Nat.log 2 1000003=19 := Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
  simp only [prepare,steps,lg]
  decide +kernel

end PrimeFactors.OddPrefixRationalScaleSweep
