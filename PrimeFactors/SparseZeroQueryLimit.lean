import PrimeFactors.StratifiedPointQueryLower
import Mathlib.Data.ZMod.Basic

/-! # Individual zero queries on a family of disjoint possible supports -/

namespace PrimeFactors.SparseZeroQueryLimit
open Finset StratifiedPointQueryLower
open scoped Classical

abbrev Rule (A : Type*) := Tree (fun _ : A=>1)

/-- The underlying adaptive point-query tree, with one Boolean flag at each site. -/
noncomputable def answer {A : Type*} (t : Rule A) (holes : A→Bool) : Bool :=
  (t.run (fun x=>if holes x then range 1 else ∅)).1

noncomputable def quiet {A : Type*} : Rule A→List A
  | .leaf _ => []
  | .ask x _ _ no => x::quiet no

noncomputable def silent {A : Type*} : Rule A→Bool
  | .leaf b => b
  | .ask _ _ _ no => silent no

private theorem next {A : Type*} (x : A) (j : Fin 1) (yes no : Rule A) (h : A→Bool) :
    answer (.ask x j yes no) h=if h x then answer yes h else answer no h := by
  have z : j.val=0 := by omega
  cases v : h x <;> simp [answer,Tree.run,v,z]

private theorem replay {A : Type*} (t : Rule A) (h : A→Bool)
    (miss : ∀x∈quiet t,h x=false) : answer t h=silent t := by
  induction t with
  | leaf b => rfl
  | ask x j yes no _ ih =>
    rw [next,miss x (by simp [quiet])]
    exact ih fun y hy=>miss y (by simp [quiet,hy])

/-- Every site names at most one possible hidden support. Its label can be
absent when all alternatives return the common background symbol. -/
noncomputable def holes {A I : Type*} (label : A→Option I) (i : I) (x : A) : Bool :=
  decide (label x=some i)

private noncomputable def seen {A I : Type*} (label : A→Option I) (t : Rule A) :=
  ((quiet t).filterMap label).toFinset

private theorem few {A I : Type*} (label : A→Option I) (t : Rule A) :
    (seen label t).card≤(quiet t).length := (List.toFinset_card_le _).trans (List.length_filterMap_le ..)

private theorem unseen {A I : Type*} (label : A→Option I) (t : Rule A) (i : I) (miss : i∉seen label t) :
    answer t (holes label i)=silent t := by
  apply replay
  intro x hx
  simp only [holes,decide_eq_false_iff_not]
  intro eq
  apply miss
  exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨x,hx,eq⟩)

private theorem always_empty {A : Type*} (t : Rule A) :
    answer t (fun _=>false)=silent t := replay t _ (by simp)

private noncomputable def hits {A I : Type*} [Fintype I] (label : A→Option I)
    (t : Rule A) (value : I→Bool) :=
  univ.filter (fun i=>answer t (holes label i)=value i)

/-- The prior gives d−q copies to the empty mask and one to each of d
possible disjoint odd supports. A q-probe tree is right on weight at most d. -/
theorem empty_prior {A I : Type*} [Fintype I] (label : A→Option I)
    (t : Rule A) (q : ℕ) (budget : (quiet t).length≤q) (cap : q≤Fintype.card I) :
    (if answer t (fun _=>false)=false then Fintype.card I-q else 0)+
      (hits label t (fun _=>true)).card≤Fintype.card I := by
  rw [always_empty]
  cases v : silent t with
  | true => simpa [v] using (card_le_univ (hits label t (fun _=>true)))
  | false =>
    have subset : hits label t (fun _=>true)⊆seen label t := by
      intro i hi
      by_contra miss
      have right := (mem_filter.mp hi).2
      rw [unseen label t i miss,v] at right
      contradiction
    have low:=(card_le_card subset).trans ((few label t).trans budget)
    simp only [if_true]
    omega

/-- With equally many alternatives of each parity, even when the all-clear
mask is excluded, at most K+q of the 2K alternatives can be identified in parity. -/
theorem balanced_prior {A I : Type*} [Fintype I] (label : A→Option I) (value : I→Bool)
    (K : ℕ) (balanced : ∀b,(univ.filter (fun i=>value i=b)).card=K)
    (t : Rule A) (q : ℕ) (budget : (quiet t).length≤q) :
    (hits label t value).card≤K+q := by
  have sub : hits label t value⊆(univ.filter (fun i=>value i=silent t))∪seen label t := by
    intro i hi
    by_cases h : i∈seen label t
    · exact mem_union_right _ h
    · have eq:=(mem_filter.mp hi).2
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,eq.symm.trans (unseen label t i h)⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add (balanced _).le ((few label t).trans budget)))

/-- Correctness probability for any finite mixture of adaptive rules. -/
noncomputable def success {A S : Type*} [Fintype S] (weights : S→ℝ) (rules : S→Rule A)
    (h : A→Bool) (v : Bool) : ℝ := ∑s,if answer (rules s) h=v then weights s else 0

private theorem sum_success {A I S : Type*} [Fintype I] [Fintype S] (weights : S→ℝ)
    (rules : S→Rule A) (label : A→Option I) (value : I→Bool) :
    ∑i,success weights rules (holes label i) (value i) =
      ∑s,((hits label (rules s) value).card:ℝ)*weights s := by
  unfold success
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp [hits,←sum_filter]

/-- Every randomized rule, including arbitrary finite real seed weights, has
some input of success at most d/(2d−q) on the empty-or-one-support promise. -/
theorem empty_limit {A I S : Type*} [Fintype I] [Nonempty I] [Fintype S] (label : A→Option I)
    (weights : S→ℝ) (positive : ∀s,0≤weights s) (norm : ∑s,weights s=1) (rules : S→Rule A)
    (q : ℕ) (budget : ∀s,(quiet (rules s)).length≤q) (cap : q≤Fintype.card I) :
    let d:ℝ:=Fintype.card I
    success weights rules (fun _=>false) false≤d/(2*d-q) ∨
      ∃i,success weights rules (holes label i) true≤d/(2*d-q) := by
  let d:ℝ:=Fintype.card I
  let z:=success weights rules (fun _=>false) false
  let h (i : I):=success weights rules (holes label i) true
  have non : 0≤d-(q:ℝ) := sub_nonneg.mpr (by dsimp only [d]; exact_mod_cast cap)
  have inequality : (d-q)*z+(∑i,h i)≤d := by
    change (d-q)*(∑s,if answer (rules s) (fun _=>false)=false then weights s else 0)+
      (∑i,success weights rules (holes label i) ((fun _=>true) i))≤d
    rw [sum_success,mul_sum,←sum_add_distrib]
    conv_rhs => rw [←mul_one d,←norm,mul_sum]
    apply sum_le_sum
    intro s _
    have row : ((if answer (rules s) (fun _=>false)=false then Fintype.card I-q else 0:ℕ):ℝ)+
        (hits label (rules s) (fun _=>true)).card≤d := by dsimp only [d]; exact_mod_cast empty_prior label (rules s) q (budget s) cap
    have w:=mul_le_mul_of_nonneg_right row (positive s)
    split_ifs at row w ⊢ <;> simpa [Nat.cast_sub cap,add_mul,d] using w
  dsimp only
  change z≤d/(2*d-q) ∨ ∃i,h i≤d/(2*d-q)
  apply Classical.byContradiction
  intro no
  push_neg at no
  have tall:=sum_lt_sum_of_nonempty univ_nonempty (fun i (_ : i∈univ)=>no.2 i)
  simp only [sum_const,card_univ,nsmul_eq_mul] at tall
  have dp : 0<d := by dsimp only [d]; exact_mod_cast Fintype.card_pos
  have den : 0<2*d-(q:ℝ) := by linarith
  have eq:=div_mul_cancel₀ d den.ne'
  have zz:=mul_le_mul_of_nonneg_left no.1.le non
  change d*(d/(2*d-q))<∑i,h i at tall
  nlinarith only [tall,inequality,zz,eq]

/-- The uniform hidden label is already a hard distribution when both parity
classes have size K. This statement permits arbitrary finite randomized rules. -/
theorem balanced_limit {A I S : Type*} [Fintype I] [Nonempty I] [Fintype S] (label : A→Option I)
    (value : I→Bool) (K : ℕ) (balanced : ∀b,(univ.filter (fun i=>value i=b)).card=K)
    (count : Fintype.card I=2*K) (weights : S→ℝ) (positive : ∀s,0≤weights s)
    (norm : ∑s,weights s=1) (rules : S→Rule A) (q : ℕ) (budget : ∀s,(quiet (rules s)).length≤q) :
    ∃i,success weights rules (holes label i) (value i)≤((K:ℝ)+q)/(2*K) := by
  have pos : 0<(2:ℝ)*K := by exact_mod_cast (count ▸ Fintype.card_pos (α:=I) : 0<2*K)
  have bound : ∑i,success weights rules (holes label i) (value i)≤(K:ℝ)+q := by
    rw [sum_success]
    conv_rhs => rw [←mul_one ((K:ℝ)+q),←norm,mul_sum]
    apply sum_le_sum
    intro s _
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast balanced_prior label value K balanced (rules s) q (budget s)) (positive s)
  apply Classical.byContradiction
  intro no
  push_neg at no
  have allgood:=sum_lt_sum_of_nonempty univ_nonempty (fun i (_ : i∈univ)=>no i)
  simp only [sum_const,card_univ,nsmul_eq_mul,count,Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel₀ _ pos.ne'] at allgood
  have ident : (2*(K:ℝ))*(((K:ℝ)+q)/(2*K))=(K:ℝ)+q := by field_simp
  linarith only [allgood,bound,ident]

/-- A nonadaptive point test that stops as soon as it finds a hole on its list. -/
noncomputable def probes {A : Type*} (yes no : Bool) : List A→Rule A
  | [] => .leaf no
  | x::xs => .ask x 0 (.leaf yes) (probes yes no xs)

noncomputable def depth {A : Type*} : Rule A→ℕ
  | .leaf _ => 0
  | .ask _ _ yes no => 1+max (depth yes) (depth no)

/-- A standard worst-case budget on the tree also bounds its all-clear path. -/
theorem quiet_le_depth {A : Type*} (t : Rule A) : (quiet t).length≤depth t := by
  induction t with
  | leaf => exact le_rfl
  | ask x j yes no _ ih =>
    simpa [quiet, depth, Nat.add_comm] using Nat.succ_le_succ (ih.trans (le_max_right _ _))

theorem probes_depth {A : Type*} (yes no : Bool) (xs : List A) : depth (probes yes no xs)=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [depth,probes,ih,Nat.add_comm]

private theorem probes_answer {A : Type*} (yes no : Bool) (xs : List A) (h : A→Bool) :
    answer (probes yes no xs) h=if ∃x∈xs,h x=true then yes else no := by
  induction xs with
  | nil => simp [probes,answer,Tree.run]
  | cons x xs ih =>
    simp only [probes,next,List.mem_cons,exists_eq_or_imp]
    cases z : h x with
    | true => simp [answer,Tree.run]
    | false => simpa only [Bool.false_eq_true,if_false,false_or] using ih

/-- Test q consecutive hidden labels after a uniformly rotated start,
probing the given representative of each label. -/
noncomputable def block {A : Type*} {d : ℕ} (rep : ZMod d→A) (q : ℕ) (s : ZMod d) : List A :=
  (List.range q).map (fun i : ℕ=>rep (s+(i:ZMod d)))

private theorem present {A : Type*} {d : ℕ} [NeZero d] (rep : ZMod d→A) (q : ℕ) (qd:q≤d)
    (s i : ZMod d) (h : A→Bool) (reading : ∀x,h (rep x)=decide (x=i)) :
    (∃x∈block rep q s,h x=true) ↔ (i-s).val<q := by
  simp only [block,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨_,⟨j,hj,rfl⟩,yes⟩
    rw [reading,decide_eq_true_eq] at yes
    have eq : i-s=(j:ZMod d) := by rw [←yes]; abel
    rwa [eq,ZMod.val_natCast,Nat.mod_eq_of_lt (hj.trans_le qd)]
  · intro hit
    have eq : s+(((i-s).val:ℕ):ZMod d)=i := by rw [ZMod.natCast_zmod_val]; abel
    exact ⟨_,⟨_,hit,rfl⟩,by rw [reading,decide_eq_true_eq]; exact eq⟩

private theorem shifts {d : ℕ} [NeZero d] (q : ℕ) (qd:q≤d) (i : ZMod d) :
    (univ.filter (fun s : ZMod d=>(i-s).val<q)).card=q := by
  let S:Finset (ZMod d):=univ.filter (fun t=>t.val<q)
  have eq : (univ.filter (fun s : ZMod d=>(i-s).val<q)).card=S.card := by
    apply card_bijective (Equiv.subLeft i) (Equiv.subLeft i).bijective
    intro x; simp [S]
  rw [eq]
  have rep (j : ℕ) (hj : j<q) : (j:ZMod d).val=j := (ZMod.val_natCast ..).trans (Nat.mod_eq_of_lt (hj.trans_le qd))
  have lift : S=(range q).image (fun j : ℕ=>(j:ZMod d)) := by
    ext x; simp only [S,mem_filter,mem_univ,true_and,mem_image,mem_range]
    constructor
    · intro h; exact ⟨x.val,h,ZMod.natCast_zmod_val _⟩
    · rintro ⟨j,h,hj⟩; rw [←hj,rep j h]; exact h
  rw [lift,card_image_of_injOn,card_range]
  intro a ha b hb eq
  exact (rep a (mem_range.mp ha)).symm.trans ((congrArg ZMod.val eq).trans (rep b (mem_range.mp hb)))

/-- Success fraction when the starting label is uniform. -/
noncomputable def fraction {d : ℕ} [NeZero d] (out : ZMod d→Bool) (want : Bool) : ℝ :=
  ((univ.filter (fun s=>out s=want)).card:ℝ)/d

private theorem fixed_fraction {d : ℕ} [NeZero d] (b c : Bool) :
    fraction (fun _ : ZMod d=>b) c=if b=c then 1 else 0 := by
  by_cases eq : b=c <;> simp [fraction,eq,NeZero.ne d]

private theorem rotated_hit {d : ℕ} [NeZero d] (q : ℕ) (qd:q≤d) (i : ZMod d) (yes : Bool) :
    fraction (fun s=>if (i-s).val<q then yes else !yes) yes = (q:ℝ)/d := by
  cases yes <;> simp [fraction,shifts q qd,ite_not]

/-- Rotate a q-probe schedule. When the measured state is either all-clear or
one hidden support, mix this test with the constant odd guess. Its displayed
success probability is exact on the all-clear state and on every hidden label. -/
theorem empty_attained {A : Type*} {d : ℕ} [NeZero d] (label : A→Option (ZMod d))
    (rep : ZMod d→A) (reps : ∀j,label (rep j)=some j) (q : ℕ) (qd : q≤d) :
    let γ:ℝ:=(d:ℝ)/(2*d-q)
    let rule (s : ZMod d):=probes true false (block rep q s)
    (0≤γ ∧ γ≤1) ∧ (∀s,depth (rule s)=q) ∧
    γ*fraction (fun s=>answer (rule s) (fun _=>false)) false+(1-γ)*0=γ ∧
    ∀i,γ*fraction (fun s=>answer (rule s) (holes label i)) true+(1-γ)*1=γ := by
  let γ:ℝ:=(d:ℝ)/(2*d-q)
  let rule (s : ZMod d):=probes true false (block rep q s)
  have dn : 0<(d:ℝ) := by exact_mod_cast NeZero.pos d
  have side : (q:ℝ)≤d := by exact_mod_cast qd
  have den : 0<2*(d:ℝ)-q := by linarith
  have val (i s : ZMod d) : answer (rule s) (holes label i)=if (i-s).val<q then true else false := by
    dsimp only [rule]
    rw [probes_answer]
    have eq := present rep q qd s i (holes label i) (by intro x; simp [holes,reps])
    by_cases h : (i-s).val<q
    · rw [if_pos (eq.mpr h),if_pos h]
    · rw [if_neg (fun w=>h (eq.mp w)),if_neg h]
  have empty (s : ZMod d) : answer (rule s) (fun _=>false)=false := by simp [rule,probes_answer]
  dsimp only
  refine ⟨⟨div_nonneg dn.le den.le,(div_le_one den).mpr (by linarith)⟩,?_,?_,?_⟩
  · intro s; simp [probes_depth,block]
  · change γ*fraction (fun s=>answer (rule s) (fun _=>false)) false+(1-γ)*0=γ
    simp only [empty,fixed_fraction,if_true,mul_one,mul_zero,add_zero]
  · intro i
    change γ*fraction (fun s=>answer (rule s) (holes label i)) true+(1-γ)*1=γ
    simp_rw [val]
    have pr := rotated_hit q qd i true
    simp only [Bool.not_true] at pr
    rw [pr]
    dsimp [γ]; field_simp; ring

/-- If the hidden label always exists and exactly d alternatives have each
parity, first select a side by a fair coin. Probe q of its labels, rotated
uniformly. A hit returns this side and a miss returns the opposite side. -/
theorem balanced_attained {A : Type*} {d : ℕ} [NeZero d] (label : A→Option (Bool×ZMod d))
    (rep : Bool→ZMod d→A) (reps : ∀b j,label (rep b j)=some (b,j)) (q : ℕ) (qd:q≤d) :
    let rule (b : Bool) (s : ZMod d):=probes b (!b) (block (rep b) q s)
    (∀b s,depth (rule b s)=q) ∧ ∀b i,
      (fraction (fun s=>answer (rule b s) (holes label (b,i))) b+
       fraction (fun s=>answer (rule (!b) s) (holes label (b,i))) b)/2=((d:ℝ)+q)/(2*d) := by
  let rule (b : Bool) (s : ZMod d):=probes b (!b) (block (rep b) q s)
  have same (b : Bool) (s i : ZMod d) : answer (rule b s) (holes label (b,i))=
      if (i-s).val<q then b else !b := by
    dsimp only [rule]
    rw [probes_answer]
    have eq := present (rep b) q qd s i (holes label (b,i)) (by intro x; simp [holes,reps])
    by_cases h : (i-s).val<q
    · rw [if_pos (eq.mpr h),if_pos h]
    · rw [if_neg (fun w=>h (eq.mp w)),if_neg h]
  have opp (b : Bool) (s i : ZMod d) : answer (rule (!b) s) (holes label (b,i))=b := by
    dsimp only [rule]
    rw [probes_answer]
    have no : ¬∃x∈block (rep (!b)) q s,holes label (b,i) x=true := by
      rintro ⟨x,hx,hit⟩
      obtain ⟨j,_,rfl⟩:=List.mem_map.mp hx
      cases b <;> simp [holes,reps] at hit
    simp only [if_neg no,Bool.not_not]
  refine ⟨fun b s=>by simp [probes_depth,block],?_⟩
  intro b i
  change (fraction (fun s=>answer (rule b s) (holes label (b,i))) b+
    fraction (fun s=>answer (rule (!b) s) (holes label (b,i))) b)/2=_
  simp_rw [same,opp]
  rw [fixed_fraction,if_pos rfl,rotated_hit q qd i b]
  have dp : (d:ℝ)≠0 := by exact_mod_cast NeZero.ne d
  field_simp; ring

end PrimeFactors.SparseZeroQueryLimit
