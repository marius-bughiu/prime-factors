import PrimeFactors.NinthPrefixRecovery

/-! # Stopping as soon as the five-bit sum is known on a width-128 grid

The decision table depends only on the public product modulo 128. At each
node it checks whether all remaining factor residue pairs give the same
signed sum. A direct evaluation reads the next parity only at a split. -/

namespace PrimeFactors.NinthPrefixStopping

open NinthPrefixRefinement JacobiEighthParity

abbrev Pair := ℕ × ℕ

def answer (r : Pair) := oriented (r.1+r.2)
def bit (r : Pair) (j : ℕ) : Bool := raw 128 r.1 r.2 j == 1

def mate (n p : ℕ) := n*(p^31%128)%128

noncomputable def panel (n : ℕ) : List Pair := (List.range 64).map fun i=>
  let p:=2*i+1
  (p,mate n p)

inductive Plan where
  | stop (value : Option ℕ) (count : ℕ)
  | ask (even odd : Plan)

/-- The first queried numerator is j. At a leaf j−1 points have been seen. -/
def Plan.run (f : ℕ → Bool) (j : ℕ) : Plan → Option ℕ × ℕ
  | .stop s _ => (s,j-1)
  | .ask e o => if f j then o.run f (j+1) else e.run f (j+1)

noncomputable def uniform (rows : List Pair) : Bool :=
  rows.all fun r => answer r == answer (rows.headD (0,0))

noncomputable def make (fuel j : ℕ) (rows : List Pair) : Plan :=
  if uniform rows then .stop (some (answer (rows.headD (0,0)))) rows.length else
    match fuel with
    | 0 => .stop none rows.length
    | k+1 => .ask (make k (j+1) (rows.filter (fun r=> !bit r j)))
                  (make k (j+1) (rows.filter (fun r=> bit r j)))

noncomputable def policy (n : ℕ) := make 15 1 (panel (n%128))

def Plan.complete : Plan → Bool
  | .stop s _ => s.isSome
  | .ask l r => l.complete && r.complete

/-- Counts at a leaf are ordered factor-residue pairs. -/
def Plan.populationAt (t : ℕ) (j : ℕ) : Plan → ℕ
  | .stop _ count => if j-1=t then count else 0
  | .ask l r => l.populationAt t (j+1) + r.populationAt t (j+1)

noncomputable def histogram (t : ℕ) := ((List.range 16).map fun i=>(policy (8*i+1)).populationAt t 1).sum

private theorem mates : ∀ (i : Fin 64) (v : Fin 16),
    let p:=2*i.val+1
    let q:=p%8+8*v.val
    mate ((p*q)%128) p=q := by decide +kernel

private theorem member {p q : ℕ} (one : (p*q)%8=1) : (p%128,q%128)∈panel ((p*q)%128) := by
  have po := (Nat.odd_mul.mp (Nat.odd_iff.mpr (by omega : (p*q)%2=1))).1
  have eo:=Nat.odd_iff.mp po
  have same : p%8=q%8 := by
    have h:=Nat.mul_mod p q 8
    have small : ∀ x y : Fin 8,(x.val*y.val)%8=1 → x.val=y.val := by decide +kernel
    exact small ⟨_,Nat.mod_lt p (by decide)⟩ ⟨_,Nat.mod_lt q (by decide)⟩ (h ▸ one)
  let i : Fin 64:=⟨p%128/2,by have:=Nat.mod_lt p (by decide : 0<128); omega⟩
  let v : Fin 16:=⟨q%128/8,by have:=Nat.mod_lt q (by decide : 0<128); omega⟩
  have pc : 2*i.val+1=p%128 := by dsimp [i]; omega
  have qc : p%128%8+8*v.val=q%128 := by dsimp [v]; omega
  have m:=mates i v
  dsimp only at m
  rw [pc,qc,← Nat.mul_mod] at m
  exact List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,by simp [pc,m]⟩

private theorem sound (k j : ℕ) (rows : List Pair) (r : Pair) (mem : r∈rows)
    (done : (make k j rows).complete=true) : ((make k j rows).run (bit r) j).1=some (answer r) := by
  induction k generalizing j rows with
  | zero =>
    by_cases h : uniform rows=true
    · have same:=(List.all_eq_true.mp h) r mem
      simp [make,h,Plan.run,beq_iff_eq.mp same]
    · simp [make,h,Plan.complete] at done
  | succ k ih =>
    by_cases h : uniform rows=true
    · have same:=(List.all_eq_true.mp h) r mem
      simp [make,h,Plan.run,beq_iff_eq.mp same]
    · simp only [make,h,Bool.false_eq_true,↓reduceIte,Plan.complete,Bool.and_eq_true] at done
      cases b : bit r j <;> simp only [make,h,Bool.false_eq_true,Plan.run,b,↓reduceIte]
      · exact ih _ _ (List.mem_filter.mpr ⟨mem,by simp [b]⟩) done.1
      · exact ih _ _ (List.mem_filter.mpr ⟨mem,b⟩) done.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem complete : ∀ i : Fin 16, (policy (8*i.val+1)).complete=true := by decide +kernel

noncomputable def observation (N j : ℕ) : Bool :=
  ((characterSum N (j*N/128) : ZMod 2)).val == 1

/-- The public and residue evaluations agree in both their answer and the
last numerator they request. -/
theorem run_residues {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (one : (p*q)%8=1) :
    (policy (p*q)).run (observation (p*q)) 1 = (policy (p*q)).run (bit (p%128,q%128)) 1 := by
  have odd:=Nat.odd_mul.mp (Nat.odd_iff.mpr (by omega : (p*q)%2=1))
  have reduction (j : ℕ) := DyadicParityLaneCollapse.reduce_factors (by decide : 0<128)
    (by decide : 2∣128) odd.1 odd.2 j
  suffices replay : ∀ k j rows, j+k≤128 →
      (make k j rows).run (observation (p*q)) j = (make k j rows).run (bit (p%128,q%128)) j by
    exact replay 15 1 _ (by decide)
  intro k
  induction k with
  | zero => intro j rows _; simp [make,Plan.run]; split <;> rfl
  | succ k ih =>
    intro j rows bounded
    have actual:=TripledDyadicPrefix.actual pp qp ne (by omega : j<128)
    have eq : observation (p*q) j=bit (p%128,q%128) j := by
      simp only [observation,bit,actual,ZMod.val_natCast,TripledDyadicPrefix.raw,Nat.mod_mod]
      exact congrArg (· == 1) (reduction j)
    by_cases u : uniform rows=true
    · simp [make,u,Plan.run]
    · simp only [make,u,Bool.false_eq_true,↓reduceIte,Plan.run,eq]
      split <;> apply ih <;> omega

/-- A caller needs only the product remainder and the parities queried
along its branch. The returned value is the actual signed sum modulo 32. -/
theorem measured {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (one : (p*q)%8=1) :
    ((policy (p*q)).run (observation (p*q)) 1).1=some (oriented (p+q)) := by
  let i : Fin 16:=⟨(p*q)%128/8,by have:=Nat.mod_lt (p*q) (by decide : 0<128); omega⟩
  have n : 8*i.val+1=(p*q)%128 := by dsimp [i]; omega
  have done:=complete i
  rw [n] at done
  simp only [policy,Nat.mod_mod] at done ⊢
  have h:=sound 15 1 _ _ (member one) done
  have re : answer (p%128,q%128)=oriented (p+q) := by
    have eight : (p%128+q%128)%8=(p+q)%8 := by omega
    have five : (p%128+q%128)%32=(p+q)%32 := by omega
    simp only [answer,oriented,eight,five]
  rw [re] at h
  simpa only [policy] using (congrArg Prod.fst (run_residues pp qp ne one)).trans h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Ordered residue pairs grouped by the last numerator read, starting at zero. -/
theorem stopping_counts : List.ofFn (fun i : Fin 16 => histogram i.val) =
    [0,0,168,148,238,158,82,100,52,28,30,0,14,0,0,6] := by decide +kernel

/-- Summed cutoff numerators and total population. A uniform eligible residue
pair therefore has mean cutoff fraction 4940/(128·1024) = 1235/32768. -/
theorem total_work :
    let counts:=List.ofFn (fun i : Fin 16 => histogram i.val)
    counts.sum=1024 ∧ ((counts.zipIdx).map fun row=>row.1*row.2).sum=4940 := by
  dsimp only
  rw [stopping_counts]
  decide +kernel

end PrimeFactors.NinthPrefixStopping
