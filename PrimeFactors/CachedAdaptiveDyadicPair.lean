import PrimeFactors.DirectAdaptiveDyadicPair

/-! # Reusing the first inverse across all dyadic refinements

The direct selector needs an inverse of the current first coordinate at the
new width. Each returned first coordinate reduces to its predecessor, so one
lift per doubling supplies every inverse used on the complete run. -/

namespace PrimeFactors.CachedAdaptiveDyadicPair

open AdaptiveDyadicPair (width representative)
open DirectAdaptiveDyadicPair (Result)
open DyadicQuarterSeparator (inverseState multiplierAt multiplierUsing chooseUsing selectAt)
open NinthPrefixRefinement (raw Represents)
open private PrimeFactors.DirectAdaptiveDyadicPair.update PrimeFactors.DirectAdaptiveDyadicPair.record
  PrimeFactors.DirectAdaptiveDyadicPair.finish from PrimeFactors.DirectAdaptiveDyadicPair

structure State where
  result : Result
  inverse : ℕ

/-- Starting from an inverse modulo h, exactly one product comparison
selects its canonical lift modulo 2h. -/
def lift (h a u : ℕ) := if a*u%(2*h)=1%(2*h) then u else u+h

private def site (h A B u : ℕ) : Option ℕ :=
  (chooseUsing h (A%(2*h)) (B%(2*h)) (fun _ b=>multiplierUsing h b u) 0).1

def advance (D h n : ℕ) (read : ℕ→ℕ) (s : State) : State :=
  let c:=representative h n s.result.row
  let u:=lift h c.1 s.inverse
  let out:=PrimeFactors.DirectAdaptiveDyadicPair.update D h c.1 c.2 read s.result (site h c.1 c.2 u,1)
  ⟨out,if out.row.a=c.1 then u else (u+h)%(2*h)⟩

private def finish (D n : ℕ) (read : ℕ→ℕ) : ℕ→ℕ→State→State
  | 0,_,s => s
  | r+1,h,s => finish D n read r (2*h) (advance D h n read s)

/-- One public suffix and one final-grid oracle, with the same question
order and canonical representatives as the original direct decoder. -/
def decode (k n : ℕ) (read : ℕ→ℕ) : State :=
  let d:=width k
  finish d (n%d) read k 4 ⟨⟨⟨1,n%4,[]⟩,0⟩,1⟩

private structure Valid (h : ℕ) (s : State) : Prop where
  first : s.result.row.a<h
  inverseSmall : s.inverse<h
  odd : Odd s.result.row.a
  correct : s.result.row.a*s.inverse≡1 [MOD h]

private theorem fresh {k a u : ℕ} (ao : Odd a) (ul : u<2^k) (old : a*u≡1 [MOD 2^k]) :
    lift (2^k) a u=(inverseState a (k+1)).2 := by
  obtain ⟨w,small,correct⟩:=DyadicQuarterSeparator.inverse_correct a k ao
  have eq:= (Nat.ModEq.cancel_left_of_coprime (ao.coprime_two_left.pow_left k)
    (correct.trans old.symm)).eq_of_lt_of_lt small ul
  have st : inverseState a k=(2^k,u):=Prod.ext w eq
  simp only [inverseState,st,lift]

private theorem site_eq {k a b u : ℕ} (small : a<2^k) (inv : u=(inverseState a (k+1)).2) :
    site (2^k) a b u=(selectAt k (2^k) a b).1 := by
  have fine : a<2*2^k:=by omega
  simp only [site,selectAt,DyadicQuarterSeparator.chooseAt,chooseUsing,
    Nat.mod_eq_of_lt fine,Nat.mod_eq_of_lt small,multiplierAt,inv]
  split_ifs <;> rfl

private theorem update_row {D h a b : ℕ} (read : ℕ→ℕ) (s t : Result)
    (x y : Option ℕ×ℕ) (rows : s.row=t.row) (same : x.1=y.1) :
    (PrimeFactors.DirectAdaptiveDyadicPair.update D h a b read s x).row=
      (PrimeFactors.DirectAdaptiveDyadicPair.update D h a b read t y).row := by
  cases s with
  | mk s n =>
    cases t with
    | mk t m =>
      change s=t at rows
      subst t
      simp only [PrimeFactors.DirectAdaptiveDyadicPair.update,same]
      cases y.1 with
      | none => rfl
      | some j => dsimp only; split <;> rfl

private theorem update_values {D h a b : ℕ} (read : ℕ→ℕ) (s : Result) (picked : Option ℕ) (small : a<h) :
    let out:=PrimeFactors.DirectAdaptiveDyadicPair.update D h a b read s (picked,1)
    (out.row.a=a ∨ out.row.a=a+h) ∧ out.inverseTests=s.inverseTests+1 := by
  have low : a<2*h:=by omega
  have high : a+h<2*h:=by omega
  cases picked with
  | none => simp [PrimeFactors.DirectAdaptiveDyadicPair.update,PrimeFactors.DirectAdaptiveDyadicPair.record,Nat.mod_eq_of_lt low]
  | some j =>
    simp only [PrimeFactors.DirectAdaptiveDyadicPair.update]
    split <;> simp [PrimeFactors.DirectAdaptiveDyadicPair.record,Nat.mod_eq_of_lt low,Nat.mod_eq_of_lt high]

private theorem step {D k n : ℕ} (read : ℕ→ℕ) (s : State) (t : Result)
    (valid : Valid (width k) s) (rows : s.result.row=t.row) :
    let h:=width k
    let out:=advance D h n read s
    out.result.row=(DirectAdaptiveDyadicPair.advance D k h n read t).row ∧
      Valid (2*h) out ∧ out.result.inverseTests=s.result.inverseTests+1 := by
  let h:=width k
  let a:=s.result.row.a
  let b:=(representative h n s.result.row).2
  let u:=lift h a s.inverse
  let picked:=site h a b u
  let out:=PrimeFactors.DirectAdaptiveDyadicPair.update D h a b read s.result (picked,1)
  let after:=advance D h n read s
  have aLow : a<h:=valid.first
  have ao : Odd a:=valid.odd
  have v : u=(inverseState a (k+2+1)).2:=fresh ao valid.inverseSmall valid.correct
  have info:=DyadicQuarterSeparator.inverse_correct a (k+2+1) ao
  rw [←v,pow_succ'] at info
  have ul : u<2*h:=info.2.1
  have product : a*u≡1 [MOD 2*h]:=info.2.2
  have uo:= (Nat.odd_mul.mp (Nat.odd_iff.mpr (product.of_dvd (dvd_mul_right 2 h)))).2
  have he:=even_iff_two_dvd.mpr (show 2∣h from pow_dvd_pow 2 (show 1≤k+2 by omega))
  have pos : 0<2*h:=by omega
  have chooseEq : picked=(selectAt (k+2) h a b).1:=site_eq aLow v
  have eq:=update_row (D:=D) (h:=h) (a:=a) (b:=b) read s.result t (picked,1)
    (selectAt (k+2) h a b) rows chooseEq
  have choices:=update_values (D:=D) (h:=h) (a:=a) (b:=b) read s.result picked aLow
  change (out.row.a=a ∨ out.row.a=a+h) ∧ out.inverseTests=s.result.inverseTests+1 at choices
  refine ⟨?_,?_,choices.2⟩
  · change out.row=(DirectAdaptiveDyadicPair.advance D k h n read t).row
    unfold DirectAdaptiveDyadicPair.advance
    rw [←rows]
    exact eq
  · change Valid (2*h) after
    have up : after.result.row.a=out.row.a:=rfl
    have stored : after.inverse=if out.row.a=a then u else (u+h)%(2*h):=rfl
    rcases choices.1 with left|right
    · rw [left,if_pos rfl] at stored
      have al : a<2*h:=by omega
      exact ⟨(up.trans left) ▸ al,stored ▸ ul,(up.trans left) ▸ ao,by rw [up,left,stored]; exact product⟩
    · have diff : out.row.a≠a:=by omega
      rw [if_neg diff] at stored
      have lifted : (a+h)*((u+h)%(2*h))≡1 [MOD 2*h] :=
        ((Nat.mod_modEq _ _).mul_left (a+h)).trans ((PlusGridAffineLifts.common_lift he ao uo).trans product)
      refine ⟨by rw [up,right]; omega,by rw [stored]; exact Nat.mod_lt _ pos,?_,?_⟩
      · rw [up,right]; exact ao.add_even he
      · rw [up,right,stored]; exact lifted

private theorem next (k : ℕ) : width (k+1)=2*width k := by
  unfold width; rw [show k+1+2=k+2+1 by omega,pow_succ']

private theorem runs (r k D n : ℕ) (read : ℕ→ℕ) (s : State) (t : Result)
    (valid : Valid (width k) s) (rows : s.result.row=t.row) :
    let out:=finish D n read r (width k) s
    out.result.row=(PrimeFactors.DirectAdaptiveDyadicPair.finish D n read r k (width k) t).row ∧
      Valid (width (k+r)) out ∧ out.result.inverseTests=s.result.inverseTests+r := by
  induction r generalizing k s t with
  | zero => exact ⟨rows,valid,rfl⟩
  | succ r ih =>
    let h:=width k
    let sn:=advance D h n read s
    let tn:=DirectAdaptiveDyadicPair.advance D k h n read t
    obtain ⟨same,v,work⟩:=step (D:=D) (n:=n) read s t valid rows
    have v' : Valid (width (k+1)) sn:=(next k) ▸ v
    obtain ⟨rr,vu,count⟩:=ih (k+1) sn tn v' same
    rw [next k] at rr vu count
    rw [show k+1+r=k+(r+1) by omega] at vu
    refine ⟨rr,vu,?_⟩
    change (finish D n read r (2*width k) sn).result.inverseTests=_
    rw [count,show sn.result.inverseTests=s.result.inverseTests+1 from work]; omega

/-- Observational equivalence holds for every public integer and oracle,
even for inconsistent answers. It includes both coordinates and the entire
ordered history. The work counters retain their respective meanings. -/
theorem equivalent (k n : ℕ) (read : ℕ→ℕ) :
    let out:=decode k n read
    out.result.row=(DirectAdaptiveDyadicPair.decode k n read).row ∧
      out.inverse<width k ∧ out.result.row.a*out.inverse≡1 [MOD width k] ∧
      out.result.inverseTests=k := by
  let init : Result:=⟨⟨1,n%4,[]⟩,0⟩
  have st : Valid (width 0) ⟨init,1⟩:=⟨by change 1<4; decide,by change 1<4; decide,
    by change Odd 1; decide,by change 1*1≡1 [MOD 4]; decide⟩
  obtain ⟨rows,v,work⟩:=runs k 0 (width k) (n%width k) read ⟨init,1⟩ init st rfl
  rw [Nat.zero_add] at v
  exact ⟨rows,v.inverseSmall,v.correct,by simpa only [init,zero_add] using work⟩

theorem correct_on_trace (k : ℕ) {n p q : ℕ} (po : Odd p) (qo : Odd q) (prod : p*q≡n [MOD width k])
    (read : ℕ→ℕ) (bits : ∀j∈(decode k n read).result.row.sites,read j=raw (width k) p q j) :
    let s:=decode k n read
    Represents (width k) p q s.result.row.a s.result.row.b ∧
      ∀j∈s.result.row.sites,0<j ∧ 4*j<width k := by
  dsimp only
  rw [(equivalent k n read).1] at bits ⊢
  exact DirectAdaptiveDyadicPair.correct_on_trace k po qo prod read bits

theorem measured (k : ℕ) {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : Odd p) (qo : Odd q) :
    let d:=width k
    let s:=decode k ((p*q)%d) (AdaptiveDyadicPair.prefixBit (p*q) d)
    Represents d p q s.result.row.a s.result.row.b ∧ ∀j∈s.result.row.sites,0<j ∧ 4*j<d := by
  dsimp only
  rw [(equivalent ..).1]
  exact DirectAdaptiveDyadicPair.measured k pp qp ne po qo

theorem query_count (k n : ℕ) (read : ℕ→ℕ) : (decode k n read).result.row.sites.length≤k := by
  rw [(equivalent ..).1]; exact (DirectAdaptiveDyadicPair.budget k n read).2.2.1

theorem count_three_five (k n : ℕ) (cls : n%8=3 ∨ n%8=5) (read : ℕ→ℕ) :
    (decode (k+1) n read).result.row.sites.length≤k := by
  rw [(equivalent ..).1]; exact DirectAdaptiveDyadicPair.count_three_five k n cls read

/-- A maintained inverse is always less than the current width. Multiplying
it by the canonical first coordinate for the next lift uses a product less
than the square of that width. -/
theorem operands (k n : ℕ) (read : ℕ→ℕ) :
    let s:=decode k n read
    s.result.row.a<width k ∧ s.result.row.b<width k ∧ s.inverse<width k ∧
      s.result.row.a*s.inverse<(width k)^2 := by
  have eq:=equivalent k n read
  have data:=DirectAdaptiveDyadicPair.budget k n read
  have al : (decode k n read).result.row.a<width k:=eq.1 ▸ data.1
  have bl : (decode k n read).result.row.b<width k:=eq.1 ▸ data.2.1
  refine ⟨al,bl,eq.2.1,?_⟩
  rw [pow_two]
  exact Nat.mul_lt_mul_of_le_of_lt al.le eq.2.1 (Nat.two_pow_pos _)

/-- Both published examples run independently through the cached entry point.
The trace is shown in chronological order. -/
theorem controls :
    (let s:=decode 4 35 (raw 64 5 7)
     (s.result.row.a,s.result.row.b,s.result.row.sites.reverse,s.inverse,s.result.inverseTests)=
       (57,59,[12,14,5],9,4)) ∧
    (let s:=decode 11 1342332931 (raw 8192 40961 32771)
     (s.result.row.a,s.result.row.b,s.result.row.sites.reverse,s.inverse,s.result.inverseTests)=
       (1,3,[1536,1792,1408,1472,1376,1392,1368,1372,1366,1367],1,11)) ∧
    (let s:=decode 1 3 (fun _=>0)
     s.result.row.sites=[] ∧ s.result.inverseTests=1) := by decide +kernel

end PrimeFactors.CachedAdaptiveDyadicPair
