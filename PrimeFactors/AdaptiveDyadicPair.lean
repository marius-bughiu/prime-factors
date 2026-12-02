import PrimeFactors.AllOddDyadicProfiles

/-! # Adaptive dyadic ending classes from supplied prefix parities

The finite algorithm operates on the public product and an oracle for the
proper prefix bits of one final grid. Each doubling asks at most one bit. -/

namespace PrimeFactors.AdaptiveDyadicPair

open NinthPrefixRefinement (raw Represents)
open AllOddDyadicProfiles (profile_iff quarter lifts)
open private PrimeFactors.HalfIndicatorKernel.other_lift from PrimeFactors.HalfIndicatorKernel

def width (k : ℕ) := 2^(k+2)

private theorem next (k : ℕ) : width (k+1)=2*width k := by
  unfold width; rw [show k+1+2=k+2+1 by omega,pow_succ']

structure State where
  a : ℕ
  b : ℕ
  sites : List ℕ

/-- Both prospective rows lie over the same coarse state. Match the first
fine product by changing the second coordinate when necessary. -/
def representative (h n : ℕ) (s : State) : ℕ×ℕ :=
  (s.a, if s.a*s.b%(2*h)=n%(2*h) then s.b else s.b+h)

def firstDifference (h a b : ℕ) : Option ℕ :=
  (List.range ((2*h)/4)).find? fun j => raw (2*h) a b j != raw (2*h) (a+h) (b+h) j

private def doubleSites : List ℕ→List ℕ
  | [] => []
  | j::rest => 2*j :: doubleSites rest

private theorem doubleSites_eq (xs : List ℕ) : doubleSites xs=xs.map (2*·) := by
  induction xs with
  | nil => rfl
  | cons j rest ih => simp only [doubleSites,List.map_cons,ih]

def advance (h n : ℕ) (read : ℕ→ℕ) (s : State) : State :=
  let (a,b):=representative h n s
  let past:=doubleSites s.sites
  match firstDifference h a b with
  | none => ⟨a,b,past⟩
  | some j =>
    if read j = raw (2*h) a b j then ⟨a,b,j::past⟩ else ⟨a+h,b+h,j::past⟩

/-- Sites in the returned trace are numerators on the one final grid, in
reverse order of observation. The zero-query base uses the product modulo four. -/
def decode : (k n : ℕ) → (ℕ→ℕ) → State
  | 0,n,_ => ⟨1,n%4,[]⟩
  | k+1,n,read => advance (width k) n read (decode k n (fun j=>read (2*j)))

theorem site {h a b j : ℕ} (hit : firstDifference h a b=some j) :
    0<j ∧ 4*j<2*h ∧ raw (2*h) a b j ≠ raw (2*h) (a+h) (b+h) j := by
  have mem:=List.mem_of_find?_eq_some hit
  have small : j<(2*h)/4:=List.mem_range.mp mem
  have diff : raw (2*h) a b j ≠ raw (2*h) (a+h) (b+h) j := by
    simpa using List.find?_some hit
  refine ⟨?_,by omega,diff⟩
  by_contra! z
  have : j=0:=by omega
  subst j
  simp [NinthPrefixRefinement.raw,TripledDyadicPrefix.raw] at diff

private theorem coincide {h a b : ℕ} (miss : firstDifference h a b=none) (j : ℕ) (jl : 4*j<2*h)
    (four : 4∣2*h) : raw (2*h) a b j=raw (2*h) (a+h) (b+h) j := by
  obtain ⟨t,ht⟩:=four
  have mem : j∈List.range ((2*h)/4):=List.mem_range.mpr (by omega)
  simpa using (List.find?_eq_none.mp miss j mem)

private theorem compatible {h n p q : ℕ} (pos : 0<h) (po : Odd p) (eq : p*q≡n [MOD h]) :
    p*(if p*q%(2*h)=n%(2*h) then q else q+h)≡n [MOD 2*h] := by
  split_ifs with same
  · exact same
  · have other:=PrimeFactors.HalfIndicatorKernel.other_lift pos eq.symm (Ne.symm same)
    obtain ⟨t,ht⟩:=po
    have e : p*(q+h)=p*q+h+(2*h)*t := by rw [ht]; ring
    change p*(q+h)%(2*h)=n%(2*h)
    rw [e,Nat.add_mul_mod_self_left]
    exact other.symm

/-- A public state represents the true width-h product and complete profile. -/
structure Valid (h p q : ℕ) (s : State) : Prop where
  oddA : Odd s.a
  oddB : Odd s.b
  product : p*q≡s.a*s.b [MOD h]
  word : ∀j<h,raw h p q j=raw h s.a s.b j

/-- The product modulo four supplies the entire initial state. -/
theorem initial_valid {p q n : ℕ} (po : Odd p) (qo : Odd q) (prod : p*q≡n [MOD width 0]) :
    Valid (width 0) p q ⟨1,n%4,[]⟩ := by
  have odd : Odd (n%4) := by
    have m:=prod.of_dvd (by decide : 2∣4)
    exact Nat.odd_iff.mpr ((Nat.mod_mod_of_dvd n (by decide : 2∣4)).trans ((show n%2=p*q%2 from m.symm).trans (Nat.odd_iff.mp (po.mul qo))))
  have cp : p*q≡1*(n%4) [MOD width 0] := by change p*q%4=(1*(n%4))%4; simpa [width] using prod
  refine ⟨by change Odd 1; decide,odd,cp,quarter 0 po qo (by decide : Odd 1) odd cp ?_⟩
  intro j small
  have : j=0:=by change 4*j<4 at small; omega
  subst j; simp [NinthPrefixRefinement.raw,TripledDyadicPrefix.raw]

/-- After matching the additional public product bit, the true profile is
one of two public rows. Either selector may use this refinement step. -/
theorem refinement (k : ℕ) {p q n : ℕ} (po : Odd p) (qo : Odd q) (s : State)
    (co : Valid (width k) p q s) (prod : p*q≡n [MOD 2*width k]) :
    let h:=width k
    let (a,b):=representative h n s
    Odd a ∧ Odd b ∧ p*q≡a*b [MOD 2*h] ∧ p*q≡(a+h)*(b+h) [MOD 2*h] ∧
      ((∀j<2*h,raw (2*h) p q j=raw (2*h) a b j) ∨
       (∀j<2*h,raw (2*h) p q j=raw (2*h) (a+h) (b+h) j)) := by
  let h:=width k
  let a:=(representative h n s).1
  let b:=(representative h n s).2
  have pos : 0<h:=Nat.two_pow_pos _
  have dvd : h∣2*h:=dvd_mul_left ..
  have two : 2∣h:=pow_dvd_pow 2 (show 1≤k+2 by omega)
  have he:=even_iff_two_dvd.mpr two
  have fine:=next k
  have ao : Odd a:=co.oddA
  have bo : Odd b:=by
    change Odd (if s.a*s.b%(2*h)=n%(2*h) then s.b else s.b+h)
    split_ifs <;> first | exact co.oddB | exact co.oddB.add_even he
  have cp : p*q≡a*b [MOD 2*h]:=prod.trans (compatible pos co.oddA (co.product.symm.trans (prod.of_dvd dvd))).symm
  have cs : p*q≡(a+h)*(b+h) [MOD 2*h]:=cp.trans (PlusGridAffineLifts.common_lift he ao bo).symm
  have coarse (j : ℕ) (jl : j<h) : raw h p q j=raw h a b j := by
    rw [co.word j jl]
    change raw h s.a s.b j=raw h s.a (if s.a*s.b%(2*h)=n%(2*h) then s.b else s.b+h) j
    split_ifs
    · rfl
    · rw [show raw h s.a s.b j=raw h (s.a%h) (s.b%h) j from
        DyadicParityLaneCollapse.reduce_factors pos two co.oddA co.oddB j,
        show raw h s.a (s.b+h) j=raw h (s.a%h) ((s.b+h)%h) j from
        DyadicParityLaneCollapse.reduce_factors pos two co.oddA (co.oddB.add_even he) j,Nat.add_mod_right]
  have options:=lifts k po qo ao bo cp coarse
  have convertWord {u v : ℕ} (uo : Odd u) (vo : Odd v) (pr : p*q≡u*v [MOD 2*h])
      (rep : Represents (2*h) p q (u%(2*h)) (v%(2*h))) : ∀j<2*h,raw (2*h) p q j=raw (2*h) u v j := by
    have f : 2^(k+1+2)=2*h:=fine
    rw [←f] at pr rep ⊢
    exact (profile_iff (k+1) po qo uo vo pr).mpr rep
  have W : (∀j<2*h,raw (2*h) p q j=raw (2*h) a b j) ∨
      (∀j<2*h,raw (2*h) p q j=raw (2*h) (a+h) (b+h) j) :=
    options.imp (convertWord ao bo cp) (convertWord (ao.add_even he) (bo.add_even he) cs)
  exact ⟨ao,bo,cp,cs,W⟩

/-- The state invariant is an equality of complete profiles. It lets the
decoder retain the meaning of the old observations after doubling. -/
private theorem consistent (k : ℕ) {p q n : ℕ} (po : Odd p) (qo : Odd q)
    (prod : p*q≡n [MOD width k]) (read : ℕ→ℕ)
    (bits : ∀j,0<j → 4*j<width k → read j=raw (width k) p q j) :
    Valid (width k) p q (decode k n read) := by
  induction k generalizing read with
  | zero =>
    exact initial_valid po qo prod
  | succ k ih =>
    let h:=width k
    let s:=decode k n (fun j=>read (2*j))
    let a:=(representative h n s).1
    let b:=(representative h n s).2
    have fine:=next k
    rw [fine] at prod bits
    have pos : 0<h:=Nat.two_pow_pos _
    have dvd : h∣2*h:=dvd_mul_left ..
    have two : 2∣h:=pow_dvd_pow 2 (show 1≤k+2 by omega)
    have he:=even_iff_two_dvd.mpr two
    have co : Valid h p q s:=ih (prod.of_dvd dvd) _ (by
      intro j jp jl
      simpa only [NinthPrefixRefinement.scale (width k) 2 p q j (by decide)] using
        bits (2*j) (by omega) (by change 4*j<h at jl; change 4*(2*j)<2*h; omega))
    obtain ⟨ao,bo,cp,cs,W⟩:=refinement k po qo s co prod
    change Odd a at ao
    change Odd b at bo
    change (∀j<2*h,raw (2*h) p q j=raw (2*h) a b j) ∨
      (∀j<2*h,raw (2*h) p q j=raw (2*h) (a+h) (b+h) j) at W
    change Valid (width (k+1)) p q (advance h n read s)
    rw [fine]
    change Valid (2*h) p q (match firstDifference h a b with
      | none => ⟨a,b,doubleSites s.sites⟩
      | some j => if read j=raw (2*h) a b j then ⟨a,b,j::doubleSites s.sites⟩ else ⟨a+h,b+h,j::doubleSites s.sites⟩)
    cases hit : firstDifference h a b with
    | none =>
      refine ⟨ao,bo,cp,?_⟩
      rcases W with w|w
      · exact w
      · have early:=fun j jl=>coincide hit j jl (show 4∣2*h from Nat.mul_dvd_mul_left 2 two)
        have f : 2^(k+1+2)=2*h:=fine
        have public:=PlusGridAffineLifts.common_lift he ao bo
        rw [←f] at public early w ⊢
        have both:=quarter (k+1) ao bo (ao.add_even he) (bo.add_even he) public.symm early
        exact fun j jl=>(w j jl).trans (both j jl).symm
    | some j =>
      have ⟨jp,jl,diff⟩:=site hit
      have val:=bits j jp jl
      dsimp only
      split_ifs with yes
      · refine ⟨ao,bo,cp,?_⟩
        rcases W with w|w
        · exact w
        · exact (diff (yes.symm.trans (val.trans (w j (by omega))))).elim
      · refine ⟨ao.add_even he,bo.add_even he,cs,?_⟩
        rcases W with w|w
        · exact (yes (val.trans (w j (by omega)))).elim
        · exact w

/-- The arithmetic output is a canonical representative in each coordinate. -/
def pair (k n : ℕ) (read : ℕ→ℕ) : ℕ×ℕ :=
  let s:=decode k n read
  (s.a%width k,s.b%width k)

theorem correct (k : ℕ) {p q n : ℕ} (po : Odd p) (qo : Odd q)
    (prod : p*q≡n [MOD width k]) (read : ℕ→ℕ)
    (bits : ∀j,0<j → 4*j<width k → read j=raw (width k) p q j) :
    Represents (width k) p q (pair k n read).1 (pair k n read).2 := by
  have inv:=consistent k po qo prod read bits
  exact (profile_iff k po qo inv.oddA inv.oddB inv.product).mp inv.word

/-- The length records actual calls, including both branches of a query. -/
private theorem trace (h n : ℕ) (read : ℕ→ℕ) (s : State) :
    (advance h n read s).sites =
      match firstDifference h (representative h n s).1 (representative h n s).2 with
      | none => s.sites.map (2*·)
      | some j => j::s.sites.map (2*·) := by
  cases e : representative h n s with
  | mk a b =>
    cases f : firstDifference h a b with
    | none => simp only [advance,e,f,doubleSites_eq]
    | some j => simp only [advance,e,f,doubleSites_eq]; split <;> rfl

private theorem previous_site {h n j : ℕ} (read : ℕ→ℕ) (s : State) (mem : j∈s.sites) :
    2*j∈(advance h n read s).sites := by
  rw [trace]
  have present : 2*j∈s.sites.map (2*·):=List.mem_map.mpr ⟨j,mem,rfl⟩
  split
  · exact present
  · exact List.mem_cons_of_mem _ present

private theorem advance_congr {h n : ℕ} (s : State) (read other : ℕ→ℕ)
    (same : ∀j∈(advance h n read s).sites,read j=other j) :
    advance h n read s=advance h n other s := by
  cases e : representative h n s with
  | mk a b =>
    cases f : firstDifference h a b with
    | none => simp only [advance,e,f]
    | some j =>
      have mem : j∈(advance h n read s).sites := by rw [trace,e]; simp [f]
      simp only [advance,e,f,same j mem]

/-- Every oracle agreeing on this particular transcript returns precisely
the same output and makes the same requests. Unobserved bits are free. -/
theorem transcript (k n : ℕ) (read other : ℕ→ℕ)
    (same : ∀j∈(decode k n read).sites,read j=other j) :
    decode k n read=decode k n other := by
  induction k generalizing read other with
  | zero => rfl
  | succ k ih =>
    let s:=decode k n (fun j=>read (2*j))
    have coarse:=ih (fun j=>read (2*j)) (fun j=>other (2*j))
      (fun j hj=>same (2*j) (previous_site read s hj))
    change advance (width k) n read s=advance (width k) n other _
    rw [←coarse]
    exact advance_congr s read other same

/-- Correct answers at the sites actually requested are sufficient. -/
theorem correct_on_trace (k : ℕ) {p q n : ℕ} (po : Odd p) (qo : Odd q)
    (prod : p*q≡n [MOD width k]) (read : ℕ→ℕ)
    (bits : ∀j∈(decode k n read).sites,read j=raw (width k) p q j) :
    Represents (width k) p q (pair k n read).1 (pair k n read).2 := by
  have eq:=transcript k n read _ bits
  have pair_eq : pair k n read=pair k n (raw (width k) p q) :=
    congrArg (fun s : State=>(s.a%width k,s.b%width k)) eq
  rw [pair_eq]
  exact correct k po qo prod _ fun _ _ _=>rfl

private theorem growth (k n : ℕ) (read : ℕ→ℕ) :
    (decode (k+1) n read).sites.length ≤ (decode k n (fun j=>read (2*j))).sites.length+1 := by
  change (advance (width k) n read (decode k n (fun j=>read (2*j)))).sites.length≤_
  rw [trace]
  split <;> simp

/-- At width 2^(k+2), every oracle supplies at most k calls. -/
theorem count (k n : ℕ) (read : ℕ→ℕ) : (decode k n read).sites.length≤k := by
  induction k generalizing read with
  | zero => exact Nat.zero_le _
  | succ k ih => exact (growth k n read).trans (Nat.add_le_add_right (ih _) 1)

private theorem free_eight (n : ℕ) (cls : n%8=3 ∨ n%8=5) (read : ℕ→ℕ) :
    (decode 1 n read).sites=[] := by
  have rel:=Nat.mod_mod_of_dvd n (by decide : 4∣8)
  change (advance 4 n read ⟨1,n%4,[]⟩).sites=[]
  rw [trace]
  rcases cls with eq|eq
  · have four : n%4=3:=by omega
    rw [four]
    have rep : representative 4 n ⟨1,3,[]⟩=(1,3) := by
      change (1,if 3=n%8 then 3 else 3+4)=(1,3); rw [eq]; decide
    rw [rep,show firstDifference 4 1 3=none by decide]; rfl
  · have four : n%4=1:=by omega
    rw [four]
    have rep : representative 4 n ⟨1,1,[]⟩=(1,5) := by
      change (1,if 1=n%8 then 1 else 1+4)=(1,5); rw [eq]; decide
    rw [rep,show firstDifference 4 1 5=none by decide]; rfl

/-- At width 2^(k+3), products three or five modulo eight require at most k
calls. The first doubling is free on these two product classes. -/
theorem count_three_five (k n : ℕ) (cls : n%8=3 ∨ n%8=5) (read : ℕ→ℕ) :
    (decode (k+1) n read).sites.length≤k := by
  induction k generalizing read with
  | zero => rw [free_eight n cls]; decide
  | succ k ih => exact (growth (k+1) n read).trans (Nat.add_le_add_right (ih _) 1)

/-- Every returned index is positive and strictly before the first quarter
of the final grid. The trace has the same meaning for inconsistent inputs. -/
theorem locations (k n : ℕ) (read : ℕ→ℕ) : ∀j∈(decode k n read).sites,0<j ∧ 4*j<width k := by
  induction k generalizing read with
  | zero => simp [decode]
  | succ k ih =>
    let s:=decode k n (fun j=>read (2*j))
    change ∀j∈(advance (width k) n read s).sites, _
    rw [trace,next]
    have scaled (j : ℕ) (mem : j∈s.sites.map (2*·)) : 0<j ∧ 4*j<2*width k := by
      obtain ⟨i,hi,rfl⟩:=List.mem_map.mp mem
      have ⟨ip,il⟩:=ih (fun t=>read (2*t)) i hi
      omega
    cases t : firstDifference (width k) (representative (width k) n s).1 (representative (width k) n s).2 with
    | none => exact scaled
    | some j =>
      intro i hi
      rcases List.mem_cons.mp hi with rfl|hs
      · exact ⟨(site t).1,(site t).2.1⟩
      · exact scaled i hs

/-- The true parity of the inclusive signed Jacobi sum on this grid.
The finite decoder itself only requests the indicated bits from its oracle. -/
noncomputable def prefixBit (N d j : ℕ) : ℕ :=
  ((JacobiEighthParity.characterSum N (j*N/d):ZMod 2)).val

theorem measured (k : ℕ) {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (pq : p≠q)
    (po : Odd p) (qo : Odd q) :
    let d:=width k
    let row:=pair k ((p*q)%d) (prefixBit (p*q) d)
    Represents d p q row.1 row.2 := by
  apply correct k po qo (Nat.mod_modEq _ _).symm
  intro j _ jl
  have eq:=TripledDyadicPrefix.actual (b:=j) (m:=width k) pp qp pq (by omega)
  change ((JacobiEighthParity.characterSum (p*q) (j*(p*q)/width k):ZMod 2)).val=_
  rw [eq,ZMod.val_natCast]
  exact Nat.mod_mod _ _

/-- The total number of candidate numerator positions in all of the local
linear searches, including zero and all positions after an early hit. -/
def capacity : ℕ→ℕ
  | 0 => 0
  | k+1 => capacity k+width (k+1)/4

theorem capacity_eq (k : ℕ) : capacity k+2=2^(k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [capacity,show width (k+1)=4*2^(k+1) by unfold width; rw [pow_add]; omega,
      Nat.mul_div_cancel_left _ (by decide : 0<4),pow_succ 2 (k+1)]
    omega

/-- Two first-quarter traces at width 128, reported in reverse order. The
first product saves one query in the three-mod-eight class; the second
takes the full five queries. -/
theorem controls :
    decode 5 (35%128) (raw 128 5 7)=⟨121,123,[11,10,12,24]⟩ ∧
    decode 5 (3007%128) (raw 128 31 97)=⟨97,159,[1,2,4,8,16]⟩ := by
  have ext (s t : State) (data : (s.a,s.b,s.sites)=(t.a,t.b,t.sites)) : s=t := by
    cases s; cases t; simpa using data
  constructor <;> apply ext <;> decide +kernel

end PrimeFactors.AdaptiveDyadicPair
