import PrimeFactors.DyadicQuarterSeparator

/-! # Forward adaptive decoding with direct dyadic separators

Each supplied parity is addressed on the final grid. The current width is
doubled in place; the existing history is never remapped. -/

namespace PrimeFactors.DirectAdaptiveDyadicPair

open NinthPrefixRefinement (raw Represents)
open AdaptiveDyadicPair (width Valid representative)
open DyadicQuarterSeparator (selectAt selector)

structure Result where
  row : AdaptiveDyadicPair.State
  inverseTests : ℕ

private def record (m a b : ℕ) (sites : List ℕ) (work : ℕ) : Result :=
  ⟨⟨a%m,b%m,sites⟩,work⟩

private def update (D h a b : ℕ) (read : ℕ→ℕ) (s : Result) (picked : Option ℕ × ℕ) : Result :=
  let work:=s.inverseTests+picked.2
  match picked.1 with
  | none => record (2*h) a b s.row.sites work
  | some j =>
    let site:=D/(2*h)*j
    let history:=site::s.row.sites
    if read site=raw (2*h) a b j then record (2*h) a b history work
    else record (2*h) (a+h) (b+h) history work

def advance (D k h n : ℕ) (read : ℕ→ℕ) (s : Result) : Result :=
  let c:=representative h n s.row
  update D h c.1 c.2 read s (selectAt (k+2) h c.1 c.2)

private def finish (D n : ℕ) (read : ℕ→ℕ) : (remaining k h : ℕ)→Result→Result
  | 0,_,_,s => s
  | r+1,k,h,s => finish D n read r (k+1) (2*h) (advance D k h n read s)

/-- At width 2^(k+2), return canonical factor endings, the final-grid
numerators in reverse chronological order, and the number of modular inverse
lift tests executed. Only the low k+2 bits of the public n are used. -/
def decode (k n : ℕ) (read : ℕ→ℕ) : Result :=
  let d:=width k
  finish d (n%d) read k 0 4 ⟨⟨1,n%4,[]⟩,0⟩

private theorem next (k : ℕ) : width (k+1)=2*width k := by
  unfold width; rw [show k+1+2=k+2+1 by omega,pow_succ']

private theorem span (k r : ℕ) : width (k+(r+1))=2^r*(2*width k) := by
  unfold width
  rw [show k+(r+1)+2=r+(k+2+1) by omega,pow_add,pow_succ']

private def Locations (D : ℕ) (s : Result) : Prop := ∀j∈s.row.sites, 0<j ∧ 4*j<D

private theorem record_valid {m p q a b : ℕ} (pos : 0<m) (two : 2∣m) (ao : Odd a) (bo : Odd b)
    (prod : p*q≡a*b [MOD m]) (word : ∀j<m,raw m p q j=raw m a b j) (sites : List ℕ) (work : ℕ) :
    Valid m p q (record m a b sites work).row := by
  have odd (x : ℕ) (xo : Odd x) : Odd (x%m) :=
    Nat.odd_iff.mpr ((Nat.mod_mod_of_dvd x two).trans (Nat.odd_iff.mp xo))
  refine ⟨odd a ao,odd b bo,prod.trans ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)).symm,?_⟩
  exact fun j small=>(word j small).trans (DyadicParityLaneCollapse.reduce_factors pos two ao bo j)

private theorem step_valid {D scale p q n : ℕ} (k : ℕ) (s : Result) (read : ℕ→ℕ)
    (po : Odd p) (qo : Odd q) (prod : p*q≡n [MOD D]) (valid : Valid (width k) p q s.row)
    (loc : Locations D s) (factor : D=scale*(2*width k)) (sp : 0<scale)
    (answers : ∀j,0<j → 4*j<D → read j=raw D p q j) :
    let s':=advance D k (width k) n read s
    Valid (2*width k) p q s'.row ∧ Locations D s' := by
  let h:=width k
  let a:=(representative h n s.row).1
  let b:=(representative h n s.row).2
  have hp : 0<h:=Nat.two_pow_pos _
  have halfTwo : 2∣h:=pow_dvd_pow 2 (show 1≤k+2 by omega)
  have he:=even_iff_two_dvd.mpr halfTwo
  have pos : 0<2*h:=by omega
  have two : 2∣2*h:=dvd_mul_right ..
  have div : 2*h∣D:=factor ▸ dvd_mul_left ..
  obtain ⟨ao,bo,cp,cs,W⟩:=AdaptiveDyadicPair.refinement k po qo s.row valid (prod.of_dvd div)
  change Odd a at ao
  change Odd b at bo
  change p*q≡a*b [MOD 2*h] at cp
  change p*q≡(a+h)*(b+h) [MOD 2*h] at cs
  change (∀j<2*h,raw (2*h) p q j=raw (2*h) a b j) ∨
    (∀j<2*h,raw (2*h) p q j=raw (2*h) (a+h) (b+h) j) at W
  let info:=selectAt (k+2) h a b
  have good:=DyadicQuarterSeparator.selector_correct (show 2≤k+2 by omega) ao bo
  change (match info.1 with | none => _ | some j => _) at good
  let s':=update D h a b read s info
  change Valid (2*h) p q s'.row ∧ Locations D s'
  cases pick : info.1 with
  | none =>
    rw [pick] at good
    have word : ∀j<2*h,raw (2*h) p q j=raw (2*h) a b j := by
      rcases W with w|w
      · exact w
      · exact fun j jl=>(w j jl).trans (good j).symm
    simpa only [s',update,pick] using
      (show Valid (2*h) p q (record (2*h) a b s.row.sites (s.inverseTests+info.2)).row ∧
        Locations D (record (2*h) a b s.row.sites (s.inverseTests+info.2)) from
        ⟨record_valid pos two ao bo cp word ..,loc⟩)
  | some j =>
    rw [pick] at good
    have jp:=good.1
    have jl : 4*j<2*h:=good.2.1
    have diff:=good.2.2.2
    have scale_eq : D/(2*h)=scale:=by rw [show D=scale*(2*h) from factor,Nat.mul_div_cancel _ pos]
    have ip : 0<scale*j:=Nat.mul_pos sp jp
    have il : 4*(scale*j)<D:=by
      rw [show 4*(scale*j)=scale*(4*j) by ring,factor]
      exact Nat.mul_lt_mul_of_pos_left jl sp
    have bit : read (scale*j)=raw (2*h) p q j := by
      rw [answers _ ip il,show D=scale*(2*h) from factor,NinthPrefixRefinement.scale _ _ p q j sp]
    have locations (A B work : ℕ) :
        Locations D (record (2*h) A B (scale*j::s.row.sites) work) := by
      intro i hit
      rcases List.mem_cons.mp hit with rfl|old
      · exact ⟨ip,il⟩
      · exact loc i old
    simp only [s',update,pick,scale_eq]
    split_ifs with same
    · refine ⟨record_valid pos two ao bo cp ?_ ..,locations a b _⟩
      rcases W with w|w
      · exact w
      · exact (diff (same.symm.trans (bit.trans (w j (by omega))))).elim
    · refine ⟨record_valid pos two (ao.add_even he) (bo.add_even he) cs ?_ ..,locations (a+h) (b+h) _⟩
      rcases W with w|w
      · exact (same (bit.trans (w j (by omega)))).elim
      · exact w

private theorem finish_valid (r k n p q : ℕ) (read : ℕ→ℕ) (s : Result)
    (po : Odd p) (qo : Odd q) (valid : Valid (width k) p q s.row) (loc : Locations (width (k+r)) s)
    (prod : p*q≡n [MOD width (k+r)]) (answers : ∀j,0<j → 4*j<width (k+r) → read j=raw (width (k+r)) p q j) :
    let D:=width (k+r)
    let out:=finish D n read r k (width k) s
    Valid D p q out.row ∧ Locations D out := by
  induction r generalizing k s with
  | zero => exact ⟨valid,loc⟩
  | succ r ih =>
    obtain ⟨v,l⟩:=step_valid k s read po qo prod valid loc (span k r) (Nat.two_pow_pos r) answers
    rw [←next] at v
    have align : k+1+r=k+(r+1):=by omega
    let u:=advance (width (k+(r+1))) k (width k) n read s
    have step:=ih (k+1) u v (align ▸ l) (align ▸ prod) (align ▸ answers)
    rw [align,next] at step
    exact step

private theorem update_stats {D h a b : ℕ} (read : ℕ→ℕ) (s : Result) (picked : Option ℕ × ℕ)
    (hp : 0<h) :
    let out:=update D h a b read s picked
    out.row.a<2*h ∧ out.row.b<2*h ∧ out.row.sites.length≤s.row.sites.length+1 ∧
      out.inverseTests=s.inverseTests+picked.2 := by
  have pos : 0<2*h:=by omega
  cases eq : picked.1 with
  | none => simp only [update,eq,record]; exact ⟨Nat.mod_lt _ pos,Nat.mod_lt _ pos,by omega,trivial⟩
  | some j =>
    simp only [update,eq]
    split <;> exact ⟨Nat.mod_lt _ pos,Nat.mod_lt _ pos,le_rfl,rfl⟩

private theorem finish_stats (r k h D n : ℕ) (read : ℕ→ℕ) (s : Result) (hp : 0<h)
    (aLow : s.row.a<h) (bLow : s.row.b<h) :
    let out:=finish D n read r k h s
    out.row.a<2^r*h ∧ out.row.b<2^r*h ∧ out.row.sites.length≤s.row.sites.length+r ∧
      2*out.inverseTests≤2*s.inverseTests+r*(2*k+r+5) := by
  induction r generalizing k h s with
  | zero => simp [finish,aLow,bLow]
  | succ r ih =>
    let base:=representative h n s.row
    let sel:=selectAt (k+2) h base.1 base.2
    let u:=advance D k h n read s
    have ⟨ua,ub,len,work⟩:=update_stats (D:=D) (a:=base.1) (b:=base.2) read s sel hp
    change u.row.a<2*h at ua
    change u.row.b<2*h at ub
    change u.row.sites.length≤s.row.sites.length+1 at len
    change u.inverseTests=s.inverseTests+sel.2 at work
    have cost : sel.2≤k+2+1:=DyadicQuarterSeparator.tests_le ..
    obtain ⟨a,b,l,w⟩:=ih (k+1) (2*h) u (by omega) ua ub
    have powers : 2^r*(2*h)=2^(r+1)*h:=by rw [pow_succ]; ring
    rw [powers] at a b
    change (finish D n read r (k+1) (2*h) u).row.a<_ ∧ _
    refine ⟨a,b,?_,?_⟩
    · change (finish D n read r (k+1) (2*h) u).row.sites.length≤s.row.sites.length+(r+1)
      omega
    · change 2*(finish D n read r (k+1) (2*h) u).inverseTests≤_
      rw [work] at w
      have ar : (r+1)*(2*k+(r+1)+5)=r*(2*(k+1)+r+5)+2*(k+2+1):=by ring
      rw [ar]; omega

/-- The measured count charges exactly the inverse branches taken. After k
doublings it is at most ((k+2)(k+3)−6)/2, and all stored row coordinates
stay below the final width. The history records at most k calls. -/
theorem budget (k n : ℕ) (read : ℕ→ℕ) :
    let out:=decode k n read
    out.row.a<width k ∧ out.row.b<width k ∧ out.row.sites.length≤k ∧
      2*out.inverseTests+6≤(k+2)*(k+3) := by
  let D:=width k
  let initial : Result:=⟨⟨1,n%4,[]⟩,0⟩
  obtain ⟨a,b,l,w⟩:=finish_stats k 0 4 D (n%D) read initial (by decide)
    (by change 1<4; decide) (Nat.mod_lt n (by decide))
  have powers : width k=2^k*4:=by unfold width; rw [pow_add]; rfl
  change (decode k n read).row.a<_ ∧ _
  refine ⟨powers ▸ a,powers ▸ b,?_,?_⟩
  · simpa only [initial,List.length_nil,zero_add] using l
  · change 2*(decode k n read).inverseTests≤2*0+k*(2*0+k+5) at w
    simp only [Nat.mul_zero,zero_add] at w
    have poly : (k+2)*(k+3)=k*(k+5)+6:=by ring
    rw [poly]; omega

/-- All recorded requests are positive, lie strictly before the first
quarter of the final grid, and the returned canonical row is correct. -/
theorem correct (k : ℕ) {n p q : ℕ} (po : Odd p) (qo : Odd q) (prod : p*q≡n [MOD width k])
    (read : ℕ→ℕ) (bits : ∀j,0<j → 4*j<width k → read j=raw (width k) p q j) :
    let s:=decode k n read
    Represents (width k) p q s.row.a s.row.b ∧
      ∀j∈s.row.sites,0<j ∧ 4*j<width k := by
  let D:=width k
  have four : 4∣D:=pow_dvd_pow 2 (show 2≤k+2 by omega)
  have initial:=AdaptiveDyadicPair.initial_valid po qo (prod.of_dvd four)
  have input : Valid (width 0) p q ⟨1,n%4,[]⟩:=initial
  have eq : p*q≡n%D [MOD D]:=prod.trans (Nat.mod_modEq n D).symm
  have out:=finish_valid k 0 (n%D) p q read ⟨⟨1,n%4,[]⟩,0⟩ po qo input (by intro j hj; contradiction)
    (by simpa only [Nat.zero_add] using eq) (by simpa only [Nat.zero_add] using bits)
  simp only [Nat.zero_add] at out
  change Valid D p q (decode k n read).row ∧ Locations D (decode k n read) at out
  have rep:=(AllOddDyadicProfiles.profile_iff k po qo out.1.oddA out.1.oddB out.1.product).mp out.1.word
  have cap:=budget k n read
  change Represents (width k) p q ((decode k n read).row.a%width k) ((decode k n read).row.b%width k) at rep
  rw [Nat.mod_eq_of_lt cap.1,Nat.mod_eq_of_lt cap.2.1] at rep
  exact ⟨rep,out.2⟩

private theorem eight_free (D n : ℕ) (cls : n%8=3 ∨ n%8=5) (read : ℕ→ℕ) :
    (advance D 0 4 n read ⟨⟨1,n%4,[]⟩,0⟩).row.sites=[] := by
  have reductions:=Nat.mod_mod_of_dvd n (by decide : 4∣8)
  rcases cls with eq|eq
  · have four : n%4=3:=by omega
    rw [four]
    have rep : representative 4 n ⟨1,3,[]⟩=(1,3) := by
      change (1,if 3=n%8 then 3 else 3+4)=(1,3); rw [eq]; decide
    simp only [advance,rep,show selectAt (0+2) 4 1 3=(none,0) by decide,update,record]
  · have four : n%4=1:=by omega
    rw [four]
    have rep : representative 4 n ⟨1,1,[]⟩=(1,5) := by
      change (1,if 1=n%8 then 1 else 1+4)=(1,5); rw [eq]; decide
    simp only [advance,rep,show selectAt (0+2) 4 1 5=(none,0) by decide,update,record]

/-- At width 2^(k+3), the first doubling is free on public residues three
and five modulo eight, even if an oracle subsequently gives wrong answers. -/
theorem count_three_five (k n : ℕ) (cls : n%8=3 ∨ n%8=5) (read : ℕ→ℕ) :
    (decode (k+1) n read).row.sites.length≤k := by
  let D:=width (k+1)
  have eight : 8∣D:=pow_dvd_pow 2 (show 3≤k+1+2 by omega)
  have four : 4∣D:=(by decide : 4∣8).trans eight
  have q4 : (n%D)%4=n%4:=Nat.mod_mod_of_dvd n four
  have q8 : (n%D)%8=n%8:=Nat.mod_mod_of_dvd n eight
  let init : Result:=⟨⟨1,n%4,[]⟩,0⟩
  let u:=advance D 0 4 (n%D) read init
  have free : u.row.sites=[]:=by
    have :=eight_free D (n%D) (by rwa [q8]) read
    simpa only [q4] using this
  let base:=representative 4 (n%D) init.row
  have facts:=update_stats (D:=D) (a:=base.1) (b:=base.2) read init (selectAt 2 4 base.1 base.2) (by decide : 0<4)
  have bounds:=finish_stats k 1 8 D (n%D) read u (by decide) facts.1 facts.2.1
  have len:=bounds.2.2.1
  rw [free,List.length_nil,zero_add] at len
  exact len

private theorem update_keeps (D h a b : ℕ) (read : ℕ→ℕ) (s : Result) (picked : Option ℕ×ℕ) :
    ∀j∈s.row.sites,j∈(update D h a b read s picked).row.sites := by
  intro i hi
  cases eq : picked.1 with
  | none => exact (by simpa only [update,eq,record] using hi)
  | some j =>
    simp only [update,eq]
    split <;> exact List.mem_cons_of_mem _ hi

private theorem update_congr (D h a b : ℕ) (read other : ℕ→ℕ) (s : Result) (picked : Option ℕ×ℕ)
    (same : ∀j∈(update D h a b read s picked).row.sites,read j=other j) :
    update D h a b read s picked=update D h a b other s picked := by
  cases eq : picked.1 with
  | none => simp only [update,eq]
  | some j =>
    let site:=D/(2*h)*j
    have mem : site∈(update D h a b read s picked).row.sites := by
      simp only [update,eq]; split <;> exact List.mem_cons_self
    have bit:=same site mem
    change read (D/(2*h)*j)=other (D/(2*h)*j) at bit
    simp only [update,eq,bit]

private theorem finish_keeps (D n : ℕ) (read : ℕ→ℕ) (r k h : ℕ) (s : Result) :
    ∀j∈s.row.sites,j∈(finish D n read r k h s).row.sites := by
  induction r generalizing k h s with
  | zero => exact fun _ mem=>mem
  | succ r ih =>
    intro j mem
    let base:=representative h n s.row
    exact ih _ _ _ j (update_keeps D h base.1 base.2 read s (selectAt (k+2) h base.1 base.2) j mem)

private theorem finish_congr (D n : ℕ) (read other : ℕ→ℕ) (r k h : ℕ) (s : Result)
    (same : ∀j∈(finish D n read r k h s).row.sites,read j=other j) :
    finish D n read r k h s=finish D n other r k h s := by
  induction r generalizing k h s with
  | zero => rfl
  | succ r ih =>
    let u:=advance D k h n read s
    let base:=representative h n s.row
    have eq : u=advance D k h n other s:=update_congr D h base.1 base.2 read other s
      (selectAt (k+2) h base.1 base.2) (fun j mem=>same j (finish_keeps D n read r (k+1) (2*h) u j mem))
    change finish D n read r (k+1) (2*h) u=finish D n other r (k+1) (2*h) _
    rw [←eq]; exact ih _ _ u same

/-- Agreement only at the sites actually requested fixes the entire result,
including its query history and modular-inverse work. -/
theorem transcript (k n : ℕ) (read other : ℕ→ℕ)
    (same : ∀j∈(decode k n read).row.sites,read j=other j) :
    decode k n read=decode k n other := finish_congr _ _ _ _ _ _ _ _ same

theorem correct_on_trace (k : ℕ) {n p q : ℕ} (po : Odd p) (qo : Odd q) (prod : p*q≡n [MOD width k])
    (read : ℕ→ℕ) (bits : ∀j∈(decode k n read).row.sites,read j=raw (width k) p q j) :
    let s:=decode k n read
    Represents (width k) p q s.row.a s.row.b ∧ ∀j∈s.row.sites,0<j ∧ 4*j<width k := by
  rw [transcript k n read _ bits]
  exact correct k po qo prod _ fun _ _ _=>rfl

/-- At genuine distinct primes, these are the actual inclusive signed
Jacobi sums requested by the same executable entry point. -/
theorem measured (k : ℕ) {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : Odd p) (qo : Odd q) :
    let d:=width k
    let s:=decode k ((p*q)%d) (AdaptiveDyadicPair.prefixBit (p*q) d)
    Represents d p q s.row.a s.row.b ∧ ∀j∈s.row.sites,0<j ∧ 4*j<d := by
  apply correct k po qo (Nat.mod_modEq _ _).symm
  intro j _ small
  have eq:=TripledDyadicPrefix.actual (b:=j) (m:=width k) pp qp ne (by omega)
  change ((JacobiEighthParity.characterSum (p*q) (j*(p*q)/width k):ZMod 2)).val=_
  rw [eq,ZMod.val_natCast]
  exact Nat.mod_mod _ _

/-- The arithmetic on a canonical input row uses bounded products. The
candidate test at a queried numerator uses at most three final-width
operands, and the shifted gate at numerator one uses two. -/
theorem operands {D h n : ℕ} (s : AdaptiveDyadicPair.State) (room : 2*h≤D)
    (aLow : s.a<h) (bLow : s.b<h) :
    let (a,b):=representative h n s
    a<h ∧ b<2*h ∧ a*b<D^2 ∧ (a+h)*(b+h)<(2*D)^2 ∧
      ∀j<2*h,j*(a*b)<D^3 := by
  let a:=(representative h n s).1
  let b:=(representative h n s).2
  have al : a<h:=aLow
  have bl : b<2*h:=by
    change (if s.a*s.b%(2*h)=n%(2*h) then s.b else s.b+h)<2*h
    split_ifs <;> omega
  have dp : 0<D:=by omega
  have ab : a*b<D^2:=by
    rw [pow_two]; exact Nat.mul_lt_mul_of_le_of_lt (by omega) (by omega) dp
  refine ⟨al,bl,ab,?_,?_⟩
  · rw [pow_two]
    exact Nat.mul_lt_mul_of_le_of_lt (by change a+h≤2*D; omega) (by change b+h<2*D; omega) (by omega)
  · intro j jl
    rw [show D^3=D*D^2 by ring]
    exact Nat.mul_lt_mul_of_le_of_lt (by omega) ab dp

/-- At width 64 the arithmetic selector uses site fourteen in place of
site six, and both obtain the same canonical row. -/
theorem control :
    let w:=raw 64 5 7
    let direct:=decode 4 35 w
    let scan:=AdaptiveDyadicPair.decode 4 35 w
    (direct.row.a,direct.row.b,direct.row.sites,direct.inverseTests)=(57,59,[5,14,12],15) ∧
    (scan.a%64,scan.b%64,scan.sites)=(57,59,[5,6,12]) := by decide +kernel

/-- Two chosen primes give the long first-difference pair at width 8192.
The floor formula permits the decoder run to be checked without scanning the
hundreds of millions of Jacobi positions in the corresponding direct sum. -/
theorem long_control : Nat.Prime 40961 ∧ Nat.Prime 32771 ∧
    let s:=decode 11 1342332931 (raw 8192 40961 32771)
    (s.row.a,s.row.b,s.row.sites.reverse,s.inverseTests) =
      (1,3,[1536,1792,1408,1472,1376,1392,1368,1372,1366,1367],85) := by
  refine ⟨by norm_num,by norm_num,?_⟩
  decide +kernel

end PrimeFactors.DirectAdaptiveDyadicPair
