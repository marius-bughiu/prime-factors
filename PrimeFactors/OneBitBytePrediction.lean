import PrimeFactors.AdaptiveByteFrequency

/-! # Exact success of a signed-byte prediction from one supplied bit

Fix the public product modulo a power of two and weight the ordered unit
residues uniformly. Every admissible signed byte has the same number of rows.
We allow any assignment of a Boolean to these rows. -/

namespace PrimeFactors.OneBitBytePrediction

open Finset AdaptiveByteFrequency AdaptiveByteReadings
open private PrimeFactors.AdaptiveByteFrequency.bounded PrimeFactors.AdaptiveByteFrequency.same_product
  from PrimeFactors.AdaptiveByteFrequency
open private PrimeFactors.AdaptiveByteReadings.next_congr from PrimeFactors.AdaptiveByteReadings
open private PrimeFactors.TripledDyadicPrefix.raw_reduce from PrimeFactors.TripledDyadicPrefix

/-- True or false messages within one class of signed bytes. -/
noncomputable def count {h : ℕ} (r : U h) (read : U h → Bool) (b : Bool) (s : ℕ) :=
  (univ.filter fun a : U h => output r a=s ∧ read a=b).card

/-- Correct predictions after a supplied message, with one guess per message. -/
noncomputable def score {h : ℕ} {M : Type*} (r : U h) (read : U h → M) (guess : M → ℕ) :=
  (univ.filter fun a : U h => output r a=guess (read a)).card

private theorem split_count {h : ℕ} {P : U h → Prop} [DecidablePred P] (read : U h → Bool) :
    (univ.filter fun a : U h=>P a ∧ read a=false).card +
    (univ.filter fun a : U h=>P a ∧ read a=true).card = (univ.filter P).card := by
  let F:=univ.filter fun a : U h=>P a ∧ read a=false
  let T:=univ.filter fun a : U h=>P a ∧ read a=true
  have dj : Disjoint F T := by
    refine disjoint_left.mpr fun a u v=>?_
    exact Bool.false_ne_true ((mem_filter.mp u).2.2.symm.trans (mem_filter.mp v).2.2)
  have both : F∪T=univ.filter P := by
    ext a
    simp only [F,T,mem_union,mem_filter,mem_univ,true_and]
    cases read a <;> simp
  rw [←both,card_union_of_disjoint dj]

private theorem class_total {h : ℕ} (depth : 8≤h) (r : U h) (gate : r.val.val%8=1)
    (read : U h → Bool) (s : ℕ) : count r read false s + count r read true s =
    if s∈answers r.val.val then 2^(h-3) else 0 :=
  (split_count (P:=fun a=>output r a=s) read).trans (output_count depth r gate s)

private theorem score_split {h : ℕ} (r : U h) (read : U h → Bool) (g : Bool → ℕ) :
    score r read g=count r read false (g false)+count r read true (g true) := by
  have key (b : Bool) :
      (univ.filter fun a : U h=> output r a=g (read a) ∧ read a=b) =
      (univ.filter fun a : U h=> output r a=g b ∧ read a=b) := by
    ext a; simp only [mem_filter,mem_univ,true_and]
    by_cases eq: read a=b <;> simp [eq]
  simpa only [score,count, key] using
    (split_count (P:=fun a : U h=>output r a=g (read a)) read).symm

/-- This counting bound also applies when the message depends on information
beyond the residue pair. Only an upper bound on the size of each target
fiber in the chosen population is needed. -/
theorem finite_message_bound {A M : Type*} [Fintype M] (rows : Finset A)
    (label : A → ℕ) {E : ℕ} (size : ∀ s, (rows.filter (fun a=>label a=s)).card≤E)
    (read : A → M) (guess : M → ℕ) :
    (rows.filter (fun a=>label a=guess (read a))).card ≤ Fintype.card M*E := by
  classical
  let correct:=rows.filter fun a=>label a=guess (read a)
  have row (m : M) : (correct.filter (fun a=>read a=m)).card≤E := by
    refine le_trans (card_le_card (t:=rows.filter (fun a=>label a=guess m)) ?_) (size (guess m))
    intro a ha
    obtain ⟨hit,hm⟩:=mem_filter.mp ha
    obtain ⟨inside,eq⟩:=mem_filter.mp hit
    exact mem_filter.mpr ⟨inside,hm ▸ eq⟩
  calc
    _ = ∑ m : M,(correct.filter fun a=>read a=m).card := by
      exact (sum_card_fiberwise_eq_card_filter (s:=correct) (t:=univ) (g:=read) |>.trans (by simp [correct])).symm
    _ ≤ ∑ _ : M,E := sum_le_sum fun m _=>row m
    _ = _ := by simp

/-- An alphabet of m possible messages gives at most m correct byte classes'
worth of rows, irrespective of how much work produces the message. -/
theorem message_ceiling {h : ℕ} (depth : 8≤h) (r : U h) (gate : r.val.val%8=1)
    {M : Type*} [Fintype M] (read : U h → M) (guess : M → ℕ) :
    score r read guess ≤ Fintype.card M*2^(h-3) := by
  apply finite_message_bound univ (output r) _ read guess
  intro s
  rw [output_count depth r gate]
  split <;> simp

/-- The best one-bit prediction earns E+H−L correct rows, where H and L
are the largest and smallest true-message counts and E is one class size.
The bound reaches 2E exactly when H=E and L=0. -/
theorem optimal {h : ℕ} (depth : 8≤h) (r : U h) (gate : r.val.val%8=1) (read : U h → Bool) :
    ∃ lo∈answers r.val.val, ∃ hi∈answers r.val.val,
      (∀ s∈answers r.val.val, count r read true lo≤count r read true s ∧
        count r read true s≤count r read true hi) ∧
      (∀ g : Bool → ℕ, score r read g ≤ 2^(h-3)+count r read true hi-count r read true lo) ∧
      score r read (fun b=>if b then hi else lo) = 2^(h-3)+count r read true hi-count r read true lo ∧
      (score r read (fun b=>if b then hi else lo)=2*2^(h-3) ↔
        count r read true hi=2^(h-3) ∧ count r read true lo=0) := by
  have existsByte : (answers r.val.val).Nonempty :=
    card_pos.mp (by rw [card_answers gate]; decide)
  obtain ⟨lo,hl,least⟩ := (answers r.val.val).exists_min_image (count r read true) existsByte
  obtain ⟨hi,hh,most⟩ := (answers r.val.val).exists_max_image (count r read true) existsByte
  have lower:=class_total depth r gate read lo
  have upper:=class_total depth r gate read hi
  rw [if_pos hl] at lower
  rw [if_pos hh] at upper
  have best : score r read (fun b=>if b then hi else lo) =
      2^(h-3)+count r read true hi-count r read true lo := by
    rw [score_split]; simp only [Bool.false_eq_true,if_false,if_true]; omega
  refine ⟨lo,hl,hi,hh,fun s hs=>⟨least s hs,most s hs⟩,?_,best,by rw [best]; omega⟩
  intro g
  rw [score_split]
  have low : count r read false (g false) ≤ count r read false lo := by
    have t:=class_total depth r gate read (g false)
    split_ifs at t with hg
    · have l:=least _ hg; omega
    · omega
  have high : count r read true (g true) ≤ count r read true hi := by
    by_cases hg:g true∈answers r.val.val
    · exact most _ hg
    · have t:=class_total depth r gate read (g true); rw [if_neg hg] at t; omega
  omega

/-- The arithmetic parity of the width-32 prefix with numerator j. -/
noncomputable def prefixBit {h : ℕ} (r : U h) (j : ℕ) (a : U h) : Bool :=
  decide (NinthPrefixRefinement.raw 32 a.val.val (a⁻¹*r).val.val j=1)

/-- The finite bit equals the actual Jacobi prefix parity for distinct prime
representatives of the two endings. -/
theorem prefix_measured {h : ℕ} (depth : 8≤h) (r a : U h) {p q j : ℕ}
    (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (proper : j<32)
    (pa : p≡a.val.val [MOD 2^h]) (qb : q≡(a⁻¹*r).val.val [MOD 2^h]) :
    prefixBit r j a=decide (reading (p*q) j=1) := by
  have div : 64∣2^h := pow_dvd_pow 2 (show 6≤h by omega)
  have hc:=TripledDyadicPrefix.actual pp qp ne proper
  change _ = decide (((JacobiEighthParity.characterSum (p*q) (j*(p*q)/32) : ZMod 2).val)=1)
  rw [hc,ZMod.val_natCast,Nat.mod_eq_of_lt (show TripledDyadicPrefix.raw j 32 p q<2 from Nat.mod_lt _ (by decide))]
  unfold prefixBit NinthPrefixRefinement.raw
  rw [PrimeFactors.TripledDyadicPrefix.raw_reduce (by decide : 32*2∣64) j p q,
    show p%64=a.val.val%64 from pa.of_dvd div,
    show q%64=(a⁻¹*r).val.val%64 from qb.of_dvd div,
    ←PrimeFactors.TripledDyadicPrefix.raw_reduce (by decide : 32*2∣64)]

private theorem two_codes {h : ℕ} (depth : 8≤h) (r : U h) (gate : r.val.val%8=1)
    (read : U h → Bool) (g : Bool → ℕ) (k : Fin 4) (nonzero : k.val≠0)
    (key : ∀ a : U h,output r a=g (read a) ↔ code r a=0 ∨ code r a=k.val) :
    score r read g=2*2^(h-3) := by
  let S:=fun i : ℕ=> univ.filter (fun a : U h=>code r a=i)
  have both : (univ.filter (fun a : U h=>output r a=g (read a))) = S 0 ∪ S k.val := by
    ext a; simp only [S,mem_union,mem_filter,mem_univ,true_and,key]
  have sep : Disjoint (S 0) (S k.val) := by
    refine disjoint_left.mpr fun a u v=>?_
    exact nonzero ((mem_filter.mp v).2.symm.trans (mem_filter.mp u).2)
  rw [score,both,card_union_of_disjoint sep]
  have z:=transcript_count (by omega : 5≤h) r gate (0 : Fin 4)
  have t:=transcript_count (by omega : 5≤h) r gate k
  change (S 0).card=_ at z
  change (S k.val).card=_ at t
  omega

/-- Use the 4/32 prefix and always predict a zero for the missing second
bit of the known adaptive transcript. Exactly half the rows are correct. -/
theorem first_sharp {h : ℕ} (depth : 8≤h) (r : U h) (gate : r.val.val%8=1) :
    score r (prefixBit r 4) (fun b=>value r.val.val (if b then 2 else 0))=2*2^(h-3) := by
  have inj := card_image_iff.mp
    (show ((range 4).image (value r.val.val)).card=(range 4).card by
      simpa only [card_range] using card_answers gate)
  have key (a : U h) : output r a = value r.val.val (if prefixBit r 4 a then 2 else 0) ↔
      code r a=0 ∨ code r a=2 := by
    have bound:=PrimeFactors.AdaptiveByteFrequency.bounded r a
    have other : (if prefixBit r 4 a then 2 else 0)<4 := by split <;> decide
    rw [decode_output depth r a gate]
    rw [show (value r.val.val (code r a)=value r.val.val (if prefixBit r 4 a then 2 else 0)) ↔
          code r a=(if prefixBit r 4 a then 2 else 0) from
        ⟨inj (mem_range.mpr bound) (mem_range.mpr other),congrArg (value r.val.val)⟩]
    let p:=a.val.val
    let q:=(a⁻¹*r).val.val
    let x:=NinthPrefixRefinement.raw 32 p q 4
    let y:=NinthPrefixRefinement.raw 32 p q (next (p*q) x)
    have hx : x<2:=Nat.mod_lt _ (by decide)
    have hy : y<2:=Nat.mod_lt _ (by decide)
    change (2*x+y= (if decide (x=1) then 2 else 0)) ↔ (2*x+y=0 ∨ 2*x+y=2)
    by_cases eq:x=1 <;> simp only [eq,decide_true,decide_false,Bool.false_eq_true,if_false,if_true] <;> omega
  exact two_codes depth r gate _ _ 2 (by decide) key

/-- The transcript singled out by the parity at 1/16. -/
noncomputable def flag (n : ℕ) : Fin 4 := if n%16=1 then 1 else 3

private theorem flag_congr {n m : ℕ} (same : n≡m [MOD 32]) : flag n=flag m := by
  unfold flag
  rw [show n%16=m%16 from same.of_dvd (by decide)]

/-- At every eligible product, the sixteenth-prefix bit is true on exactly
one of the four possible transcripts. -/
theorem sixteenth_class {p q : ℕ} (one : (p*q)%8=1) :
    NinthPrefixRefinement.raw 32 p q 2=1 ↔ transcript p q=(flag (p*q)).val := by
  have tab : ∀ a b : Fin 32,(a.val*b.val)%8=1 →
      (NinthPrefixRefinement.raw 32 a.val b.val 2=1 ↔
        transcript a.val b.val=(flag (a.val*b.val)).val) := by decide +kernel
  have odd:=Nat.odd_mul.mp (Nat.odd_iff.mpr (show (p*q)%2=1 by omega))
  have col (j : ℕ) : NinthPrefixRefinement.raw 32 p q j=
      NinthPrefixRefinement.raw 32 (p%32) (q%32) j :=
    DyadicParityLaneCollapse.reduce_factors (by decide) (by decide) odd.1 odd.2 j
  have prod : p*q≡(p%32)*(q%32) [MOD 32] := Nat.mul_mod p q 32
  have tr : transcript p q=transcript (p%32) (q%32) := by
    simp only [transcript,col,PrimeFactors.AdaptiveByteReadings.next_congr prod]
  rw [tr,flag_congr prod,col]
  exact tab ⟨_,Nat.mod_lt p (by decide)⟩ ⟨_,Nat.mod_lt q (by decide)⟩
    (Eq.trans (prod.of_dvd (by decide : 8∣32)).symm one)

/-- A single fixed prefix at N/16 also attains half success. When the
sixteenth bit is zero, guess the byte of transcript zero. -/
theorem sixteenth_sharp {h : ℕ} (depth : 8≤h) (r : U h) (gate : r.val.val%8=1) :
    score r (prefixBit r 2) (fun b=>value r.val.val (if b then (flag r.val.val).val else 0))=2*2^(h-3) := by
  let k:=flag r.val.val
  have nz : k.val≠0 := by dsimp [k,flag]; split <;> decide
  apply two_codes depth r gate _ _ k nz
  intro a
  let p:=a.val.val
  let q:=(a⁻¹*r).val.val
  have prod : p*q≡r.val.val [MOD 32] :=
    (PrimeFactors.AdaptiveByteFrequency.same_product r a).of_dvd (pow_dvd_pow 2 (show 5≤h by omega))
  have cls:=sixteenth_class (p:=p) (q:=q) (Eq.trans (prod.of_dvd (by decide : 8∣32)) gate)
  rw [flag_congr prod] at cls
  have bit : prefixBit r 2 a=true ↔ code r a=k.val := by
    simpa only [prefixBit,decide_eq_true_eq,code,p,q,k] using cls
  have inj := card_image_iff.mp
    (show ((range 4).image (value r.val.val)).card=(range 4).card by
      simpa only [card_range] using card_answers gate)
  rw [decode_output depth r a gate]
  by_cases b:prefixBit r 2 a=true
  · rw [if_pos b,bit.mp b]
    exact ⟨fun _=>Or.inr rfl,fun _=>rfl⟩
  · rw [if_neg b]
    have no:=mt bit.mpr b
    have eq : value r.val.val (code r a)=value r.val.val 0 ↔ code r a=0 :=
      ⟨inj (mem_range.mpr (PrimeFactors.AdaptiveByteFrequency.bounded r a)) (mem_range.mpr (by decide)),
       congrArg (value r.val.val)⟩
    rw [eq]; exact ⟨Or.inl,fun v=>v.resolve_right no⟩

/-- Independent finite seeds may select both the supplied Boolean and the
prediction rule. The weighted average has the same half ceiling. -/
theorem randomized {h : ℕ} (depth : 8≤h) (r : U h) (gate : r.val.val%8=1)
    {I : Type*} (seeds : Finset I) (w : I → ℕ) (read : I → U h → Bool) (g : I → Bool → ℕ) :
    ∑ i∈seeds,w i*score r (read i) (g i) ≤ (∑ i∈seeds,w i)*(2*2^(h-3)) := by
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (by simpa using message_ceiling depth r gate (read i) (g i))

-- Enumerate the 128 odd first endings directly, avoiding a list of unit proofs.
private noncomputable def partner (n a : ℕ) := (n*a^63)%256

private theorem partner_correct : ∀ i : Fin 128,∀ n∈([9,17] : List ℕ),
    (2*i.val+1)*partner n (2*i.val+1)%256=n := by
  intro i; simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro n (rfl|rfl)
  all_goals revert i; decide +kernel

private noncomputable def controlRow (n j i : ℕ) :=
  let a:=2*i+1
  let b:=partner n a
  (TripledDyadicPrefix.oriented (a+b),NinthPrefixRefinement.raw 32 a b j)

private noncomputable def controlTrue (n j s : ℕ) :=
  ((range 128).filter fun i=>controlRow n j i=(s,1)).card

/-- At product byte nine, the true-message populations for the four signed
bytes in ascending order. The three optimal scores are 48, 64 and 32. -/
theorem example_9 :
    ∀ j ∈ ([3,4,8] : List ℕ), ([10,58,138,250] : List ℕ).map (controlTrue 9 j)=
      (if j=3 then [0,0,0,16] else if j=4 then [0,32,0,32] else [0,0,0,0]) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro j (rfl|rfl|rfl) <;> decide +kernel

/-- The numerator 1 cannot attain half success on every public byte. At
public byte 17 the best N/32 prediction gets 32+16=48 of the 128 rows. -/
theorem example_17 : answers 17={18,34,162,210} ∧
    ([18,34,162,210] : List ℕ).map (controlTrue 17 1)=[0,0,0,16] := by
  decide +kernel

end PrimeFactors.OneBitBytePrediction
