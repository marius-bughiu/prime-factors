import PrimeFactors.GroupedDivisorPrefix
import PrimeFactors.QuotientStripLevels

/-! Consecutive proper-divisor prefixes on a common block. An integer root on
a shear level gives an actual divisor exactly when its partner is integral.
The interval quadratic method and cube-root scale are established (G. Hiary,
https://arxiv.org/abs/1408.2608, and the local QuotientStripLevels module).
The additional identity here is for the exact folded prefix difference. -/

namespace PrimeFactors.AdjacentPrefixLevels

open Finset ReciprocalFloorMoments

def level (D p q x : ℕ) := p*x+q*D/x

/-- The quadratic written without truncated subtraction. Over the integers this
is p*x²−c*x+q*D=0. -/
abbrev Root (D p q c x : ℕ) := p*x^2+q*D=c*x

/-- The bare quadratic implies divisibility of qD. -/
theorem scaled_product {D p q c x : ℕ} (xp : 0<x) (root : Root D p q c x) :
    p*x≤c ∧ x*(c-p*x)=q*D := by
  change p*x^2+q*D=c*x at root
  have le : p*x≤c := Nat.le_of_mul_le_mul_right
    (show p*x*x≤c*x by rw [←root]; nlinarith) xp
  refine ⟨le,?_⟩
  rw [Nat.mul_sub,Nat.mul_comm x c,←root,show x*(p*x)=p*x^2 by ring]
  omega

/-- No coprimality between x and q, or between the weights, is required. The
integer partner equals (c−px)/q. -/
theorem partner_iff {D p q c x : ℕ} (xp : 0<x) (qp : 0<q) :
    Root D p q c x ∧ q∣c-p*x ↔ ∃ y : ℕ, D=x*y ∧ c=p*x+q*y := by
  constructor
  · rintro ⟨root,⟨y,hy⟩⟩
    obtain ⟨le,prod⟩ := scaled_product xp root
    rw [hy] at prod
    refine ⟨y,(Nat.eq_of_mul_eq_mul_left qp (show q*(x*y)=q*D by
      calc q*(x*y)=x*(q*y) := by ring
           _ = q*D := prod)).symm,by omega⟩
  · rintro ⟨y,rfl,rfl⟩
    refine ⟨by unfold Root; ring,?_⟩
    simp

theorem root_iff {D p q c x : ℕ} (xp : 0<x) (qp : 0<q) :
    Root D p q c x ∧ q∣c-p*x ↔ x∣D ∧ c=level D p q x := by
  rw [partner_iff xp qp]
  constructor
  · rintro ⟨y,rfl,rfl⟩
    refine ⟨dvd_mul_right ..,?_⟩
    simp [level,show q*(x*y)=x*(q*y) by ring,Nat.mul_div_cancel_left _ xp]
  · rintro ⟨⟨y,rfl⟩,rfl⟩
    exact ⟨y,rfl,by simp [level,show q*(x*y)=x*(q*y) by ring,Nat.mul_div_cancel_left _ xp]⟩

/-- In the semiprime bit band, a bare quadratic root already equals a true
prime whenever the shear denominator lies below the band. A proper multiple
of either prime is too large. A coordinate coprime to both must divide q. -/
theorem balanced_bare {P R L x p q c : ℕ} (hP : P.Prime) (hR : R.Prime)
    (pl : L≤P) (rl : L≤R) (xl : L≤x) (xh : x<2*L) (qp : 0<q) (small : q<L)
    (root : Root (P*R) p q c x) : x=P ∨ x=R := by
  have xp : 0<x := qp.trans_le (small.le.trans xl)
  have prod := (scaled_product xp root).2
  have divides : x∣q*(P*R) := ⟨c-p*x,prod.symm⟩
  by_cases pa : P∣x
  · exact Or.inl (Nat.eq_of_dvd_of_lt_two_mul xp.ne' pa (by omega))
  by_cases ra : R∣x
  · exact Or.inr (Nat.eq_of_dvd_of_lt_two_mul xp.ne' ra (by omega))
  have unit : x.Coprime (P*R) :=
    (hP.coprime_iff_not_dvd.mpr pa).symm.mul_right (hR.coprime_iff_not_dvd.mpr ra).symm
  have le := Nat.le_of_dvd qp (unit.dvd_of_dvd_mul_right divides)
  omega

set_option exponentiation.threshold 8192 in
/-- Consequently the congruence gate is automatic for the entire promised
1024-bit semiprime coordinate band at every scheduled denominator. The exact
quadratic equality still must be checked on rounded candidates. -/
theorem full_size_bare {P R x p q c : ℕ} (hP : P.Prime) (hR : R.Prime)
    (pl : 2^1023≤P) (rl : 2^1023≤R) (xl : 2^1023≤x) (xh : x<2^1024)
    (qp : 0<q) (small : q≤2^340) (root : Root (P*R) p q c x) :
    (x=P ∨ x=R) ∧ q∣c-p*x := by
  have small' : q<2^1023 :=
    small.trans_lt (by decide +kernel : (2^340:ℕ)<2^1023)
  have upper := xh.trans_le (by decide +kernel : (2^1024:ℕ)≤2*2^1023)
  have either := balanced_bare hP hR pl rl xl upper qp small' root
  have divides : x∣P*R := either.elim (fun e => e ▸ dvd_mul_right ..) (fun e => e ▸ dvd_mul_left ..)
  obtain ⟨y,hy⟩ := divides
  have xp : 0<x := qp.trans_le (small'.le.trans xl)
  have scaled := (scaled_product xp root).2
  rw [hy] at scaled
  have partner : c-p*x=q*y := Nat.eq_of_mul_eq_mul_left xp (by
    calc x*(c-p*x) = q*(x*y) := scaled
         _ = x*(q*y) := by ring)
  exact ⟨either,⟨y,partner⟩⟩

/-- Two quadratic-formula candidates before checking exactness and integrality.
The finite set deduplicates a repeated root. -/
noncomputable def candidates (D p q c : ℕ) : Finset ℕ :=
  let r := (c^2-4*p*q*D).sqrt
  {(c-r)/(2*p),(c+r)/(2*p)}

theorem root_mem {D p q c x : ℕ} (pp : 0<p) (root : Root D p q c x) :
    x∈candidates D p q c := by
  let t := (2*(p:ℤ)*x-c).natAbs
  have r : (p:ℤ)*x^2+q*(D:ℤ)=c*(x:ℤ) := by exact_mod_cast root
  have sq : (c:ℤ)^2=(t:ℤ)^2+4*p*q*D := by
    dsimp [t]
    rw [Int.natCast_natAbs,sq_abs]
    linear_combination -4*(p:ℤ)*r
  have cert : c^2=t^2+4*p*q*D := by exact_mod_cast sq
  have rt : (c^2-4*p*q*D).sqrt=t := by rw [cert,Nat.add_sub_cancel,Nat.sqrt_eq']
  simp only [candidates,rt,mem_insert,mem_singleton]
  have den : 0<2*p := by omega
  by_cases side : (0:ℤ)≤2*(p:ℤ)*x-c
  · have rel : (t:ℤ)=2*(p:ℤ)*x-c := by dsimp [t]; rw [Int.natCast_natAbs,abs_of_nonneg side]
    have nat : c+t=2*p*x := by exact_mod_cast (show (c:ℤ)+t=2*p*x by omega)
    exact Or.inr (by rw [nat,Nat.mul_div_cancel_left _ den])
  · have rel : (t:ℤ)=c-2*(p:ℤ)*x := by dsimp [t]; rw [Int.natCast_natAbs,abs_of_neg (by omega)]; omega
    have nat : c=2*p*x+t := by exact_mod_cast (show (c:ℤ)=2*p*x+t by omega)
    have diff : c-t=2*p*x := by omega
    exact Or.inl (by rw [diff,Nat.mul_div_cancel_left _ den])

/-- The region only filters the two explicit candidates. -/
noncomputable def accepted (D p q c : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (candidates D p q c).filter fun x => x∈S ∧ Root D p q c x ∧ q∣c-p*x

theorem candidates_card (D p q c : ℕ) : (candidates D p q c).card≤2 := by
  unfold candidates
  exact (card_insert_le ..).trans (by simp)

theorem accepted_card (D p q c : ℕ) (S : Finset ℕ) : (accepted D p q c S).card≤2 :=
  (card_le_card (filter_subset ..)).trans (candidates_card ..)

theorem accepted_eq {D p q c : ℕ} {S : Finset ℕ} (pp : 0<p) (qp : 0<q)
    (pos : ∀ x∈S, 0<x) :
    accepted D p q c S = S.filter (fun x => x∣D ∧ c=level D p q x) := by
  ext x
  simp only [accepted,mem_filter]
  constructor
  · rintro ⟨_,hx,h⟩
    exact ⟨hx,(root_iff (pos x hx) qp).mp h⟩
  · rintro ⟨hx,h⟩
    have ok := (root_iff (pos x hx) qp).mpr h
    exact ⟨root_mem pp ok.1,hx,ok⟩

set_option exponentiation.threshold 8192 in
/-- For the promised inputs and the true coordinate band the generic accepted
root set can omit the linear-congruence test. -/
theorem full_size_accepted {P R p q c : ℕ} {S : Finset ℕ} (hP : P.Prime) (hR : R.Prime)
    (pl : 2^1023≤P) (rl : 2^1023≤R) (qp : 0<q) (small : q≤2^340)
    (region : ∀ x∈S, 2^1023≤x ∧ x<2^1024) :
    accepted (P*R) p q c S =
      (candidates (P*R) p q c).filter (fun x => x∈S ∧ Root (P*R) p q c x) := by
  ext x
  simp only [accepted,mem_filter]
  constructor
  · rintro ⟨inCap,hx,root,_⟩
    exact ⟨inCap,hx,root⟩
  · rintro ⟨inCap,hx,root⟩
    have b := region x hx
    exact ⟨inCap,hx,root,(full_size_bare hP hR pl rl b.1 b.2 qp small root).2⟩

/-- On a row present at both degrees, a jump occurs exactly at a divisor.
Both orderings are present when the bounded region is below the new diagonal. -/
theorem row_jump {D x : ℕ} (dp : 0<D) :
    twiceRow x (D/x:ℕ) - twiceRow x ((D-1)/x:ℕ) =
      if x∣D then 2*((x:ℤ)+(D/x:ℕ)) else 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero dp.ne'
  change twiceRow x ((n+1)/x:ℕ) - twiceRow x (n/x:ℕ) = if x∣n+1 then 2*((x:ℤ)+((n+1)/x:ℕ)) else 0
  by_cases hit : x∣n+1
  · rw [if_pos hit,Nat.succ_div_of_dvd hit]
    push_cast
    unfold twiceRow
    ring
  · rw [if_neg hit,Nat.succ_div_of_not_dvd hit,sub_self]

/-- Unlike an existing row, the new diagonal of a square D=x² occurs just
once. Its doubled weight is 2x. -/
theorem diagonal {x : ℕ} (xp : 0<x) : twiceRow x ((x^2)/x:ℕ)=2*(x:ℤ) := by
  rw [pow_two,Nat.mul_div_cancel_left _ xp]
  simp [twiceRow]

/-- At a perfect square the new coordinate was absent from the previous
folded index set. Its actual new row supplies exactly the diagonal weight. -/
theorem square_edge {x : ℕ} (proper : 2≤x) :
    x∉Icc 2 (x^2-1).sqrt ∧ x∈Icc 2 (x^2).sqrt ∧
    2*(DivisorGridCutoff.row (x^2) 1 0 x:ℤ)=2*(x:ℤ) := by
  have xp : 0<x := by omega
  have now : x≤(x^2).sqrt := Nat.le_sqrt'.mpr le_rfl
  refine ⟨?_,mem_Icc.mpr ⟨proper,now⟩,(GroupedDivisorPrefix.row_formula xp now).trans (diagonal xp)⟩
  intro old
  have h := Nat.le_sqrt'.mp (mem_Icc.mp old).2
  have pos : 0<x^2 := by positivity
  omega

/-- Exact adjacent doubled mass, from the eligible quadratic roots and the
product-only level list. No evaluation of either full prefix is required. -/
theorem common_mass {D p q : ℕ} {S levels : Finset ℕ} (pp : 0<p) (qp : 0<q)
    (inside : ∀ x∈S, 0<x ∧ x^2<D) (covers : ∀ x∈S, level D p q x∈levels) :
    (∑ x ∈ S, 2*((DivisorGridCutoff.row D 1 0 x:ℤ)-(DivisorGridCutoff.row (D-1) 1 0 x:ℤ))) =
      ∑ c ∈ levels, ∑ x ∈ accepted D p q c S, 2*((x:ℤ)+(D/x:ℕ)) := by
  have pos := fun x hx => (inside x hx).1
  simp_rw [accepted_eq pp qp pos,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  have xp := pos x hx
  have prev : x≤(D-1).sqrt := Nat.le_sqrt'.mpr (by have := (inside x hx).2; omega)
  have now : x≤D.sqrt := prev.trans (Nat.sqrt_le_sqrt (Nat.sub_le ..))
  rw [mul_sub,GroupedDivisorPrefix.row_formula xp now,GroupedDivisorPrefix.row_formula xp prev,
    row_jump (by have := (inside x hx).2; omega)]
  by_cases hit : x∣D
  · simp [hit,covers x hx]
  · simp [hit]


/-- The mathematical levels of a scheduled block, independent of its
factorization. A truncated common region inherits the same four levels. -/
theorem scheduled_levels {D T j i : ℕ} (tp : 0<T) (cap : D≤T^3)
    (active : (ReciprocalPrefixBlocks.start T j i)^2 ≤ D) :
    let A := ReciprocalPrefixBlocks.start T j i
    ∃ p q b : ℕ, 0<p ∧ 0<q ∧ q≤2^j ∧
      ∀ h<2^j, level D p q (A+h)∈Icc b (b+3) := by
  let A := ReciprocalPrefixBlocks.start T j i
  have ap : 0<A := by dsimp [A,ReciprocalPrefixBlocks.start]; positivity
  obtain ⟨p,q,pp,qp,small,levels⟩ := ReciprocalPrefixBlocks.scheduled tp cap active
  let u := level D p q A
  refine ⟨p,q,u-1,pp,qp,small,fun h hh => ?_⟩
  have got := levels h hh
  have left := GroupedDivisorPrefix.label D p q A
  have right := GroupedDivisorPrefix.label D p q (A+h)
  push_cast only [Nat.cast_add] at right
  change ⌊ReciprocalPrefixBlocks.shear D p q (A:ℚ)⌋-1 ≤
      ⌊ReciprocalPrefixBlocks.shear D p q ((A:ℚ)+h)⌋ ∧
    ⌊ReciprocalPrefixBlocks.shear D p q ((A:ℚ)+h)⌋ ≤
      ⌊ReciprocalPrefixBlocks.shear D p q (A:ℚ)⌋+2 at got
  rw [left,right] at got
  let v := level D p q (A+h)
  change (u:ℤ)-1≤v ∧ (v:ℤ)≤u+2 at got
  have up : 0<u := (Nat.mul_pos pp ap).trans_le (Nat.le_add_right ..)
  apply mem_Icc.mpr
  change u-1≤v ∧ v≤u-1+3
  omega

set_option exponentiation.threshold 8192 in
/-- The complete 1024-bit coordinate band is exactly one shell. No primality
assumption is needed to locate a possible factor in its unique fixed-width block. -/
theorem balanced_shell {x : ℕ} (low : 2^1023≤x) (high : x<2^1024) :
    ∃ i<2^683, ReciprocalPrefixBlocks.start (2^683) 340 i ≤ x ∧
      x < ReciprocalPrefixBlocks.start (2^683) 340 i + 2^340 := by
  let T := 2^683
  let W := 2^340
  have wp : 0<W := by decide +kernel
  have bottom : T≤x/W := (Nat.le_div_iff_mul_le wp).mpr
    ((by decide +kernel : T*W=2^1023).le.trans low)
  have top : x/W<2*T := (Nat.div_lt_iff_lt_mul wp).mpr
    (high.trans_le (by decide +kernel : 2^1024≤2*T*W))
  refine ⟨x/W-T,by change x/W-T<T; omega,?_⟩
  have start : ReciprocalPrefixBlocks.start (2^683) 340 (x/W-T)=(x/W)*W := by
    change (T+(x/W-T))*W=(x/W)*W
    rw [Nat.add_sub_of_le bottom]
  rw [start]
  exact ⟨Nat.div_mul_le_self ..,Nat.lt_div_mul_add wp⟩

set_option exponentiation.threshold 8192 in
/-- Each active block from this single shell has only four potential integer
shear levels and at most eight prefilter quadratic coordinates, allowing a
repeated root. The guaranteed whole-shell budget remains exponential in bits. -/
theorem balanced_levels {D i : ℕ} (high : D<2^2048)
    (active : (ReciprocalPrefixBlocks.start (2^683) 340 i)^2≤D) :
    let A := ReciprocalPrefixBlocks.start (2^683) 340 i
    ∃ p q b : ℕ, 0<p ∧ 0<q ∧ q≤2^340 ∧
      (Icc b (b+3)).card=4 ∧ ∀ h<2^340, level D p q (A+h) ∈ Icc b (b+3) := by
  have cap : D≤(2^683)^3 := high.le.trans (by decide +kernel : 2^2048≤((2^683)^3:ℕ))
  obtain ⟨p,q,b,pp,qp,bound,all⟩ := scheduled_levels (by decide +kernel : 0<(2^683:ℕ)) cap active
  exact ⟨p,q,b,pp,qp,bound,by rw [Nat.card_Icc]; omega,all⟩

set_option exponentiation.threshold 8192 in
/-- At most four level slots per block, across precisely the stated one-shell
index set. This counts slots only, before slope and quadratic setup. -/
theorem shell_slots : ((range (2^683)) ×ˢ (range 4)).card = 4*2^683 := by simp [Nat.mul_comm]

set_option exponentiation.threshold 8192 in
/-- Direct composition at full size: a common row region inside one active
block has its entire doubled jump supported on at most eight candidate
coordinates. The four exact-root sets replace both prefix evaluations. -/
theorem balanced_block_mass {D i : ℕ} (high : D<2^2048)
    (active : (ReciprocalPrefixBlocks.start (2^683) 340 i)^2≤D) {S : Finset ℕ}
    (common : ∀ x∈S, 0<x ∧ x^2<D)
    (place : ∀ x∈S,
      let A := ReciprocalPrefixBlocks.start (2^683) 340 i
      A≤x ∧ x<A+2^340) :
    ∃ p q b : ℕ, 0<p ∧ 0<q ∧ q≤2^340 ∧
      ((Icc b (b+3)).biUnion (candidates D p q)).card≤8 ∧
      (∑ x ∈ S, 2*((DivisorGridCutoff.row D 1 0 x:ℤ)-(DivisorGridCutoff.row (D-1) 1 0 x:ℤ))) =
        ∑ c ∈ Icc b (b+3), ∑ x ∈ accepted D p q c S, 2*((x:ℤ)+(D/x:ℕ)) := by
  let A := ReciprocalPrefixBlocks.start (2^683) 340 i
  obtain ⟨p,q,b,pp,qp,small,count,all⟩ := balanced_levels high active
  refine ⟨p,q,b,pp,qp,small,?_,common_mass pp qp common ?_⟩
  · calc
      _ ≤ ∑ c ∈ Icc b (b+3), (candidates D p q c).card := card_biUnion_le
      _ ≤ ∑ _ ∈ Icc b (b+3), 2 := sum_le_sum fun c _ => candidates_card D p q c
      _ = 8 := by simp [count]
  · intro x hx
    obtain ⟨lo,hi⟩ := place x hx
    change A≤x at lo
    change x<A+2^340 at hi
    have bound : x-A<2^340 := by omega
    have row := all (x-A) bound
    change level D p q (A+(x-A)) ∈ _ at row
    rwa [Nat.add_sub_of_le lo] at row

/-- The same actual shear level produces one true root and one false root.
The rejected coordinate 6 divides 2·45 and shares a nonunit with q=2. -/
theorem example_gate :
    Root 45 3 2 33 5 ∧ Root 45 3 2 33 6 ∧
    (2:ℕ)∣33-3*5 ∧ ¬(2:ℕ)∣33-3*6 ∧ (5:ℕ)∣45 ∧ ¬(6:ℕ)∣45 ∧
    (∑ x ∈ ({5,6}:Finset ℕ), 2*((DivisorGridCutoff.row 45 1 0 x:ℤ)-
      (DivisorGridCutoff.row 44 1 0 x:ℤ))) = 28 := by decide +kernel

/-- A genuine coordinate may also share a factor with the denominator. -/
theorem example_nonunit :
    Root 60 5 6 90 6 ∧ (6:ℕ)∣90-5*6 ∧ (6:ℕ)∣60 ∧ (6:ℕ).gcd 6=6 := by decide +kernel

end PrimeFactors.AdjacentPrefixLevels
