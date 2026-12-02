import PrimeFactors.FiniteRationalPrefixAmbiguity

/-! # Independent signs of prime residues in rational Jacobi-prefix parities

Adjoining a distinct prime removes exactly its multiples from the coprime
positions. Modulo two this gives an additive recurrence in the numerator. -/

namespace PrimeFactors.SquarefreePrefixSignSymmetry

open Finset JacobiEighthParity
open private PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit
  PrimeFactors.FiniteRationalPrefixAmbiguity.mirrored_floor
  PrimeFactors.FiniteRationalPrefixAmbiguity.twice_zero from PrimeFactors.FiniteRationalPrefixAmbiguity

private noncomputable def units (N L : ℕ) := (Ioc 0 L).filter (·.Coprime N)

private theorem character_units {N : ℕ} (nz : N≠0) (L : ℕ) :
    (characterSum N L:ZMod 2)=((units N L).card:ZMod 2) := by
  have split := filter_card_add_filter_neg_card_eq_card (s:=Ioc 0 L) (fun x=>x.Coprime N)
  have both : (units N L).card+(FractionalNonunitPrefix.nonunits N L).card=L := by
    simpa only [units,FractionalNonunitPrefix.nonunits,Nat.card_Ioc,Nat.sub_zero] using split
  have actual:=JacobiEighthParity.parity nz L
  have castEq:=congrArg (Nat.cast : ℕ→ZMod 2) both
  push_cast at castEq
  linear_combination actual-castEq

private theorem unit_sieve {N p L : ℕ} (pp : p.Prime) (cp : p.Coprime N) :
    (units (p*N) L).card+(units N (L/p)).card=(units N L).card := by
  let S:=units N L
  have rejected : S.filter (p∣·)=(units N (L/p)).image (p*·) := by
    ext x
    simp only [S,units,mem_filter,mem_Ioc,mem_image]
    constructor
    · rintro ⟨⟨⟨pos,upper⟩,cop⟩,⟨k,rfl⟩⟩
      exact ⟨k,⟨⟨Nat.pos_of_mul_pos_left pos,(Nat.le_div_iff_mul_le pp.pos).mpr (by simpa only [Nat.mul_comm] using upper)⟩,
        (Nat.coprime_mul_iff_left.mp cop).2⟩,rfl⟩
    · rintro ⟨k,⟨⟨pos,upper⟩,cop⟩,rfl⟩
      exact ⟨⟨⟨Nat.mul_pos pp.pos pos,by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le pp.pos).mp upper⟩,
        Nat.coprime_mul_iff_left.mpr ⟨cp,cop⟩⟩,dvd_mul_right ..⟩
  have kept : S.filter (fun x=>¬p∣x)=units (p*N) L := by
    ext x
    simp only [S,units,mem_filter,Nat.coprime_mul_iff_right]
    rw [show (x.Coprime p) ↔ ¬p∣x by rw [Nat.coprime_comm]; exact pp.coprime_iff_not_dvd]
    tauto
  have split:=filter_card_add_filter_neg_card_eq_card (s:=S) (p∣·)
  rw [rejected,kept,card_image_of_injective _ (fun _ _ h=>Nat.eq_of_mul_eq_mul_left pp.pos h),Nat.add_comm] at split
  exact split

/-- Inclusion-exclusion after adjoining one prime, at an inclusive rational endpoint. -/
theorem append_prime {N p : ℕ} (nz : N≠0) (pp : p.Prime) (cp : p.Coprime N) (d j : ℕ) :
    (characterSum (p*N) (j*(p*N)/d):ZMod 2)=
      (characterSum N ((j*p)*N/d):ZMod 2)+(characterSum N (j*N/d):ZMod 2) := by
  let L:=j*(p*N)/d
  have div : L/p=j*N/d := by
    dsimp only [L]
    rw [Nat.div_div_eq_div_mul,Nat.mul_comm d p,←Nat.div_div_eq_div_mul,
      show j*(p*N)=(j*N)*p by ring,Nat.mul_div_cancel _ pp.pos]
  have sieve:=unit_sieve (L:=L) pp cp
  rw [div] at sieve
  have castEq:=congrArg (Nat.cast : ℕ→ZMod 2) sieve
  push_cast at castEq
  rw [character_units (Nat.mul_ne_zero pp.ne_zero nz),character_units nz,character_units nz, Nat.mul_assoc]
  linear_combination castEq - PrimeFactors.FiniteRationalPrefixAmbiguity.twice_zero ((units N (j*N/d)).card:ZMod 2)

/-- The floor inclusion-exclusion in characteristic two for any factor list. -/
noncomputable def floors (d : ℕ) : List ℕ → ℕ → ZMod 2
  | [], j => ((j/d:ℕ):ZMod 2)
  | p::xs, j => floors d xs (j*p)+floors d xs j

private theorem coprime_prod {p : ℕ} (xs : List ℕ) (all : ∀u∈xs,p.Coprime u) :
    p.Coprime xs.prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.prod_cons,Nat.coprime_mul_iff_right]
    exact ⟨all a (by simp),ih (fun u hu=>all u (List.mem_cons_of_mem _ hu))⟩

private theorem prod_pos (xs : List ℕ) (pr : ∀p∈xs,p.Prime) : 0<xs.prod := by
  induction xs with
  | nil => decide
  | cons p xs ih =>
    exact Nat.mul_pos (pr p (by simp)).pos (ih (fun a ha=>pr a (List.mem_cons_of_mem _ ha)))

/-- Every distinct-prime product has the stated parity, including at the
empty product, arbitrary numerators and endpoints beyond a complete period. -/
theorem expansion (xs : List ℕ) (distinct : xs.Nodup) (pr : ∀p∈xs,p.Prime) (d j : ℕ) :
    (characterSum xs.prod (j*xs.prod/d):ZMod 2)=floors d xs j := by
  induction xs generalizing j with
  | nil =>
    simp only [List.prod_nil,Nat.mul_one,floors]
    rw [character_units (by decide : (1:ℕ)≠0)]
    rw [units,filter_true_of_mem (fun x _=>Nat.coprime_one_right x),Nat.card_Ioc,Nat.sub_zero]
  | cons p xs ih =>
    obtain ⟨notMem,noDup⟩:=List.nodup_cons.mp distinct
    have pp:=pr p (by simp)
    have primes (a : ℕ) (h : a∈xs):=pr a (List.mem_cons_of_mem _ h)
    have cop:=coprime_prod xs (fun a ha=>(Nat.coprime_primes pp (primes a ha)).mpr (by
      intro eq; exact notMem (eq ▸ ha)))
    rw [List.prod_cons,append_prime (prod_pos xs primes).ne' pp cop,ih noDup primes,ih noDup primes,floors]

/-- Relation on the two ends of one factor, at twice the denominator. -/
def Signed (d p q : ℕ) : Prop :=
  d.Coprime p ∧ d.Coprime q ∧ (p≡q [MOD d*2] ∨ d*2∣p+q)

private theorem site {d p q : ℕ} (dp : 0<d) (rel : Signed d p q)
    (xs : List ℕ) (nonempty : xs≠[]) (units : ∀u∈xs,d.Coprime u) (j : ℕ) :
    floors d xs (j*p)=floors d xs (j*q) := by
  induction xs generalizing j with
  | nil => contradiction
  | cons a xs ih =>
    have unit:=units a (by simp)
    have rest (u : ℕ) (hu : u∈xs) := units u (List.mem_cons_of_mem _ hu)
    have shift (x : ℕ) : j*x*a=(j*a)*x := by ring
    simp only [floors,shift]
    by_cases empty : xs=[]
    · subst xs
      simp only [floors]
      rcases rel.2.2 with same|mirror
      · rw [PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit same (j*a),
          PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit same j]
      · have fst:=PrimeFactors.FiniteRationalPrefixAmbiguity.mirrored_floor dp rel.1 mirror (j*a)
        have snd:=PrimeFactors.FiniteRationalPrefixAmbiguity.mirrored_floor dp rel.1 mirror j
        simp only [unit.dvd_mul_right] at fst
        linear_combination fst-snd-
          PrimeFactors.FiniteRationalPrefixAmbiguity.twice_zero ((j*a*q/d:ℕ):ZMod 2)+
          PrimeFactors.FiniteRationalPrefixAmbiguity.twice_zero ((j*p/d:ℕ):ZMod 2)
    · rw [ih empty rest (j*a),ih empty rest j]

private theorem head_sign {d p q : ℕ} (dp : 0<d) (rel : Signed d p q)
    (xs : List ℕ) (nonempty : xs≠[]) (units : ∀u∈xs,d.Coprime u) (j : ℕ) :
    floors d (p::xs) j=floors d (q::xs) j := by
  simp only [floors,site dp rel xs nonempty units j]

private theorem swap (d p q : ℕ) (xs : List ℕ) (j : ℕ) :
    floors d (p::q::xs) j=floors d (q::p::xs) j := by
  simp only [floors,show j*p*q=j*q*p by ring]
  abel

private theorem right_units {d : ℕ} {xs ys : List ℕ} (h : List.Forall₂ (Signed d) xs ys) :
    ∀u∈ys,d.Coprime u := by
  induction h with
  | nil => simp
  | @cons a b xs ys h tail ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl|inside
    · exact h.2.1
    · exact ih u inside

/-- Independent signs on any list of at least two unit residues leave its
entire numerator-indexed floor profile unchanged. -/
theorem invariant {d : ℕ} (dp : 0<d) {xs ys : List ℕ} (h : List.Forall₂ (Signed d) xs ys)
    (many : 2≤xs.length) (j : ℕ) : floors d xs j=floors d ys j := by
  induction h generalizing j with
  | nil => simp at many
  | @cons p q xs ys hp h ih =>
    cases h with
    | nil => simp at many
    | @cons a b as bs ha tail =>
      cases as with
      | nil =>
        cases tail
        rw [head_sign dp hp [a] (by simp) (by simpa using ha.1) j,swap d q a,
          head_sign dp ha [q] (by simp) (by simpa using hp.2.1) j,swap d b q]
      | cons a' as =>
        have rights:=right_units (List.Forall₂.cons ha tail)
        have enough : 2≤(a::a'::as).length := by simp
        have nonempty : b::bs≠[] := by simp
        change floors d (a::a'::as) (j*p)+floors d (a::a'::as) j =
          floors d (b::bs) (j*q)+floors d (b::bs) j
        rw [ih enough (j*p),ih enough j,site dp hp _ nonempty rights j]

/-- Actual products of any equal number of at least two distinct primes,
whose respective unit classes agree up to independent signs. -/
theorem actual {d : ℕ} (dp : 0<d) {xs ys : List ℕ} (h : List.Forall₂ (Signed d) xs ys)
    (many : 2≤xs.length) (left : xs.Nodup) (right : ys.Nodup)
    (lp : ∀p∈xs,p.Prime) (rp : ∀p∈ys,p.Prime) (j : ℕ) :
    (characterSum xs.prod (j*xs.prod/d):ZMod 2)=(characterSum ys.prod (j*ys.prod/d):ZMod 2) := by
  rw [expansion _ left lp,expansion _ right rp,invariant dp h many]

/-- Four actual products have the same remainder and all readings at
denominator 16. The common profile takes both bit values. -/
theorem example_four :
    (105:ℕ)%32=9 ∧ (11977:ℕ)%32=9 ∧ (12905:ℕ)%32=9 ∧ (15753:ℕ)%32=9 ∧
    (characterSum 105 0:ZMod 2)=0 ∧ (characterSum 105 (105/16):ZMod 2)=1 ∧
    ∀j : ℕ, let bit:=(characterSum 105 (j*105/16):ZMod 2)
      bit=(characterSum 11977 (j*11977/16):ZMod 2) ∧
      bit=(characterSum 12905 (j*12905/16):ZMod 2) ∧
      bit=(characterSum 15753 (j*15753/16):ZMod 2) := by
  let base : List ℕ:=[3,5,7]
  have primes : ∀p∈base,p.Prime := by simp [base]; decide
  have work (ys : List ℕ) (h : List.Forall₂ (Signed 16) base ys)
      (nd : ys.Nodup) (pr : ∀p∈ys,p.Prime) (j : ℕ) :=
    actual (by decide : 0<16) h (by decide : 2≤base.length) (by decide) nd primes pr j
  have head := expansion base (by decide) primes 16 1
  change (characterSum 105 (105/16):ZMod 2)=_ at head
  refine ⟨by decide,by decide,by decide,by decide,by simp [characterSum],head.trans (by decide),?_⟩
  intro j
  refine ⟨work [29,59,7] ?_ (by decide) ?_ j,
    work [29,5,89] ?_ (by decide) ?_ j,work [3,59,89] ?_ (by decide) ?_ j⟩
  all_goals first
    | repeat' apply List.Forall₂.cons (by unfold Signed; decide)
      exact List.Forall₂.nil
    | simp; decide

end PrimeFactors.SquarefreePrefixSignSymmetry
