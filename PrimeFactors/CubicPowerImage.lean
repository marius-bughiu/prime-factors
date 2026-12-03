import PrimeFactors.CubicPowerImageTorus
import PrimeFactors.CubicPowerPermutationReducible

/-! Exact image size of the cubic A₂ power map when the exponent divides
the cubic norm-one group and is invertible on the other two splitting types. -/
namespace PrimeFactors.CubicPowerImage

open Finset CubicIrreducibleFamily CubicFixedSpectra CubicPowerPermutation CubicPowerImageTorus
open CubicIrreducibleFamilyCount
open scoped Classical
open private base_root share from PrimeFactors.CubicPermutationTypeCoverage
open private base_free from PrimeFactors.CubicIrreducibleFamily

variable {p q : ℕ} [Fact p.Prime]

noncomputable def imageRows (p q : ℕ) [Fact p.Prime] := univ.image (powerRow (p:=p) q)
noncomputable def fiber (q : ℕ) (r : Row p) := univ.filter fun s=>powerRow q s=r

theorem roots_power (r : Row p) (e : ℕ) : roots (powerRow e r)=(roots r).image (·^e):=by
  change (spectrum (powerRow e r)).toFinset=_
  rw [spectrum_power,Multiset.toFinset_map];rfl

theorem preserves_reducible {r : Row p} (red : r∉family p) (e : ℕ) : powerRow e r∉family p := by
  obtain ⟨x,hx,fix⟩:=base_root red
  intro irr
  have y : x^e∈roots (powerRow e r):=by rw [roots_power];exact mem_image_of_mem _ hx
  exact base_free irr y (by rw [←pow_mul,Nat.mul_comm,pow_mul,fix])

private theorem inverse_exponent (co : q.Coprime (p^2-1)) :
    ∃v : ℕ, q*v ≡ 1 [MOD p^2-1] := by
  have m : 1<p^2-1:=by have low:=Nat.pow_le_pow_left (Fact.out : p.Prime).two_le 2;omega
  obtain ⟨v,h⟩:=Nat.exists_mul_emod_eq_one_of_coprime co m
  exact ⟨v,h.trans (Nat.mod_eq_of_lt m).symm⟩

private theorem restore {v : ℕ} {r : Row p} (red : r∉family p) (eq : q*v ≡ 1 [MOD p^2-1]) :
    powerRow v (powerRow q r)=r := by
  rw [power_comp]
  apply spectrum_injective
  rw [spectrum_power]
  conv_rhs => rw [←Multiset.map_id' (spectrum r)]
  apply Multiset.map_congr rfl
  intro x mem
  have m:=eq.of_dvd (reducible_order red mem)
  calc x^(q*v) = x^((q*v)%orderOf x):=(pow_mod_orderOf ..).symm
       _ = x^(1%orderOf x):=congrArg (fun t=>x^t) m
       _ = x:=by rw [pow_mod_orderOf,pow_one]

/-- Every reducible target has exactly one reducible preimage, including
the rows with repeated or triple roots. -/
theorem one_reducible (co : q.Coprime (p^2-1)) {r : Row p} (red : r∉family p) :
    ∃!s : Row p,s∉family p ∧ powerRow q s=r := by
  obtain ⟨v,inv⟩:=inverse_exponent co
  have rev : v*q ≡ 1 [MOD p^2-1]:=Nat.mul_comm q v ▸ inv
  refine ⟨powerRow v r,⟨preserves_reducible red v,restore red rev⟩,?_⟩
  rintro s ⟨sr,eq⟩
  rw [←eq];exact (restore sr inv).symm

theorem irreducible_iff (qp : q.Prime) (qm : q∣M p) {r : Row p} (irr : r∈family p) :
    r∈imageRows p q ↔ r∈subsetRows p (M p/q) := by
  have dm:=Nat.mul_div_cancel' qm
  constructor
  · intro h
    obtain ⟨s,_,P⟩:=mem_image.mp h
    have si : s∈family p:=by
      by_contra no
      exact preserves_reducible no q (P ▸ irr)
    obtain ⟨y,hy⟩:=card_pos.mp (by rw [three si];decide)
    refine mem_filter.mpr ⟨irr,y^q,?_,?_⟩
    · rw [←P,roots_power];exact mem_image_of_mem _ hy
    · rw [←pow_mul,dm];exact (parameters si hy).2.2
  · intro h
    obtain ⟨_,x,hx,xd⟩:=mem_filter.mp h
    obtain ⟨y,yq⟩:=IsAlgClosed.exists_pow_nat_eq x qp.pos
    have ynorm : y^(M p)=1:=by rwa [←dm,pow_mul,yq]
    have ynon : y^p≠y:=by intro fix;apply base_free irr hx;rw [←yq,←pow_mul,Nat.mul_comm,pow_mul,fix]
    obtain ⟨s,_,sy⟩:=realization ynorm ynon
    have powmem : x∈roots (powerRow q s):=by rw [roots_power];exact mem_image.mpr ⟨y,sy,yq⟩
    exact mem_image.mpr ⟨s,mem_univ _,share powmem hx (base_free irr hx)⟩

/-- Every missing output is irreducible. The attained irreducible outputs are exactly the indicated Frobenius orbits. -/
theorem image_eq (qp : q.Prime) (qm : q∣M p) (co : q.Coprime (p^2-1)) :
    imageRows p q=(family p)ᶜ ∪ subsetRows p (M p/q) := by
  ext r;rw [mem_union,mem_compl]
  by_cases irr : r∈family p
  · simp only [irr,not_true_eq_false,false_or];exact irreducible_iff qp qm irr
  · obtain ⟨s,hs,_⟩:=one_reducible co irr
    exact iff_of_true (mem_image.mpr ⟨s,mem_univ _,hs.2⟩) (Or.inl irr)

private theorem balance (qp : q.Prime) (large : 3<q) (qm : q∣M p) (co : q.Coprime (p^2-1)) :
    3*(imageRows p q).card+M p=3*p^2+M p/q := by
  have Mpos : 0<M p:=by unfold M;omega
  have dpos:=Nat.div_pos (Nat.le_of_dvd Mpos qm) qp.pos
  have bd:=base_div_quotient qp large qm
  have hit:=subset_count dpos (Nat.div_dvd_of_dvd qm) bd
  have all:=denominator (p:=p)
  have ss : subsetRows p (M p/q)⊆family p:=filter_subset _ _
  have split : Disjoint (family p)ᶜ (subsetRows p (M p/q)):=disjoint_left.mpr fun _ h hs=>mem_compl.mp h (ss hs)
  rw [image_eq qp qm co,card_union_of_disjoint split,card_compl,Fintype.card_prod,ZMod.card,←sq]
  have bounded := card_le_univ (family p)
  simp only [Fintype.card_prod,ZMod.card,←sq] at bounded
  have low:=Nat.le_of_dvd dpos bd
  have upper:=Nat.div_le_self (M p) q
  omega

/-- A specialization of Küçüksakallı, Theorem 4.2 (arXiv:1507.00487), for
the repository's two literal recurrence readings. -/
theorem loss (qp : q.Prime) (large : 3<q) (qm : q∣M p) (co : q.Coprime (p^2-1)) :
    p^2-(imageRows p q).card=(M p-M p/q)/3 := by
  have h:=balance qp large qm co
  have lower:=Nat.div_le_self (M p) q
  omega

/-- At two same-width primes in increasing order the image fraction is
strictly below two thirds, within 1/(6p) of it. -/
theorem near_two_thirds (qp : q.Prime) (large : 3<q) (qm : q∣M p) (co : q.Coprime (p^2-1))
    (lt : p<q) (width : q<2*p) :
    3*(imageRows p q).card<2*p^2 ∧ 4*p^2<6*(imageRows p q).card+p := by
  let d:=M p/q
  have prod : q*d=M p:=Nat.mul_div_cancel' qm
  have dp : 0<d:=Nat.div_pos (Nat.le_of_dvd (by unfold M;omega) qm) qp.pos
  have upper : d≤p:=by
    by_contra! no
    have big:=Nat.mul_le_mul (show p+1≤q from lt) (show p+1≤d from no)
    rw [prod] at big;unfold M at big;nlinarith [(Fact.out : p.Prime).pos]
  have lower : p+1<2*d:=by
    by_contra! no
    have bound:=Nat.mul_le_mul_left p no
    have more:=Nat.mul_lt_mul_of_pos_right width dp
    rw [prod] at more;unfold M at more
    nlinarith only [bound,more]
  have sum:=balance qp large qm co
  change 3*(imageRows p q).card+M p=3*p^2+d at sum
  unfold M at sum
  have po := (Fact.out : p.Prime).eq_two_or_odd
  omega

end PrimeFactors.CubicPowerImage
