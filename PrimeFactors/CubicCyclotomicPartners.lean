import PrimeFactors.CubicIrreducibleFamily
import PrimeFactors.SquareRootPhasePopulation
import Mathlib.Tactic.ComputeDegree

/-! A pair of cyclotomic divisibilities relevant to cubic powering. They
are mutually exclusive for comparable primes, and rare at full width. -/
namespace PrimeFactors.CubicCyclotomicPartners

open Finset MixedPrefixSample CubicIrreducibleFamily
open private eligible_props prime_props from PrimeFactors.SingleBasePopulation
open private mem_primes from PrimeFactors.MixedPrefixSample
open scoped Classical
set_option exponentiation.threshold 8192
set_option maxRecDepth 4096
attribute [local irreducible] eligible primes

/-- Both directions can occur at unequal widths, for instance 3 and 13.
In the balanced band the would-be common multiple falls strictly between
two and three times the product. -/
theorem exclusive {p q : ℕ} (co : p.Coprime q) (large : 5≤p) (order : p≤q) (band : q<2*p) :
    ¬(p∣M q ∧ q∣M p) := by
  rintro ⟨pq,qp⟩
  let V:=p^2+q^2+p+q+1
  have P : p∣V:=by
    rw [show V=p*(p+1)+M q by dsimp [V,M];ring]
    exact dvd_add (dvd_mul_right ..) pq
  have Q : q∣V:=by
    rw [show V=q*(q+1)+M p by dsimp [V,M];ring]
    exact dvd_add (dvd_mul_right ..) qp
  obtain ⟨k,eq⟩:=co.mul_dvd_of_dvd_of_dvd P Q
  obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le order
  have gap : 2*d^2<p*q := by
    obtain ⟨z,hz⟩:=Nat.exists_eq_succ_of_ne_zero (show p-d≠0 by omega)
    have pp : p=d+z+1:=by omega
    rw [hd,pp]; ring_nf;omega
  have five:=Nat.mul_le_mul_right q large
  have add : 2*(p+q+1)≤p*q:=by omega
  have rec : V=2*(p*q)+d^2+p+q+1 := by dsimp [V];rw [hd];ring
  have low : (p*q)*2<(p*q)*k:=by omega
  have hi : (p*q)*k<(p*q)*3:=by omega
  have u:=Nat.lt_of_mul_lt_mul_left low
  have v:=Nat.lt_of_mul_lt_mul_left hi
  omega

/-- When the prime gap is small, both cyclotomic obstructions disappear. -/
theorem small_gap {p d : ℕ} (small : M d<p) : ¬p∣M (p+d) ∧ ¬(p+d)∣M p := by
  have qpos : 0<p+d:=by dsimp [M] at small;omega
  have pos : 0<M d:=by dsimp [M];omega
  have first : M (p+d)=p*(p+2*d+1)+M d:=by unfold M;ring
  constructor
  · rw [first,Nat.dvd_add_right (dvd_mul_right _ _)]
    intro h
    have := Nat.le_of_dvd pos h
    omega
  · intro h
    let q:=p+d
    have dl : d≤d^2+1:=by nlinarith
    have eq : M p+q*(2*d)=q*(q+1)+(d^2+1-d) := by
      have raw : M p+q*(2*d)+d=q*(q+1)+(d^2+1):=by dsimp [M,q];ring
      omega
    have move : q∣M p+q*(2*d):=dvd_add h (dvd_mul_right ..)
    rw [eq,Nat.dvd_add_right (dvd_mul_right _ _)] at move
    have nonzero : 0<d^2+1-d:=by
      have d2 : d≤d^2:=by
        cases d with
        | zero => decide
        | succ k => simpa only [sq] using Nat.le_mul_of_pos_right (k+1) (by omega : 0<k+1)
      omega
    have lower:=Nat.le_of_dvd nonzero move
    dsimp [q,M] at *;omega


/-- Possible partners in the common width interval inject into two roots
of a genuine quadratic over the prime field. -/
private theorem two_partners {p : ℕ} (hp : p∈primes) :
    (primes.filter (fun t=>p∣M t)).card≤2 := by
  have pl:=(prime_props hp).1
  letI : Fact p.Prime:=⟨(prime_props hp).2.2⟩
  let f : Polynomial (ZMod p):=Polynomial.X^2+Polynomial.X+1
  have deg : f.natDegree=2 := by dsimp [f];compute_degree; norm_num
  have nz : f≠0:=by intro e;rw [e] at deg;simp at deg
  -- Shifting the interval by X makes each representative smaller than p.
  let roots := f.roots.toFinset
  have inj : (↑primes:Set ℕ).InjOn (fun t : ℕ=>(t:ZMod p)) := by
    intro a ha b hb eq
    obtain ⟨⟨al,au⟩,_⟩:=mem_primes.mp ha
    obtain ⟨⟨bl,bu⟩,_⟩:=mem_primes.mp hb
    change (a:ZMod p)=(b:ZMod p) at eq
    have deq : ((a-X:ℕ):ZMod p)=((b-X:ℕ):ZMod p):=by
      push_cast [al,bl];rw [eq]
    have r := congrArg ZMod.val deq
    simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : a-X<p),
      Nat.mod_eq_of_lt (by omega : b-X<p)] at r
    omega
  have bound : (primes.filter (fun t=>p∣M t)).card≤roots.card := by
    apply card_le_card_of_injOn (fun t : ℕ=>(t:ZMod p))
    · intro t ht
      have z:=(ZMod.natCast_zmod_eq_zero_iff_dvd (M t) p).mpr (mem_filter.mp ht).2
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots nz).mpr
      simpa [f,M,Polynomial.IsRoot] using z
    · exact inj.mono (by intro t h;exact (mem_filter.mp h).1)
  exact bound.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq deg))

private noncomputable def bad (E : Finset (ℕ×ℕ)) :=
  E.filter fun z=>z.1∣M z.2 ∨ z.2∣M z.1

noncomputable def exceptional := bad eligible

private noncomputable def oriented (P : Finset ℕ) :=
  (P×ˢP).filter (fun z=>z.1∣M z.2)

private theorem sort_bound (E : Finset (ℕ×ℕ)) (P : Finset ℕ)
    (props : ∀z∈E, z.1∈P ∧ z.2∈P ∧ z.1<z.2) : (bad E).card≤(oriented P).card := by
  let orient (z : ℕ×ℕ) := if z.1∣M z.2 then z else z.swap
  apply card_le_card_of_injOn orient
  · intro z hz
    obtain ⟨ok,ob⟩:=mem_filter.mp hz
    obtain ⟨a,b,_⟩:=props z ok
    dsimp only [orient];split
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,by assumption⟩
    · rename_i h;exact mem_filter.mpr ⟨mem_product.mpr ⟨b,a⟩,ob.resolve_left h⟩
  · intro z hz w hw eq
    have zo:=(props z (mem_filter.mp hz).1).2.2
    have wo:=(props w (mem_filter.mp hw).1).2.2
    have a:=congrArg Prod.fst eq;have b:=congrArg Prod.snd eq
    dsimp only [orient] at a b
    split_ifs at a b with h1 h2 <;> apply Prod.ext <;> simp only [Prod.fst_swap,Prod.snd_swap] at * <;> omega

private theorem oriented_size (P : Finset ℕ) : (oriented P).card=∑p∈P,(P.filter fun t=>p∣M t).card := by
  rw [card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=P) (by intro z hz;exact (mem_product.mp (mem_filter.mp hz).1).1)]
  apply sum_congr rfl
  intro p hp
  apply card_bij (fun z _=>z.2)
  · intro z hz
    obtain ⟨h,eq⟩:=mem_filter.mp hz
    have left:=(mem_filter.mp h).2
    exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp h).1).2,eq ▸ left⟩
  · intro z hz w hw e
    exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) e
  · intro t ht;exact ⟨(p,t),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp,(mem_filter.mp ht).1⟩,(mem_filter.mp ht).2⟩,rfl⟩,rfl⟩

private theorem bound (E : Finset (ℕ×ℕ)) (P : Finset ℕ)
    (props : ∀z∈E, z.1∈P ∧ z.2∈P ∧ z.1<z.2)
    (fibers : ∀p∈P,(P.filter fun t=>p∣M t).card≤2) : (bad E).card≤P.card*2 := by
  have sum:=sum_le_sum (s:=P) fibers
  rw [sum_const,Nat.nsmul_eq_mul] at sum
  exact (sort_bound E P props).trans ((oriented_size P).trans_le sum)

private theorem total_count : exceptional.card≤primes.card*2 :=
  bound eligible primes (fun _ hz=>eligible_props hz) (fun _ hp=>two_partners hp)

attribute [local irreducible] exceptional in
private theorem scale_count (A B C : ℕ) (ab : A≤B*2) (bc : X*B<41056*C) :
    2^1006*A<C := by
  have cap : 41056*(2^1006*2)≤X:=by decide +kernel
  have pay:=Nat.mul_le_mul_right B cap
  have upper:=Nat.mul_le_mul_left 41056 (Nat.mul_le_mul_left (2^1006) ab)
  have rec : 41056*(2^1006*(B*2))=41056*(2^1006*2)*B:=by ring
  exact Nat.lt_of_mul_lt_mul_left (((upper.trans_eq rec).trans pay).trans_lt bc)

theorem rare : 2^1006*exceptional.card<eligible.card :=
  scale_count _ _ _ total_count SquareRootPhasePopulation.marginal

end PrimeFactors.CubicCyclotomicPartners
