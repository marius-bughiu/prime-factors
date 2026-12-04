import PrimeFactors.PoweredOrderCounts
import PrimeFactors.OptimalShiftedPowerMultiplier

/-! Exact coverage of a menu of power tests on one shared pair of elements.
Each exponent separates precisely when it annihilates one coordinate.
Nested tests can contribute even when their kernels are nested. -/
namespace PrimeFactors.SharedMultiplierMenu

open Finset
open scoped Classical

/-- All menu entries that annihilate an element of order d. -/
noncomputable def signature (M : Finset ℕ) (d : ℕ) := M.filter (d ∣ ·)

theorem agree_iff (M : Finset ℕ) (d e : ℕ) :
    signature M d=signature M e ↔ ∀ k∈M, (d∣k ↔ e∣k) := by
  constructor
  · intro eq k hk
    simpa [signature,hk] using (show k ∈ signature M d ↔ k ∈ signature M e by rw [eq])
  · intro all
    ext k
    by_cases hk : k∈M
    · simpa [signature,hk] using all k hk
    · simp [signature,hk]

/-- Every sample is reused at every exponent. E is an optional common first power. -/
noncomputable def hits (G H : Type*) [Group G] [Group H] [Fintype G] [Fintype H]
    (E : ℕ) (M : Finset ℕ) : Finset (G×H) :=
  univ.filter (fun z => signature M (orderOf (z.1^E)) ≠ signature M (orderOf (z.2^E)))

theorem mem_hits {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    {E : ℕ} {M : Finset ℕ} {z : G×H} :
    z∈hits G H E M ↔ ∃ k∈M, ((z.1^E)^k=1 ↔ (z.2^E)^k≠1) := by
  simp only [hits,mem_filter,mem_univ,true_and,ne_eq,agree_iff,not_forall,Classical.not_imp,
    orderOf_dvd_iff_pow_eq_one]
  aesop

noncomputable def allowed (P Q : ℕ) (M : Finset ℕ) :=
  (P.divisors ×ˢ Q.divisors).filter (fun ij => signature M ij.1≠signature M ij.2)

/-- A sum over local order pairs counts each shared base once. The existing
powered-order distribution supplies both multiplicities, including E=0. -/
theorem count (G H : Type*) [Group G] [Group H] [Fintype G] [Fintype H]
    [IsCyclic G] [IsCyclic H] (E : ℕ) (M : Finset ℕ) :
    (hits G H E M).card = (Fintype.card G).gcd E * (Fintype.card H).gcd E *
      ∑ w ∈ allowed (Fintype.card G) (Fintype.card H) M,
        PoweredOrderCounts.imageMultiplicity (Fintype.card G/(Fintype.card G).gcd E) w.1 *
        PoweredOrderCounts.imageMultiplicity (Fintype.card H/(Fintype.card H).gcd E) w.2 := by
  rw [← PoweredOrderCounts.menu_scaled G H E E]
  congr 1
  ext z
  simp only [hits,allowed,mem_filter,mem_product,mem_univ,true_and,Nat.mem_divisors]
  simp [orderOf_dvd_card,Fintype.card_ne_zero]

private theorem oriented {a k b d e : ℕ} {M : Finset ℕ}
    (ak : a∣k) (kb : k∣b) (am : a∈M) (bm : b∈M) (outside : ∀ t∈M, t∣a ∨ b∣t) :
    (d∣k ∧ ¬e∣k ∧ signature M d=signature M e) ↔
      (d∣k ∧ ¬d∣a) ∧ (e∣b ∧ ¬e∣k) := by
  constructor
  · rintro ⟨dk,ek,eq⟩
    have same := (agree_iff ..).mp eq
    exact ⟨⟨dk,fun da => ek (((same a am).mp da).trans ak)⟩,
      (same b bm).mp (dk.trans kb),ek⟩
  · rintro ⟨⟨dk,da⟩,eb,ek⟩
    refine ⟨dk,ek,(agree_iff ..).mpr (fun t tm => ?_)⟩
    rcases outside t tm with low|high
    · exact ⟨fun h => False.elim (da (h.trans low)),fun h => False.elim (ek (h.trans (low.trans ak)))⟩
    · exact iff_of_true ((dk.trans kb).trans high) (eb.trans high)

private theorem fresh {a k b d e : ℕ} {M : Finset ℕ}
    (ak : a∣k) (kb : k∣b) (am : a∈M) (bm : b∈M) (outside : ∀ t∈M, t∣a ∨ b∣t) :
    (signature (insert k M) d≠signature (insert k M) e ∧ signature M d=signature M e) ↔
      ((d∣k ∧ ¬d∣a) ∧ (e∣b ∧ ¬e∣k)) ∨ ((d∣b ∧ ¬d∣k) ∧ (e∣k ∧ ¬e∣a)) := by
  have inserted : signature (insert k M) d=signature (insert k M) e ↔
      (d∣k ↔ e∣k) ∧ signature M d=signature M e := by
    simp only [agree_iff,forall_mem_insert]
  simp only [ne_eq,inserted]
  rw [← oriented ak kb am bm outside, and_comm (a:=d∣b ∧ ¬d∣k),
    ← oriented ak kb am bm outside]
  by_cases dk : d∣k <;> by_cases ek : e∣k <;> simp [dk,ek,eq_comm]

private noncomputable def kernel (G : Type*) [Group G] [Fintype G] (k : ℕ) :=
  univ.filter (fun x : G => orderOf x∣k)

private noncomputable def shell (G : Type*) [Group G] [Fintype G] (a b : ℕ) :=
  kernel G b \ kernel G a

/-- Number of elements newly killed between two neighboring exponents. -/
def increment (P a b : ℕ) := b.gcd P-a.gcd P

private theorem kernel_card (G : Type*) [Group G] [Fintype G] [IsCyclic G] (k : ℕ) :
    (kernel G k).card=k.gcd (Fintype.card G) := by
  simpa only [kernel,orderOf_dvd_iff_pow_eq_one] using FrobeniusFixedCounts.cyclic_count G k

private theorem shell_card (G : Type*) [Group G] [Fintype G] [IsCyclic G] {a b : ℕ} (dv : a∣b) :
    (shell G a b).card=increment (Fintype.card G) a b := by
  have sub : kernel G a ⊆ kernel G b := by
    intro x h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.trans dv⟩
  unfold shell increment
  have h := card_sdiff_add_card_eq_card sub
  rw [kernel_card,kernel_card] at h
  omega

private theorem mem_shell {G : Type*} [Group G] [Fintype G] {a b : ℕ} {x : G} :
    x∈shell G a b ↔ orderOf x∣b ∧ ¬orderOf x∣a := by simp [shell,kernel]

/-- Exact gain of inserting a middle exponent in an adjacent divisibility gap.
For each side the new test can be removed exactly when both displayed products vanish. -/
theorem insert_count (G H : Type*) [Group G] [Group H] [Fintype G] [Fintype H]
    [IsCyclic G] [IsCyclic H] {M : Finset ℕ} {a k b : ℕ}
    (ak : a∣k) (kb : k∣b) (am : a∈M) (bm : b∈M) (outside : ∀ t∈M, t∣a ∨ b∣t) :
    (hits G H 1 (insert k M)).card = (hits G H 1 M).card +
      increment (Fintype.card G) a k * increment (Fintype.card H) k b +
      increment (Fintype.card G) k b * increment (Fintype.card H) a k := by
  let L := shell G a k ×ˢ shell H k b
  let R := shell G k b ×ˢ shell H a k
  have same : hits G H 1 (insert k M) \ hits G H 1 M = L ∪ R := by
    ext z
    simpa only [hits,mem_sdiff,mem_filter,mem_univ,true_and,pow_one,not_not,mem_union,
      L,R,mem_product,mem_shell] using (fresh (d:=orderOf z.1) (e:=orderOf z.2) ak kb am bm outside)
  have disjoint : Disjoint L R := by
    apply disjoint_left.mpr
    intro z l r
    exact (mem_shell.mp (mem_product.mp r).1).2 (mem_shell.mp (mem_product.mp l).1).1
  have sub : hits G H 1 M ⊆ hits G H 1 (insert k M) := by
    intro z old
    obtain ⟨t,tm,h⟩ := mem_hits.mp old
    exact mem_hits.mpr ⟨t,mem_insert_of_mem tm,h⟩
  have result := card_sdiff_add_card_eq_card sub
  rw [same,card_union_of_disjoint disjoint,show L.card= _ from card_product ..,
    show R.card= _ from card_product ..,shell_card G ak,shell_card H kb,shell_card G kb,shell_card H ak] at result
  omega

/-- The extra multiplier can be deleted without changing any individual outcome
exactly when neither ordered pair of kernel shells contains any samples. -/
theorem redundant_iff (G H : Type*) [Group G] [Group H] [Fintype G] [Fintype H]
    [IsCyclic G] [IsCyclic H] {M : Finset ℕ} {a k b : ℕ}
    (ak : a∣k) (kb : k∣b) (am : a∈M) (bm : b∈M) (outside : ∀ t∈M, t∣a ∨ b∣t) :
    hits G H 1 (insert k M) = hits G H 1 M ↔
      increment (Fintype.card G) a k * increment (Fintype.card H) k b = 0 ∧
      increment (Fintype.card G) k b * increment (Fintype.card H) a k = 0 := by
  have n := insert_count G H ak kb am bm outside
  have sub : hits G H 1 M ⊆ hits G H 1 (insert k M) := by
    intro z h
    obtain ⟨t,tm,h⟩ := mem_hits.mp h
    exact mem_hits.mpr ⟨t,mem_insert_of_mem tm,h⟩
  constructor
  · intro eq
    rw [eq] at n
    omega
  · rintro ⟨_,_⟩
    exact (eq_of_subset_of_card_le sub (by omega)).symm

/-- Maximum order of an E-th power in a cyclic group of the given size. -/
def residual (P E : ℕ) := P/P.gcd E

private theorem residual_kills {G : Type*} [Group G] [Fintype G] (x : G) (E : ℕ) :
    (x^E)^(residual (Fintype.card G) E)=1 := by
  let P := Fintype.card G
  let g := P.gcd E
  have det : E*(P/g)=P*(E/g) := by
    calc E*(P/g) = ((E/g)*g)*(P/g) := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right P E)]
         _ = ((P/g)*g)*(E/g) := by ring
         _ = P*(E/g) := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left P E)]
  change (x^E)^(P/g)=1
  rw [←pow_mul,det,pow_mul,pow_card_eq_one,one_pow]

/-- Every menu fails on a pair of identities after the common first power. -/
theorem cannot_hit {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    {E : ℕ} (M : Finset ℕ) {z : G×H} (x : z.1^E=1) (y : z.2^E=1) :
    z∉hits G H E M := by
  rintro h
  obtain ⟨k,_,split⟩ := mem_hits.mp h
  simp [x,y] at split

/-- With coprime residual group sizes, just the nested multipliers 1 and r
attain the maximum possible set of successes. The second exponent uses the
first residual size; no method for choosing it blindly is assumed. -/
theorem two_hit {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (E : ℕ) (cop : (residual (Fintype.card G) E).Coprime (residual (Fintype.card H) E))
    (z : G×H) :
    z∈hits G H E {1,residual (Fintype.card G) E} ↔ ¬ (z.1^E=1 ∧ z.2^E=1) := by
  let r := residual (Fintype.card G) E
  let s := residual (Fintype.card H) E
  constructor
  · rintro h ⟨x,y⟩
    exact cannot_hit _ x y h
  · intro nontriv
    apply mem_hits.mpr
    by_cases y : z.2^E=1
    · exact ⟨1,by simp,by simp [y,show z.1^E≠1 from fun h => nontriv ⟨h,y⟩]⟩
    have yn : (z.2^E)^r≠1 := by
      intro kill
      have rd : orderOf (z.2^E)∣r := orderOf_dvd_iff_pow_eq_one.mpr kill
      have sd : orderOf (z.2^E)∣s := orderOf_dvd_iff_pow_eq_one.mpr (residual_kills z.2 E)
      exact y (orderOf_eq_one_iff.mp (Nat.dvd_one.mp (cop.gcd_eq_one ▸ Nat.dvd_gcd rd sd)))
    exact ⟨r,by simp [r],iff_of_true (residual_kills z.1 E) yn⟩

theorem two_optimal {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (M : Finset ℕ) (E : ℕ)
    (cop : (residual (Fintype.card G) E).Coprime (residual (Fintype.card H) E)) :
    hits G H E M ⊆ hits G H E {1,residual (Fintype.card G) E} := by
  intro z h
  exact (two_hit E cop z).mpr (fun ⟨x,y⟩ => cannot_hit M x y h)

/-- The unavoidable failures are exactly the product of the two first-power kernels. -/
theorem two_count (G H : Type*) [Group G] [Group H] [Fintype G] [Fintype H]
    [IsCyclic G] [IsCyclic H] (E : ℕ)
    (cop : (residual (Fintype.card G) E).Coprime (residual (Fintype.card H) E)) :
    (hits G H E {1,residual (Fintype.card G) E}).card +
      E.gcd (Fintype.card G)*E.gcd (Fintype.card H) = Fintype.card G*Fintype.card H := by
  let good := hits G H E {1,residual (Fintype.card G) E}
  have eq : univ \ good = kernel G E ×ˢ kernel H E := by
    ext z
    simp only [mem_sdiff,mem_univ,true_and,good,two_hit E cop,not_not,mem_product,
      kernel,mem_filter,orderOf_dvd_iff_pow_eq_one]
  have result := card_sdiff_add_card_eq_card (subset_univ good)
  rw [eq,card_product,card_univ,Fintype.card_prod] at result
  rw [kernel_card,kernel_card] at result
  exact (Nat.add_comm ..).trans result

open FermatPowerBirthday OptimalShiftedPowerMultiplier

/-- CRT connects the shared abstract sample to the original proper-gcd readouts. -/
theorem shifted_menu {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (lt : p<q) (M : Finset ℕ) :
    (M.biUnion (fun k => properSeeds (p*q) k)).card = (hits (ZMod p)ˣ (ZMod q)ˣ (p*q-1) M).card := by
  let e := crt (Fact.out : p.Prime) (Fact.out : q.Prime) lt.ne
  apply card_bijective e e.bijective
  intro u
  simp only [mem_biUnion,mem_hits,←pow_mul,separates lt]
  rfl

/-- For the original shifted-power problem, exactly g² unit seeds are
invisible to the two-entry menu, where g=gcd(p−1,q−1). -/
theorem shifted_two_count {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (lt : p<q) :
    (({1,side p q}:Finset ℕ).biUnion (fun k => properSeeds (p*q) k)).card + (common p q)^2 = (p-1)*(q-1) := by
  have pp := (Fact.out : p.Prime).pos
  have qp := (Fact.out : q.Prime).pos
  have A : (p-1).gcd (p*q-1)=common p q := gcd_predecessor_product pp qp
  have B : (q-1).gcd (p*q-1)=common p q := by
    rw [Nat.mul_comm p q,gcd_predecessor_product qp pp,Nat.gcd_comm]; rfl
  have cop : (residual (Fintype.card (ZMod p)ˣ) (p*q-1)).Coprime
      (residual (Fintype.card (ZMod q)ˣ) (p*q-1)) := by
    simp only [residual,ZMod.card_units,A,B]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt))
  have card := two_count (ZMod p)ˣ (ZMod q)ˣ (p*q-1) cop
  rw [shifted_menu lt]
  simpa only [ZMod.card_units,residual,A,B,Nat.gcd_comm (p*q-1) (p-1),Nat.gcd_comm (p*q-1) (q-1),
    side,pow_two] using card

theorem three_five {G p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p=3*G+1) (hq : q=5*G+1) :
    (({1,3}:Finset ℕ).biUnion (fun k => properSeeds (p*q) k)).card = 14*G^2 := by
  have pp := (Fact.out : p.Prime).one_lt
  have gp : 0<G := by omega
  have P : p-1=3*G := by omega
  have Q : q-1=5*G := by omega
  have g : common p q=G := by rw [common,P,Q,Nat.gcd_mul_right]; simp
  have c := shifted_two_count (show p<q by omega)
  rw [side,g,P,Nat.mul_div_cancel _ gp,Q] at c
  nlinarith only [c]

end PrimeFactors.SharedMultiplierMenu
