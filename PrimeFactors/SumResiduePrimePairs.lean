import PrimeFactors.RamifiedSumResidue
import PrimeFactors.ResidueCount
import PrimeFactors.FiniteBinCollisionPopulation
import PrimeFactors.ChebyshevPrimeSample
import PrimeFactors.PartialOrder

/-! # Complete modulus gain on actual full-width prime products

Both distinct primes come from the fixed interval 283*2^1023/200 ≤ p < 2^1024.
The elementary prime-count theorem and a collision count over unit classes give
lower bounds without any distribution hypothesis in an arithmetic progression.
-/

namespace PrimeFactors.SumResiduePrimePairs

open Finset MixedPrefixSample
open private PrimeFactors.FirstSumMenuPopulation.upper_data
  PrimeFactors.FirstSumMenuPopulation.collision_count from PrimeFactors.FirstSumMenuPopulation
open private PrimeFactors.FiniteBinCollisionPopulation.collision_bound
  PrimeFactors.FiniteBinCollisionPopulation.encode_bins
  PrimeFactors.FiniteBinCollisionPopulation.upper_eligible from PrimeFactors.FiniteBinCollisionPopulation
open scoped Classical

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
attribute [local irreducible] upperPrimes primes eligible

/-- Unordered distinct pairs; the smaller prime is stored first. -/
noncomputable def pairs (P : Finset ℕ) := P.offDiag.filter (fun z => z.1<z.2)

noncomputable def hits (P : Finset ℕ) (m : ℕ) :=
  (pairs P).filter (fun z => z.1%m=z.2%m)

private theorem member {P : Finset ℕ} {p q m : ℕ} :
    (p,q)∈hits P m ↔ p∈P ∧ q∈P ∧ p<q ∧ p ≡ q [MOD m] := by
  simp only [hits,pairs,mem_filter,mem_offDiag,Nat.ModEq]
  exact ⟨fun h => ⟨h.1.1.1,h.1.1.2.1,h.1.2,h.2⟩,
    fun ⟨a,b,lt,c⟩ => ⟨⟨⟨a,b,lt.ne⟩,lt⟩,c⟩⟩

theorem pairs_card (P : Finset ℕ) : 2*(pairs P).card=P.card*(P.card-1) := by
  let V := P.offDiag
  let lt (z : ℕ×ℕ) := z.1<z.2
  have eq : (V.filter lt).card=(V.filter fun z => ¬lt z).card := by
    apply card_nbij' Prod.swap Prod.swap
    · rintro ⟨p,q⟩ h
      obtain ⟨v,lt'⟩ := mem_filter.mp h
      obtain ⟨pm,qm,ne⟩ := mem_offDiag.mp v
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨qm,pm,ne.symm⟩,not_lt_of_ge lt'.le⟩
    · rintro ⟨p,q⟩ h
      obtain ⟨v,rev⟩ := mem_filter.mp h
      obtain ⟨pm,qm,ne⟩ := mem_offDiag.mp v
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨qm,pm,ne.symm⟩,lt_of_le_of_ne (le_of_not_gt rev) ne.symm⟩
    all_goals intro _ _; rfl
  have split := filter_card_add_filter_neg_card_eq_card (s:=V) lt
  change 2*(V.filter lt).card=_
  rw [←eq,←two_mul] at split
  rw [split]
  simp only [V,offDiag_card,Nat.mul_sub_left_distrib,Nat.mul_one]

/-- Pigeonhole with the exact unit-class count and a diagonal subtraction.
The lower bound on unordered collisions is (H²/φ(m)−H)/2 before rounding. -/
theorem collision {P : Finset ℕ} {m : ℕ} (mp : 0<m) (unit : ∀ p∈P,m.Coprime p) :
    P.card^2 ≤ m.totient*(2*(hits P m).card+P.card) := by
  let U := (range m).filter (fun a => m.Coprime a)
  have inside (p : ℕ) (hp : p∈P) : p%m∈U := by
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.mod_lt _ mp),?_⟩
    change Nat.gcd m (p%m)=1
    rw [Nat.gcd_comm,←Nat.gcd_rec]
    exact unit p hp
  obtain ⟨key,bound,same⟩ := PrimeFactors.FiniteBinCollisionPopulation.encode_bins U (fun p => p%m) P inside
  have energy := PrimeFactors.FirstSumMenuPopulation.collision_count P key U.card bound
  have cover := PrimeFactors.FiniteBinCollisionPopulation.collision_bound _ (hits P m) P key rfl
    (fun p hp q hq lt eq => member.mpr ⟨hp,hq,lt,same p hp q hq eq⟩)
  exact energy.trans (Nat.mul_le_mul_left _ cover)

attribute [local irreducible] pairs hits

/-- Every counted pair is genuine, distinct, and full-width; for any supplied
sum representative its decoder gain is the entire squarefree modulus. -/
theorem full_gain {m p q : ℕ} (sf : Squarefree m) (odd : m.Coprime 2)
    (mp : 0<m) (unit : m.Coprime (p*q)) (hit : (p,q)∈hits upperPrimes m)
    (s : ℤ) (obs : (p:ℤ)+q ≡ s [ZMOD (m:ℤ)]) :
    p.Prime ∧ q.Prime ∧ p<q ∧ (p,q)∈eligible ∧ 2^2047≤p*q ∧ p*q<2^2048 ∧
    RamifiedSumResidue.gain (p*q) m s=m ∧
    (p:ℤ)+q ≡ RamifiedSumResidue.decode (p*q) m s [ZMOD (m:ℤ)^2] := by
  obtain ⟨pm,qm,lt,res⟩ := member.mp hit
  obtain ⟨_,pl,pt,pp,_,ph⟩ := PrimeFactors.FirstSumMenuPopulation.upper_data pm
  obtain ⟨_,ql,qt,qp,_,qh⟩ := PrimeFactors.FirstSumMenuPopulation.upper_data qm
  have size : 2*X^2≤p*q := by
    have h := Nat.mul_le_mul ph qh
    nlinarith only [h,Nat.zero_le (X*X)]
  have top := Nat.mul_lt_mul_of_lt_of_le pt qt.le (by decide +kernel : 0<2*X)
  have gap : (m:ℤ)∣(p:ℤ)-q := (Nat.modEq_iff_dvd.mp res.symm)
  have gain : RamifiedSumResidue.gain (p*q) m s=m := by
    rw [RamifiedSumResidue.gain_eq_gap_gcd sf obs]
    exact Nat.gcd_eq_left (Int.natCast_dvd.mp gap)
  refine ⟨pp,qp,lt,PrimeFactors.FiniteBinCollisionPopulation.upper_eligible pm qm lt,
    (by decide +kernel : 2^2047=2*X^2) ▸ size,top.trans_eq (by decide +kernel),gain,?_⟩
  simpa only [gain,pow_two] using RamifiedSumResidue.factor_sum mp sf odd unit obs

private theorem units {m : ℕ} (mp : 0<m) (small : m<X) (p : ℕ) (hp : p∈upperPrimes) :
    m.Coprime p := by
  obtain ⟨_,pl,_,pp,_,_⟩ := PrimeFactors.FirstSumMenuPopulation.upper_data hp
  exact (pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt mp (small.trans_le pl))).symm

/-- Moduli below the smaller prime are automatically coprime to the product.
For each counted pair the observed sum therefore yields a class modulo m². -/
theorem lifted {m p q : ℕ} (sf : Squarefree m) (odd : m.Coprime 2) (mp : 0<m)
    (small : m<X) (hit : (p,q)∈hits upperPrimes m) {s : ℤ}
    (obs : (p:ℤ)+q ≡ s [ZMOD (m:ℤ)]) :
    (p:ℤ)+q ≡ RamifiedSumResidue.decode (p*q) m s [ZMOD (m:ℤ)^2] := by
  obtain ⟨pm,qm,_,_⟩ := member.mp hit
  exact (full_gain sf odd mp ((units mp small p pm).mul_right (units mp small q qm)) hit s obs).2.2.2.2.2.2.2

/-- For a known odd prime modulus, the collision itself has a product-only
two-root description. Doubling one of the two roots gives the true sum
representative for the lift, so a prefix observation is unnecessary when
testing this particular family. -/
theorem prime_root_options {m p q : ℕ} [Fact m.Prime] (odd : m≠2) (small : m<X)
    (hit : (p,q)∈hits upperPrimes m) :
    (squareRootsMod m ((p*q:ℕ):ZMod m)).card=2 ∧
    ∃ r ∈ squareRootsMod m ((p*q:ℕ):ZMod m),
      (p:ℤ)+q ≡ RamifiedSumResidue.decode (p*q) m (2*(r.val:ℤ)) [ZMOD (m:ℤ)^2] := by
  have prime : m.Prime := Fact.out
  obtain ⟨pm,_,_,same⟩ := member.mp hit
  have red := (ZMod.natCast_eq_natCast_iff p q m).mpr same
  have non : (p:ZMod m)≠0 := fun h =>
    prime.coprime_iff_not_dvd.mp (units prime.pos small p pm) ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h)
  have prod : ((p*q:ℕ):ZMod m)=(p:ZMod m)*(p:ZMod m) := by rw [Nat.cast_mul,←red]
  refine ⟨card_squareRootsMod_of_square m odd _ (prod ▸ mul_ne_zero non non) ⟨p,prod⟩,
    p,mem_filter.mpr ⟨mem_erase.mpr ⟨non,mem_univ _⟩,by rw [prod,pow_two]⟩,?_⟩
  apply lifted prime.prime.squarefree ((Nat.coprime_primes prime Nat.prime_two).mpr odd) prime.pos small hit
  apply (ZMod.intCast_eq_intCast_iff ..).mp
  push_cast
  rw [ZMod.natCast_zmod_val,←red,two_mul]

/-- Unique factorization turns these counts of sorted pairs into exactly the
same counts of distinct 2048-bit integers. -/
theorem product_count (m : ℕ) {P : Finset ℕ} (prime : ∀ p∈P, p.Prime) :
    ((hits P m).image (fun z => z.1*z.2)).card=(hits P m).card := by
  apply card_image_of_injOn
  rintro ⟨p,q⟩ h ⟨a,b⟩ k eq
  obtain ⟨pm,_,lt,_⟩ := member.mp h
  obtain ⟨am,bm,le',_⟩ := member.mp k
  obtain ⟨one,two⟩ := ordered_semiprime_pair_unique (prime a am) (prime b bm) le'.le lt.le
    (prime p pm).one_lt eq
  exact Prod.ext one two

/-- The unconditional finite Chebyshev calculation supplies more than
5·2^1009+1 primes in this fixed interval. -/
theorem supply : 5*2^1009+1<upperPrimes.card := by
  have bridge := ChebyshevPrimeSample.prime_count
  change 11*X<35500*(upperPrimes.card-1) at bridge
  have room : 35500*(5*2^1009)≤11*X := by decide +kernel
  omega

/-- An upper bound needs only an interval width. For each smaller prime the
positive difference is a multiple of m and is strictly less than X. -/
theorem interval_upper {m B : ℕ} {P : Finset ℕ} (mp : 0<m)
    (bounds : ∀ p∈P,B≤p ∧ p<2*B) :
    (hits P m).card ≤ P.card*(B/m) := by
  let code (z : ℕ×ℕ) := (z.1,(z.2-z.1)/m-1)
  have good {p q : ℕ} (h : (p,q)∈hits P m) :
      p∈P ∧ p<q ∧ m*((q-p)/m)=q-p ∧ 0<(q-p)/m ∧ (q-p)/m≤B/m := by
    obtain ⟨pm,qm,lt,eq⟩ := member.mp h
    have dm := (Nat.modEq_iff_dvd' lt.le).mp eq
    have id := Nat.mul_div_cancel' dm
    have pl := (bounds p pm).1
    have qt := (bounds q qm).2
    have pos : 0<(q-p)/m := Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt lt) dm) mp
    exact ⟨pm,lt,id,pos,Nat.div_le_div_right (by omega)⟩
  have into : Set.MapsTo code (hits P m : Set (ℕ×ℕ)) (↑(P ×ˢ range (B/m)) : Set (ℕ×ℕ)) := by
    rintro ⟨p,q⟩ h
    obtain ⟨pm,_,_,pos,cap⟩ := good h
    change (p,(q-p)/m-1)∈P ×ˢ range (B/m)
    exact mem_product.mpr ⟨pm,mem_range.mpr (by omega)⟩
  have inj : Set.InjOn code (hits P m) := by
    rintro ⟨p,q⟩ h ⟨a,b⟩ h' eq
    obtain ⟨_,pq,d,pr,_⟩ := good h
    obtain ⟨_,ab,d',pr',_⟩ := good h'
    have pa : p=a := congrArg Prod.fst eq
    subst a
    have codeEq : (q-p)/m-1=(b-p)/m-1 := congrArg Prod.snd eq
    have same : (q-p)/m=(b-p)/m := by omega
    rw [same] at d
    exact Prod.ext rfl (by omega)
  simpa only [card_product,card_range] using card_le_card_of_injOn (s:=hits P m) (t:=P ×ˢ range (B/m)) code into inj

theorem upper {m : ℕ} (mp : 0<m) :
    (hits upperPrimes m).card≤upperPrimes.card*(X/m) := by
  apply interval_upper mp
  intro p hp
  obtain ⟨_,lo,hi,_⟩ := PrimeFactors.FirstSumMenuPopulation.upper_data hp
  exact ⟨lo,hi⟩

/-- An explicit 511-bit Proth prime with a partial-order certificate. -/
def modulus : ℕ := 1813*2^500+1

theorem modulus_prime : modulus.Prime := by
  let z : ZMod modulus := 3^1813
  have half : z^(2^499) = -1 := by
    dsimp only [z]
    rw [←pow_mul]
    unfold modulus
    reduce_mod_char
  apply prime_of_partial_order_cover z (F:=2^500) (by decide +kernel) (by positivity)
    (by decide +kernel) (ps:=[2])
  · simpa only [mul_one] using Covers.cons (n:=1) 500 Nat.prime_two covers_one
  · rw [show (2:ℕ)^500=2^499*2 by decide +kernel,pow_mul,half]
    norm_num
  · intro l hl
    obtain rfl := List.mem_singleton.mp hl
    rw [show (2:ℕ)^500/2=2^499 by decide +kernel,half]
    decide +kernel

private theorem remove_diagonal {H k C : ℕ} (energy : H^2≤k*(2*C+H)) :
    H*(H-k)≤2*k*C := by
  rw [Nat.mul_sub_left_distrib,Nat.sub_le_iff_le_add]
  nlinarith only [energy]

private theorem absolute_lower {H k C A target : ℕ} (energy : H^2≤k*(2*C+H)) (supply : A≤H)
    (slack : 2*k*target<A*(A-k)) : target<C := by
  have lo := Nat.mul_le_mul supply (Nat.sub_le_sub_right supply k)
  exact Nat.lt_of_mul_lt_mul_left (slack.trans_le (lo.trans (remove_diagonal energy)))

private theorem fraction_lower {H k T C K A : ℕ} (energy : H^2≤k*(2*C+H)) (pop : 2*T=H*(H-1))
    (supply : A≤H) (kp : 0<k) (kh : k≤H) (kk : k≤K) (slack : k*K < (K-k)*A) : T<K*C := by
  have paid := slack.trans_le (Nat.mul_le_mul_left (K-k) supply)
  have decomp := congrArg (fun v => v*H) (Nat.sub_add_cancel kk)
  have sub := congrArg (fun v => K*v) (Nat.sub_add_cancel kh)
  dsimp only at decomp sub
  have lt : k*H<K*(H-k) := by nlinarith only [paid,decomp,sub]
  have sq := Nat.mul_lt_mul_of_pos_right lt (Nat.lt_of_lt_of_le kp kh)
  have base := Nat.mul_le_mul_left K (remove_diagonal energy)
  have lim := Nat.mul_le_mul_left k (Nat.mul_le_mul_left H (Nat.sub_le H 1))
  rw [←pop] at lim
  apply Nat.lt_of_mul_lt_mul_left (a:=2*k)
  nlinarith only [sq,base,lim]

private theorem fraction_upper {H C T L Q : ℕ} (hp : 0<H) (pop : 2*T=H*(H-1))
    (upper : C≤H*Q) (small : 2*L*Q<H-1) : L*C<T := by
  have paid := Nat.mul_le_mul_left (2*L) upper
  have strict := Nat.mul_lt_mul_of_pos_left small hp
  apply Nat.lt_of_mul_lt_mul_left (a:=2)
  nlinarith only [paid,strict,pop]

/-- More than 2^2018 genuine pairs collide modulo 15, representing more
than one in nine of all unordered pairs in the stated upper interval. -/
theorem fifteen : 2^2018<(hits upperPrimes 15).card ∧
    (pairs upperPrimes).card<9*(hits upperPrimes 15).card := by
  have e := collision (P:=upperPrimes) (m:=15) (by decide) (units (by decide) (by decide +kernel))
  rw [show (15:ℕ).totient=8 by decide +kernel] at e
  have H : 5*2^1009≤upperPrimes.card := by have := supply; omega
  exact ⟨absolute_lower e H (by decide +kernel),
    fraction_lower e (pairs_card _) H (by decide) ((by decide +kernel : 8≤5*2^1009).trans H)
      (by decide) (by decide +kernel)⟩

/-- The fixed 511-bit prime has more than 2^1510 full-gain pairs. The exact
sample fraction is between one in 2^511 and one in 2^497. -/
theorem large_prime :
    2^510≤modulus ∧ modulus<2^511 ∧ 2^1510<(hits upperPrimes modulus).card ∧
    (pairs upperPrimes).card<2^511*(hits upperPrimes modulus).card ∧
    2^497*(hits upperPrimes modulus).card<(pairs upperPrimes).card := by
  have mp : 0<modulus := modulus_prime.pos
  have H : 5*2^1009≤upperPrimes.card := by have := supply; omega
  have e := collision (P:=upperPrimes) mp (units mp (by decide +kernel))
  rw [Nat.totient_prime modulus_prime] at e
  have k := (by decide +kernel : modulus-1≤5*2^1009).trans H
  refine ⟨by decide +kernel,by decide +kernel,absolute_lower e H (by decide +kernel),
    fraction_lower e (pairs_card _) H (by decide +kernel) k (by decide +kernel) (by decide +kernel),?_⟩
  apply fraction_upper (by have := supply; omega) (pairs_card _) (upper mp)
  exact (by decide +kernel : 2*2^497*(X/modulus)<5*2^1009).trans_le (by have := supply; omega)

end PrimeFactors.SumResiduePrimePairs
