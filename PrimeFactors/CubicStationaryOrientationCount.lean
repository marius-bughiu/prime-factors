import PrimeFactors.CubicDiscriminantOrientation
import PrimeFactors.CubicStationaryTranspositionCRT
import PrimeFactors.CubicCanonicalPartition

/-! The public discriminant multiplier identifies the exact mixed-orientation
population among regular stationary rows. -/
namespace PrimeFactors.CubicStationaryOrientationCount

open Finset CubicDiscriminantGate CubicDiscriminantMultiplier CubicDiscriminantOrientation
open CubicStationaryTransposition CubicStationaryTranspositionCRT CubicFixedSpectra CubicIrreducibleFamily
open CubicPowerPermutation CubicCoefficientPopulation CubicCoefficientSampling CubicReciprocalPopulation
open scoped Classical
open private matching from PrimeFactors.CubicRootPermutation
open private mem_sample from PrimeFactors.CubicReciprocalPopulation

variable {p q : ℕ} [Fact p.Prime]

private theorem separates (odd : p≠2) : (1:ZMod p)≠ -1 := by
  intro eq
  apply two_ne odd
  linear_combination eq

private theorem fixed_product {q : ℕ} {r : Row p} (hr : r∈localRows p q true) :
    Fixed (p*q) (spectrum r) := by
  have P:=own_fixed r
  have Q:=(mem_filter.mp hr).2.1
  unfold Fixed at *
  rw [←P] at Q
  simpa only [Multiset.map_map,Function.comp_def,←pow_mul] using Q.trans P

private theorem odd_sign {r : Row p} {j : ℕ} (cycle : Transposes j (spectrum r)) :
    weight r.1 r.2 j= -1 := by
  obtain ⟨x,y,z,xy,xz,yz,shape,turn,back,last⟩:=cycle
  have shape' : spectrum r=CubicRootPermutation.roots z x y:=shape.trans (by
    simp only [CubicRootPermutation.roots,add_comm,add_assoc,add_left_comm])
  exact (signs shape' xz.symm yz.symm xy j).2 ⟨last,turn,back⟩

private theorem even_or_transposition {r : Row p} {j : ℕ} (regular : (spectrum r).Nodup)
    (fixed : Fixed j (spectrum r)) : weight r.1 r.2 j=1 ∨ Transposes j (spectrum r) := by
  obtain ⟨x,y,z,shape,_,_,one⟩:=CubicFixedSpectra.triple r
  rw [shape] at regular fixed
  have distinct : x≠y ∧ x≠z ∧ y≠z := by
    simpa [CubicRootPermutation.roots,Multiset.nodup_cons,and_assoc] using regular
  obtain ⟨xy,xz,yz⟩:=distinct
  have alt (x' y' z' : Ext p) (e : spectrum r=CubicRootPermutation.roots x' y' z') (a : x'≠y')
      (b : x'≠z') (c : y'≠z') := (signs e a b c j).1
  have rearrange (a b c : Ext p) (e : CubicRootPermutation.roots x y z=CubicRootPermutation.roots a b c) :
      spectrum r=CubicRootPermutation.roots a b c := shape.trans e
  have xzy:=rearrange x z y (by simp only [CubicRootPermutation.roots,add_comm,add_assoc,add_left_comm])
  have yzx:=rearrange y z x (by simp only [CubicRootPermutation.roots,add_comm,add_assoc,add_left_comm])
  have eq:=(fixed_iff one j).mp fixed
  have raised : x^j*y^j*z^j=1:=by rw [←mul_pow,←mul_pow,one,one_pow]
  rcases matching one raised eq.1 eq.2 with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · exact Or.inl (alt _ _ _ shape xy xz yz (.inl ⟨a,b,c⟩))
  · exact Or.inr ⟨y,z,x,yz,xy.symm,xz.symm,yzx,b,c,a⟩
  · exact Or.inr ⟨x,y,z,xy,xz,yz,shape,a,b,c⟩
  · exact Or.inl (alt _ _ _ shape xy xz yz (.inr ⟨a,b,c⟩))
  · exact Or.inl (alt _ _ _ xzy xz xy yz.symm (.inr ⟨a,c,b⟩))
  · exact Or.inr ⟨x,z,y,xz,xy,yz.symm,xzy,a,c,b⟩

/-- On a stationary row of three distinct roots, only a two-cycle yields −1. -/
theorem local_sign (odd : p≠2) {r : Row p} {j : ℕ} (regular : (spectrum r).Nodup)
    (fixed : Fixed j (spectrum r)) :
    (Transposes j (spectrum r) ↔ weight r.1 r.2 j= -1) ∧
    (¬Transposes j (spectrum r) ↔ weight r.1 r.2 j=1) := by
  have dich:=even_or_transposition regular fixed
  have neg:=odd_sign (r:=r) (j:=j)
  have contrary : ¬(weight r.1 r.2 j=1 ∧ weight r.1 r.2 j= -1):=
    fun h=>separates odd (h.1.symm.trans h.2)
  tauto

/-- Every part of this filter is evaluated modulo the input n. -/
noncomputable def witnesses (n : ℕ) [NeZero n] : Finset (Row n) :=
  univ.filter (fun r => IsUnit (disc r.1 r.2) ∧ coefficientMap n r=r ∧
    weight r.1 r.2 n≠1 ∧ weight r.1 r.2 n≠ -1)

private theorem stationary_iff {n : ℕ} [NeZero n] (r : Row n) :
    r∈tested n ↔ coefficientMap n r=r := by
  simp only [tested,mem_filter,mem_univ,true_and,Observed,coefficientMap,Prod.ext_iff,
    ←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,ZMod.natCast_zmod_val]

variable [Fact q.Prime]

private theorem regular_iff_unit (co : p.Coprime q) (u : Row (p*q)) :
    u∈sample co (pool true p) (pool true q) ↔ IsUnit (disc u.1 u.2) := by
  let e:=ZMod.chineseRemainder co
  have proj : e (disc u.1 u.2)=(disc (rowCRT co u).1.1 (rowCRT co u).1.2,
    disc (rowCRT co u).2.1 (rowCRT co u).2.2):=by
    simp only [disc,map_add,map_sub,map_mul,map_pow,map_ofNat]
    rfl
  have eq : IsUnit (disc u.1 u.2) ↔ IsUnit (e (disc u.1 u.2)):=by
    exact ⟨fun h=>h.map e.toRingHom,fun h=>by simpa using h.map e.symm.toRingHom⟩
  rw [eq,proj,Prod.isUnit_iff,mem_sample]
  simp only [pool,if_true,regular_iff,isUnit_iff_ne_zero]

/-- At each component the transported weight uses the same public index n. -/
theorem weight_crt (co : p.Coprime q) (u : Row (p*q)) (j : ℕ) :
    ZMod.chineseRemainder co (weight u.1 u.2 j)=
    (weight (rowCRT co u).1.1 (rowCRT co u).1.2 j,weight (rowCRT co u).2.1 (rowCRT co u).2.2 j) := by
  let e:=ZMod.chineseRemainder co
  exact Prod.ext (map_weight ((RingHom.fst _ _).comp e.toRingHom) u.1 u.2 j)
    (map_weight ((RingHom.snd _ _).comp e.toRingHom) u.1 u.2 j)

private theorem signs_logic {A B P Q R S : Prop}
    (la : A↔P) (lb : ¬A↔Q) (ra : B↔R) (rb : ¬B↔S) :
    (¬(Q∧S) ∧ ¬(P∧R)) ↔ ¬(A↔B) := by tauto

/-- Exact equality of the countable public predicate and disagreement of the
two local permutation parities. Both primes must distinguish the signs. -/
theorem public_eq (op : p≠2) (oq : q≠2) (co : p.Coprime q) :
    witnesses (p*q)=mismatch co := by
  ext u
  simp only [witnesses,mismatch,mem_filter,mem_univ,true_and,mem_inter]
  rw [←regular_iff_unit co,←stationary_iff]
  by_cases poolU : u∈sample co (pool true p) (pool true q) <;> simp only [poolU,true_and,false_and]
  by_cases test : u∈tested (p*q) <;> simp only [test,true_and,false_and]
  have stationary : u∈sample co (localRows p q true) (localRows q p true):=by
    rw [←draws];exact mem_inter.mpr ⟨poolU,test⟩
  obtain ⟨l,r⟩:=(mem_sample ..).mp stationary
  have lsign:=local_sign op ((mem_filter.mp l).2.2 rfl) (fixed_product l)
  have rsign:=local_sign oq ((mem_filter.mp r).2.2 rfl) (fixed_product r)
  rw [Nat.mul_comm q p] at rsign
  let e:=ZMod.chineseRemainder co
  have pos : weight u.1 u.2 (p*q)=1 ↔
      weight (rowCRT co u).1.1 (rowCRT co u).1.2 (p*q)=1 ∧
      weight (rowCRT co u).2.1 (rowCRT co u).2.2 (p*q)=1:=by
    rw [←e.injective.eq_iff,show e (weight u.1 u.2 (p*q))=_ from weight_crt co u _,map_one]
    exact Prod.ext_iff
  have neg : weight u.1 u.2 (p*q)= -1 ↔
      weight (rowCRT co u).1.1 (rowCRT co u).1.2 (p*q)= -1 ∧
      weight (rowCRT co u).2.1 (rowCRT co u).2.2 (p*q)= -1:=by
    rw [←e.injective.eq_iff,show e (weight u.1 u.2 (p*q))=_ from weight_crt co u _,map_neg,map_one]
    exact Prod.ext_iff
  exact (and_congr (not_congr pos) (not_congr neg)).trans (signs_logic lsign.1 lsign.2 rsign.1 rsign.2)

theorem count (op : p≠2) (oq : q≠2) (co : p.Coprime q) :
    (witnesses (p*q)).card=2*(rows p q).card*((localRows p q true).card-(rows p q).card) := by
  rw [public_eq op oq co,CubicStationaryTranspositionCRT.count]

open MixedPrefixSample CubicCoefficientMeanBudget
open private eligible_props from PrimeFactors.SingleBasePopulation
open private mem_primes from PrimeFactors.MixedPrefixSample

set_option exponentiation.threshold 8192
attribute [local irreducible] eligible primes

/-- Uniform draw from all n² public coefficient rows. -/
noncomputable def publicRate (z : ℕ×ℕ) : ℚ :=
  if nz : z.1*z.2=0 then 0 else
    letI : NeZero (z.1*z.2):=⟨nz⟩
    ((witnesses (z.1*z.2)).card:ℚ)/((z.1*z.2:ℕ):ℚ)^2

private theorem scale (z : ℕ×ℕ) (hz : z∈eligible) :
    6*(X:ℚ)^2*((X:ℚ)*publicRate z)≤(((z.1-1).gcd (z.2-1):ℕ):ℚ)^2+42*(X:ℚ) := by
  obtain ⟨hp,hq,ord⟩:=eligible_props hz
  obtain ⟨⟨pl,pu⟩,pp⟩:=mem_primes.mp hp
  obtain ⟨⟨ql,qu⟩,qp⟩:=mem_primes.mp hq
  letI : Fact z.1.Prime:=⟨pp⟩
  letI : Fact z.2.Prime:=⟨qp⟩
  have co:=(Nat.coprime_primes pp qp).mpr ord.ne
  let N:=z.1*z.2
  let H:=(localRows z.1 z.2 true).card
  let T:=(rows z.1 z.2).card
  let g:=(z.1-1).gcd (z.2-1)
  have x3 : 3≤X:=by decide +kernel
  have xp : 0<(X:ℚ):=by exact_mod_cast (show 0<X by omega)
  have pp2 : z.1≠2:=by omega
  have qp2 : z.2≠2:=by omega
  have ok : z∈MixedPrefixSample.sample (fun _=>True):=by simpa only [eligible] using hz
  have pair : z∈ordered (fun _=>True) := (mem_filter.mp ok).1
  have full : 2*X^2≤N:=(mem_ordered.mp pair).2.2.2.1
  have np : 0<N:=Nat.mul_pos pp.pos qp.pos
  have Tcap : T≤2*X:=by
    have th:=CubicStationaryTransposition.twice_count (p:=z.1) qp.one_lt
    change 2*T+2*g=(z.1-1).gcd (z.2^2-1)+(z.2-1).gcd (z.1^2-1) at th
    have left:=Nat.gcd_le_left (z.2^2-1) (show 0<z.1-1 by omega)
    have right:=Nat.gcd_le_left (z.1^2-1) (show 0<z.2-1 by omega)
    omega
  have Hcap : 6*H≤g^2+42*X:=by
    have h:=CubicCoefficientPopulation.local_bound (p:=z.1) ord
    rw [←CubicCanonicalPartition.local_eq] at h
    change 6*H≤g^2+3*z.1+12*z.2 at h
    omega
  have w := count pp2 qp2 co
  change (witnesses N).card=2*T*(H-T) at w
  have size : (witnesses N).card≤4*X*H:=by
    rw [w]
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 Tcap) (Nat.sub_le H T)
    simpa only [show 2*(2*X)=4*X by ring] using this
  have Obs : publicRate z=((witnesses N).card:ℚ)/(N:ℚ)^2:=by
    have nonzero : z.1*z.2≠0:=np.ne'
    rw [publicRate,dif_neg nonzero]
  change 6*(X:ℚ)^2*((X:ℚ)*publicRate z)≤(g:ℚ)^2+42*(X:ℚ)
  rw [Obs,←mul_div_assoc,←mul_div_assoc,div_le_iff₀ (by exact_mod_cast Nat.pow_pos np : 0<(N:ℚ)^2)]
  have wbound : ((witnesses N).card:ℚ)≤4*(X:ℚ)*(H:ℚ):=by exact_mod_cast size
  have hbound : 6*(H:ℚ)≤(g:ℚ)^2+42*(X:ℚ):=by exact_mod_cast Hcap
  have nbound : (2*(X:ℚ)^2)^2≤(N:ℚ)^2:=by exact_mod_cast Nat.pow_le_pow_left full 2
  calc 6*(X:ℚ)^2*((X:ℚ)*(witnesses N).card) ≤ 6*(X:ℚ)^2*((X:ℚ)*(4*(X:ℚ)*(H:ℚ))):=by gcongr
       _ = (6*(H:ℚ))*(2*(X:ℚ)^2)^2:=by ring
       _ ≤ _:=by gcongr

/-- Choose uniformly a sorted pair of distinct 1024-bit primes forming
a 2048-bit product, then choose its two raw coefficients independently and
uniformly modulo that product. -/
theorem mean_lt : mean publicRate < 1/(2:ℚ)^2022 := by
  have b:=CubicCoefficientMeanBudget.budget (fun z=>(X:ℚ)*publicRate z) scale
  have scaleMean : mean (fun z=>(X:ℚ)*publicRate z)=(X:ℚ)*mean publicRate:=by
    simp only [mean,←mul_sum,mul_div_assoc]
  rw [scaleMean] at b
  have xp : 0<(X:ℚ):=by exact_mod_cast (by decide +kernel : 0<X)
  have coeff : (X:ℚ)*(1/(2:ℚ)^2022)=1/(2:ℚ)^999:=by norm_num [X]
  exact (mul_lt_mul_left xp).mp (b.trans_eq coeff.symm)

end PrimeFactors.CubicStationaryOrientationCount
