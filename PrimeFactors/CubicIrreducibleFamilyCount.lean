import PrimeFactors.CubicIrreducibleFamily

/-! Exact finite population of partner-power matches among all irreducible
norm-one cubics. Three power kernels are disjoint after deleting the base
field, because the three Frobenius conjugates are distinct. -/
namespace PrimeFactors.CubicIrreducibleFamilyCount

open Polynomial Finset CubicIrreducibleFamily
open scoped Classical
open private cyclic_size from PrimeFactors.LucasNormExactCount
open private base_free from PrimeFactors.CubicIrreducibleFamily

variable {p : ℕ} [Fact p.Prime]

def baseSize (p : ℕ) := Nat.gcd 3 (p-1)
def gap (p q : ℕ) := (p-q)+(q-p)
def contribution (p h : ℕ) := (M p).gcd h-(baseSize p).gcd h

private theorem base_eq (p : ℕ) (pp : 0<p) : (M p).gcd (p-1)=baseSize p := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero pp.ne'
  rw [show M (k+1)=3+k*(k+3) by unfold M;ring,baseSize,show k.succ-1=k by omega,Nat.gcd_add_mul_left_left]
private theorem mpos (p : ℕ) : 0<M p := Nat.succ_pos _
private theorem bpos (p : ℕ) : 0<baseSize p:=Nat.gcd_pos_of_pos_left _ (by decide)
private theorem bdiv (p : ℕ) (pp : 0<p) : baseSize p∣M p:=base_eq p pp ▸ Nat.gcd_dvd_left ..
private theorem cop : ¬p∣M p := by
  let pp: p.Prime:=Fact.out
  intro d
  have dv : p∣p*(p+1) := dvd_mul_right .. 
  have hd : p∣p*(p+1)+1:=by simpa only [show M p=p*(p+1)+1 by unfold M;ring] using d
  exact pp.not_dvd_one ((Nat.dvd_add_right dv).mp hd)

private theorem power_gcd {u : Ext p} (a b : ℕ) : u^(a.gcd b)=1 ↔ u^a=1 ∧ u^b=1 := by
  simp only [←orderOf_dvd_iff_pow_eq_one,Nat.dvd_gcd_iff]

private theorem diff {K : Type*} [Field K] {u : K} (nz : u≠0) {a b : ℕ} (le : a≤b) :
    u^(b-a)=1 ↔ u^b=u^a := by
  have e : u^(b-a)*u^a=u^b:=by rw [←pow_add,Nat.sub_add_cancel le]
  constructor
  · intro h;rw [←e,h,one_mul]
  · intro h;apply mul_right_cancel₀ (pow_ne_zero _ nz);rw [one_mul,e,h]

private theorem base_iff {u : Ext p} (norm : u^(M p)=1) : u^(baseSize p)=1 ↔ u^p=u := by
  have nz : u≠0:=by rintro rfl;simp [zero_pow (mpos p).ne'] at norm
  rw [←base_eq p (Fact.out : p.Prime).pos,power_gcd,and_iff_right norm]
  simpa only [pow_one] using diff nz (Fact.out : p.Prime).one_lt.le

private noncomputable def points (p : ℕ) [Fact p.Prime] :=
  nthRootsFinset (M p) (1:Ext p) \ nthRootsFinset (baseSize p) (1:Ext p)
private noncomputable def branch (p : ℕ) [Fact p.Prime] (h : ℕ) :=
  (points p).filter (fun u=>u^h=1)

private theorem point_iff (u : Ext p) : u∈points p ↔ u^(M p)=1 ∧ u^p≠u := by
  rw [points,mem_sdiff,mem_nthRootsFinset (mpos p),mem_nthRootsFinset (bpos p)]
  exact and_congr_right fun h=>not_congr (base_iff h)

private theorem count_sdiff {a b : ℕ} (ap : 0<a) (bp : 0<b) (ba : b∣a) (am : a∣M p) :
    (nthRootsFinset a (1:Ext p) \ nthRootsFinset b (1:Ext p)).card=a-b := by
  have sub : nthRootsFinset b (1:Ext p) ⊆ nthRootsFinset a (1:Ext p) := by
    intro x h
    rw [mem_nthRootsFinset bp] at h;rw [mem_nthRootsFinset ap]
    obtain ⟨k,rfl⟩:=ba;rw [pow_mul,h,one_pow]
  rw [card_sdiff sub,cyclic_size (fun h=>cop (h.trans am)),cyclic_size (fun h=>cop ((h.trans ba).trans am))]

private theorem points_card : (points p).card=M p-baseSize p :=
  count_sdiff (mpos p) (bpos p) (bdiv p (Fact.out : p.Prime).pos) dvd_rfl

private theorem branch_card (h : ℕ) : (branch p h).card=contribution p h := by
  have pp: p.Prime:=Fact.out
  have pos:=Nat.gcd_pos_of_pos_left h (mpos p)
  have bp:=Nat.gcd_pos_of_pos_left h (bpos p)
  have eq : branch p h=nthRootsFinset ((M p).gcd h) (1:Ext p) \ nthRootsFinset ((baseSize p).gcd h) (1:Ext p) := by
    ext x;rw [branch,mem_filter,points,mem_sdiff,mem_sdiff,mem_nthRootsFinset (mpos p),
      mem_nthRootsFinset (bpos p),mem_nthRootsFinset pos,mem_nthRootsFinset bp,power_gcd,power_gcd]
    tauto
  rw [eq]
  exact count_sdiff pos bp (Nat.gcd_dvd_gcd_of_dvd_left _ (bdiv p pp.pos)) (Nat.gcd_dvd_left ..)

private theorem counted {S : Finset (Row p)} (sub : S⊆family p) :
    (S.biUnion roots).card=3*S.card := by
  rw [card_biUnion (fun _ hx _ hy ne=>disjoint (sub hx) (sub hy) ne)]
  calc _ = ∑ _r∈S,3 := sum_congr rfl fun r h=>three (sub h)
       _ = _ := by simp [Nat.mul_comm]

/-- Exact number of genuine irreducible monic cubics with constant −1. -/
theorem denominator : 3*(family p).card=M p-baseSize p := by
  have eq : (family p).biUnion roots=points p := by
    ext u;rw [point_iff,mem_biUnion]
    exact ⟨fun ⟨r,h,ur⟩=>⟨(parameters h ur).2.2,base_free h ur⟩,fun ⟨norm,nb⟩=>realization norm nb⟩
  rw [←counted (Subset.rfl : family p⊆family p),eq,points_card]

private theorem alternatives {q : ℕ} (qp : 0<q) {u : Ext p} (hu : u∈points p) :
    (u^(q-1)=1 ↔ u^q=u) ∧ (u^(gap p q)=1 ↔ u^q=u^p) ∧
    (u^(q+p+1)=1 ↔ u^q=(u^p)^p) := by
  have norm:=(point_iff u).mp hu |>.1
  have nz : u≠0:=by rintro rfl;simp [zero_pow (mpos p).ne'] at norm
  have fac : (u^p)^p*u^(p+1)=1:=by rwa [←pow_mul,←pow_add,show p*p+(p+1)=M p by unfold M;ring]
  refine ⟨by simpa only [pow_one] using diff nz (a:=1) qp,?_,?_⟩
  · rcases le_total p q with le|le
    · simpa only [gap,Nat.sub_eq_zero_of_le le,zero_add] using diff nz le
    · simpa only [gap,Nat.sub_eq_zero_of_le le,add_zero,eq_comm (a:=u^p) (b:=u^q)] using diff nz le
  · have eq : u^(q+p+1)=u^q*u^(p+1):=by rw [←pow_add,Nat.add_assoc]
    rw [eq,←fac]
    exact ⟨mul_right_cancel₀ (pow_ne_zero _ nz),fun e=>by rw [e]⟩

private theorem separate {q : ℕ} (qp : 0<q) {u : Ext p} (hu : u∈points p) :
    ¬(u^(q-1)=1 ∧ u^(gap p q)=1) ∧ ¬(u^(q-1)=1 ∧ u^(q+p+1)=1) ∧
      ¬(u^(gap p q)=1 ∧ u^(q+p+1)=1) := by
  obtain ⟨norm,nb⟩:=(point_iff u).mp hu
  obtain ⟨r,h,ur⟩:=realization norm nb
  obtain ⟨_,_,a,b,c⟩:=orbit h ur
  obtain ⟨i,j,k⟩:=alternatives qp hu
  rw [i,j,k]
  exact ⟨fun ⟨l,r⟩=>a (l.symm.trans r),fun ⟨l,r⟩=>b (l.symm.trans r),fun ⟨l,r⟩=>c (l.symm.trans r)⟩

/-- At every prime p and every positive exponent q, the three gcd differences
give three times the number of matching irreducible coefficient pairs.
The formula also covers q<p and q=p. -/
theorem numerator (q : ℕ) (qp : 0<q) : 3*(matching p q).card=
    contribution p (q-1)+contribution p (gap p q)+contribution p (q+p+1) := by
  let A:=branch p (q-1)
  let B:=branch p (gap p q)
  let C:=branch p (q+p+1)
  have eq : (matching p q).biUnion roots=A ∪ B ∪ C := by
    ext u
    rw [mem_biUnion]
    simp only [A,B,C,branch,mem_union,mem_filter]
    constructor
    · rintro ⟨r,hit,ur⟩
      have h:=(mem_filter.mp hit).1
      have pt:=(point_iff u).mpr ⟨(parameters h ur).2.2,base_free h ur⟩
      obtain ⟨a,b,c⟩:=alternatives qp pt
      have on:=(match_iff h ur).mp hit
      rw [(orbit h ur).1] at on
      simp only [mem_insert,mem_singleton] at on
      rcases on with eq|eq|eq
      · exact Or.inl (Or.inl ⟨pt,a.mpr eq⟩)
      · exact Or.inl (Or.inr ⟨pt,b.mpr eq⟩)
      · exact Or.inr ⟨pt,c.mpr eq⟩
    · intro h
      have pt : u∈points p:=by tauto
      obtain ⟨norm,nb⟩:=(point_iff u).mp pt
      obtain ⟨r,hr,ur⟩:=realization norm nb
      refine ⟨r,(match_iff hr ur).mpr ?_,ur⟩
      obtain ⟨a,b,c⟩:=alternatives qp pt
      rw [(orbit hr ur).1];simp only [mem_insert,mem_singleton]
      tauto
  have ab : Disjoint A B:=disjoint_left.mpr fun x a b=>(separate qp (mem_filter.mp a).1).1
    ⟨(mem_filter.mp a).2,(mem_filter.mp b).2⟩
  have ac : Disjoint A C:=disjoint_left.mpr fun x a c=>(separate qp (mem_filter.mp a).1).2.1
    ⟨(mem_filter.mp a).2,(mem_filter.mp c).2⟩
  have bc : Disjoint B C:=disjoint_left.mpr fun x b c=>(separate qp (mem_filter.mp b).1).2.2
    ⟨(mem_filter.mp b).2,(mem_filter.mp c).2⟩
  have sub : matching p q⊆family p:=filter_subset _ _
  rw [←counted (S:=matching p q) sub,eq,
    card_union_of_disjoint (disjoint_union_left.mpr ⟨ac,bc⟩),card_union_of_disjoint ab]
  exact congrArg₂ Nat.add (congrArg₂ Nat.add (branch_card _) (branch_card _)) (branch_card _)

/-- The three degrees sum to 3q when p<q. This crude upper bound is
pointwise, including adjacent distinct odd primes. -/
theorem at_most_partner {q : ℕ} (lt : p<q) : (matching p q).card≤q := by
  have bound (h : ℕ) (hp : 0<h) : contribution p h≤h :=
    (Nat.sub_le ..).trans (Nat.gcd_le_right _ hp)
  have pp: 1<p:=(Fact.out : p.Prime).one_lt
  have total:=numerator (p:=p) q (by omega)
  have a:=bound (q-1) (by omega)
  have b:=bound (gap p q) (by unfold gap;omega)
  have c:=bound (q+p+1) (by omega)
  unfold gap at total b
  omega

/-- When the partner is smaller, the three degree bounds sum to 2p+q. -/
theorem smaller_partner {q : ℕ} (two : 1<q) (lt : q<p) :
    3*(matching p q).card≤2*p+q := by
  have bound (h : ℕ) (hp : 0<h) : contribution p h≤h :=
    (Nat.sub_le ..).trans (Nat.gcd_le_right _ hp)
  have total:=numerator (p:=p) q (by omega)
  have a:=bound (q-1) (by omega)
  have b:=bound (gap p q) (by unfold gap;omega)
  have c:=bound (q+p+1) (by omega)
  unfold gap at total b
  omega

/-- Under a uniform draw among the irreducible coefficient pairs at p, a
distinct partner between 2 and 2p gives a conditional rate below 6/p.
No averaging of primes is involved. -/
theorem balanced_rate {q : ℕ} (po : 2<p) (two : 1<q) (ne : p≠q) (close : q<2*p) :
    ((matching p q).card:ℚ)/(family p).card<6/(p:ℚ) := by
  have low : p^2≤3*(family p).card := by
    have cap : baseSize p≤3:=Nat.gcd_le_left _ (by decide)
    rw [denominator];unfold M;omega
  have hi : (matching p q).card<2*p := by
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact (at_most_partner lt).trans_lt close
    · have h:=smaller_partner two lt;omega
  have pp : (0:ℚ)<p:=by exact_mod_cast (by omega : 0<p)
  have lo : (p:ℚ)^2≤3*((family p).card:ℚ):=by exact_mod_cast low
  have pos : (0:ℚ)<(family p).card:=by nlinarith only [lo,mul_self_pos.mpr pp.ne',sq (p:ℚ)]
  have cut : ((matching p q).card:ℚ)<2*(p:ℚ):=by exact_mod_cast hi
  rw [div_lt_div_iff₀ pos pp]
  nlinarith only [lo,mul_lt_mul_of_pos_right cut pp]

end PrimeFactors.CubicIrreducibleFamilyCount
