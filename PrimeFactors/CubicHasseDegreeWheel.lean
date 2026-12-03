import PrimeFactors.CubicHasseDegreeMeasurement
import PrimeFactors.PrimeResidueRealization

/-! A fixed product residue allows many observable degree residues on
genuine 2,048-bit prime products in two specified size intervals. -/
noncomputable section
namespace PrimeFactors.CubicHasseDegreeWheel
open Finset CubicHasseDegreeDecoder PrimeResidueRealization
set_option exponentiation.threshold 4096
set_option maxRecDepth 4096

/-- The order words possible on the upper-inert linear branch. -/
noncomputable def words := (range 4620).filter fun d=>(2*d+1).Coprime M ∧ (2*d+1)%6=5

theorem words_card : words.card=960 := by
  classical
  let U:=(range M).filter fun b=>M.Coprime b
  let T:=U.filter fun b=>b%6=5
  let V:=U.filter fun b=>¬b%6=5
  have total:=filter_card_add_filter_neg_card_eq_card (s:=U) (fun b=>b%6=5)
  change T.card+V.card=U.card at total
  have count : U.card=1920:=wheel_totient
  have inside {b : ℕ} (h : b∈U) : b<M ∧ b.Coprime M := by
    obtain ⟨le,co⟩:=mem_filter.mp h;exact ⟨mem_range.mp le,co.symm⟩
  have swap {b : ℕ} (hb : b∈U) : M-b∈U ∧ ((M-b)%6=5 ↔ b%6≠5) := by
    obtain ⟨lt,co⟩:=inside hb
    have pos : 0<b:=by
      by_contra! h
      have eq:b=0:=by omega
      rw [eq] at co
      exact (by decide : ¬Nat.Coprime 0 M) co
    have neg : IsUnit ((M-b:ℕ):ZMod M):=by
      rw [Nat.cast_sub lt.le,ZMod.natCast_self,zero_sub];exact ((ZMod.isUnit_iff_coprime ..).mpr co).neg
    have r : b%6=1 ∨ b%6=5 := by
      have unit6 : Nat.Coprime 6 b := (co.coprime_dvd_right (by decide : 6∣M)).symm
      change Nat.gcd 6 b=1 at unit6
      rw [Nat.gcd_rec] at unit6
      have l:=Nat.mod_lt b (by decide : 0<6)
      generalize b%6=z at unit6 l ⊢
      interval_cases z <;> norm_num at unit6 ⊢
    refine ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),(ZMod.isUnit_iff_coprime ..).mp neg |>.symm⟩,?_⟩
    dsimp only [M] at lt ⊢;omega
  have same : T.card=V.card := by
    apply card_nbij' (fun b=>M-b) (fun b=>M-b)
    · intro b hb;obtain ⟨mem,c⟩:=mem_filter.mp hb;exact mem_filter.mpr ⟨(swap mem).1,fun k=>(swap mem).2.mp k c⟩
    · intro b hb;obtain ⟨mem,c⟩:=mem_filter.mp hb;exact mem_filter.mpr ⟨(swap mem).1,(swap mem).2.mpr c⟩
    · intro b hb;have := (inside (mem_filter.mp hb).1).1;omega
    · intro b hb;have := (inside (mem_filter.mp hb).1).1;omega
  have encoded : words.card=T.card := by
    apply card_nbij' (fun d=>2*d+1) (fun b=>b/2)
    · intro d hd;obtain ⟨small,unit,c⟩:=mem_filter.mp hd;have :=mem_range.mp small
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by dsimp only [M];omega),unit.symm⟩,c⟩
    · intro b hb;obtain ⟨mem,c⟩:=mem_filter.mp hb;obtain ⟨lt,unit⟩:=inside mem
      have eq : 2*(b/2)+1=b:=by omega
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp only [M] at lt;omega),by rw [eq];exact ⟨unit,c⟩⟩
    · intro d _;omega
    · intro b hb;have r:= (mem_filter.mp hb).2;change b%6=5 at r;omega
  omega

private theorem upper_order {m p q : ℕ} (pclass : p%6=5) (qclass : q%6=1)
    (qlo : 6*m<q) (qhi : q≤7*m) (plo : 7*m<p) (phi : p≤8*m) :
    order p q=(p-1)/2 := by
  have form : p=6*(p/6)+5:=by omega
  rw [piecewise form qclass (by omega),if_neg (by omega),min_eq_left (by omega)]

private theorem other_class {r b : ℕ} (hr : r<M) (ur : r.Coprime M) (ub : b.Coprime M)
    (rc : r%6=5) (bc : b%6=5) :
    ∃ a<M,a.Coprime M ∧ a%6=1 ∧ (a*b)%M=r := by
  let A:=ZMod.unitOfCoprime r ur*(ZMod.unitOfCoprime b ub)⁻¹
  let a:=(A:ZMod M).val
  have cv : (a:ZMod M)=(A:ZMod M):=ZMod.natCast_zmod_val _
  have unit : a.Coprime M := (ZMod.isUnit_iff_coprime ..).mp (cv ▸ A.isUnit)
  have prod : (a*b:ℕ)≡r [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_mul,cv]
    rw [←ZMod.coe_unitOfCoprime b ub,←Units.val_mul]
    simp [A,ZMod.coe_unitOfCoprime]
  have low : (a*b)%6=r%6:=prod.of_dvd (by decide : 6∣M)
  rw [Nat.mul_mod,bc,rc] at low
  exact ⟨a,ZMod.val_lt _,unit,by omega,Eq.trans (show (a*b)%M=r%M from prod) (Nat.mod_eq_of_lt hr)⟩

attribute [local irreducible] products through lane

/-- For *each* admissible order class there are more than 2^2000 true
products with the same specified product class modulo the entire wheel.
The published BMOR theta bound is an explicit hypothesis. -/
theorem population (bm : BMOR) {r d : ℕ} (rr : r<M) (ur : r.Coprime M) (rc : r%6=5)
    (word : d∈words) : ∃ S : Finset ℕ,2^2000<S.card ∧ ∀n∈S,
      n%M=r ∧ 2^2047≤n ∧ n<2^2048 ∧ ∃ p q : ℕ,p.Prime ∧ q.Prime ∧ p*q=n ∧
        p%6=5 ∧ q%6=1 ∧ q<p ∧ order p q%4620=d := by
  obtain ⟨small,unit,bc⟩:=mem_filter.mp word
  have short : d<4620:=mem_range.mp small
  let b:=2*d+1
  obtain ⟨a,ha,ua,ac,prod⟩:=other_class rr ur unit rc bc
  refine ⟨products a b,product_population bm ha ua (by dsimp only [b,M];omega) unit,?_⟩
  intro n hn
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rem,lo,hi⟩:=product_properties (n:=n) (a:=a) (b:=b) hn
  refine ⟨rem.trans prod,lo,hi,?_⟩
  unfold products at hn
  obtain ⟨⟨q,p⟩,mem,eq⟩:=mem_image.mp hn
  obtain ⟨Q,qa,ql,qh⟩:=(mem_lane (p:=q) (a:=a) (l:=6*B) (h:=7*B)).mp (mem_product.mp mem).1
  obtain ⟨P,pb,pl,ph⟩:=(mem_lane (p:=p) (a:=b) (l:=7*B) (h:=8*B)).mp (mem_product.mp mem).2
  have pc : p%6=5:=by rw [←Nat.mod_mod_of_dvd p (by decide : 6∣M),pb,bc]
  have qc : q%6=1:=by rw [←Nat.mod_mod_of_dvd q (by decide : 6∣M),qa,ac]
  refine ⟨p,q,P,Q,(Nat.mul_comm p q).trans eq,pc,qc,by omega,?_⟩
  rw [upper_order pc qc ql qh pl ph]
  change p%9240=2*d+1 at pb
  omega

end PrimeFactors.CubicHasseDegreeWheel
