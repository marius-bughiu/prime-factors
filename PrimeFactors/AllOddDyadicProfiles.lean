import PrimeFactors.NinthPrefixExceptionalStates
import PrimeFactors.PlusGridAffineLifts

/-! # Complete dyadic profiles for arbitrary odd two-factor products

The width d is a power of two. At a fixed product modulo d, the complete
profile determines the unordered two endings up to simultaneous negation.
At twice the width the common upper bit can remain undetermined. -/

namespace PrimeFactors.AllOddDyadicProfiles

open NinthPrefixRefinement (raw Represents)
open JacobiResidueLift
open private PrimeFactors.FractionalTotientSlices.sum_quotients from PrimeFactors.FractionalTotientSlices
open private PrimeFactors.HalfIndicatorKernel.other_lift from PrimeFactors.HalfIndicatorKernel
open private PrimeFactors.NinthPrefixExceptionalStates.normalize from PrimeFactors.NinthPrefixExceptionalStates
open private PrimeFactors.JacobiResidueLift.true_pair PrimeFactors.JacobiResidueLift.shifted_ne
  from PrimeFactors.JacobiResidueLift

private theorem score {m : ℕ} (pos : 0<m) (even : 2∣m) {p q : ℕ} (po : Odd p) (qo : Odd q) (j : ℕ) :
    scaledScore m j (p%m,q%m)=((raw m p q j:ℕ):ZMod 2) := by
  rw [show raw m p q j=raw m (p%m) (q%m) j from
    DyadicParityLaneCollapse.reduce_factors pos even po qo j]
  simp [scaledScore,NinthPrefixRefinement.raw,TripledDyadicPrefix.raw,CharTwo.sub_eq_add]

private theorem upper_bit {F p q x y a b : ℕ} {g t g' t' : Bool} (h : ℕ) (f : F=2*h) (pos : 0<h)
    (four : 4∣h) (ao : Odd a) (bo : Odd b)
    (l : candidate h a b g t=(p%F,q%F)) (r : candidate h a b g' t'=(x%F,y%F))
    (prod : p*q≡x*y [MOD F]) : g=g' := by
  subst F
  have eq : product (candidate h a b g t)%(2*h)=product (candidate h a b g' t')%(2*h) := by
    rw [l,r]; exact ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)).trans
      (prod.trans ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)).symm)
  rw [candidate_product four ao bo,candidate_product four ao bo] at eq
  cases g <;> cases g' <;> simp only [Bool.toNat_false,Bool.toNat_true,Nat.mul_zero,Nat.mul_one,Nat.add_zero] at eq ⊢
  · exact (PrimeFactors.JacobiResidueLift.shifted_ne _ pos eq.symm).elim
  · exact (PrimeFactors.JacobiResidueLift.shifted_ne _ pos eq).elim

private theorem gate {k a b : ℕ} {g : Bool} (dep : 2≤k)
    (al : a<2^k) (bl : b<2^k) (ao : Odd a) (bo : Odd b)
    (equal : ∀j<2*2^k, scaledScore (2*2^k) j (candidate (2^k) a b g true)=
      scaledScore (2*2^k) j (candidate (2^k) a b g false)) :
    ((a=b ∧ g=true) ∨ (a+b=2^k ∧ g=false)) := by
  let h:=2^k
  have pos : 0<h:=Nat.two_pow_pos k
  have four : 4∣h:=pow_dvd_pow 2 dep
  have miss:=equal 1 (by change 1<2*h; omega)
  have reduced (t : Bool) : scaledScore (2*h) 1 (candidate h a b g t)=
      (signature h (candidate h a b g t):ZMod 2) := by
    have low (x : ℕ) (xl : x<h) (e : Bool) : lift h x e<2*h := by
      cases e <;> simp [lift] <;> omega
    change ((1*product (candidate h a b g t)/(2*h):ℕ):ZMod 2)-
      ((1*lift h a t/(2*h):ℕ):ZMod 2)-((1*lift h b (t^^g)/(2*h):ℕ):ZMod 2)=_
    simp only [one_mul,Nat.div_eq_of_lt (low _ al t),Nat.div_eq_of_lt (low _ bl (t^^g)),
      Nat.cast_zero,sub_zero,signature,ZMod.natCast_mod]
  have code : signature h (candidate h a b g true)=signature h (candidate h a b g false) := by
    change scaledScore (2*h) 1 (candidate h a b g true)=scaledScore (2*h) 1 (candidate h a b g false) at miss
    rw [reduced,reduced] at miss
    have parity:=(ZMod.natCast_eq_natCast_iff ..).mp miss
    simpa [signature,Nat.ModEq] using parity
  have decision : ((a+b)/2)%2=g.toNat := by
    by_contra diff
    exact (separation pos four ao bo g).mpr diff code.symm
  have alternatives : a=b ∨ a+b=h := by
    by_contra! diff
    obtain ⟨j,jl,_,bad⟩:=rescue dep diff.1 diff.2 al bl ao bo g (equal 1 (by change 1<2*h; omega))
    exact bad (equal j jl)
  rcases alternatives with rfl|comp
  · left; refine ⟨rfl,?_⟩
    have := Nat.odd_iff.mp ao
    cases g with
    | false => change ((a+a)/2)%2=0 at decision; omega
    | true => rfl
  · right; refine ⟨comp,?_⟩
    obtain ⟨v,hv⟩:=four
    cases g with
    | false => rfl
    | true => change ((a+b)/2)%2=1 at decision; omega

/-- Aligned coarse rows have only two children at fixed fine product. If their
complete words still agree, they differ by a swap or a simultaneous negated
swap, even on a diagonal or complementary coarse pair. -/
private theorem aligned {k p q x y : ℕ} (dep : 2≤k) (po : Odd p) (qo : Odd q) (xo : Odd x) (yo : Odd y)
    (first : p%2^k=x%2^k) (second : q%2^k=y%2^k)
    (prod : p*q≡x*y [MOD 2*2^k])
    (readings : ∀ j<2*2^k,raw (2*2^k) p q j=raw (2*2^k) x y j) :
    Represents (2*2^k) p q (x%(2*2^k)) (y%(2*2^k)) := by
  let h:=2^k
  let a:=p%h
  let b:=q%h
  have pos : 0<h:=Nat.two_pow_pos k
  have four : 4∣h:=pow_dvd_pow 2 dep
  have twice : 2∣h:=(by decide : 2∣4).trans four
  have al : a<h:=Nat.mod_lt p pos
  have bl : b<h:=Nat.mod_lt q pos
  have ao : Odd a:=Nat.odd_iff.mpr ((Nat.mod_mod_of_dvd p twice).trans (Nat.odd_iff.mp po))
  have bo : Odd b:=Nat.odd_iff.mpr ((Nat.mod_mod_of_dvd q twice).trans (Nat.odd_iff.mp qo))
  obtain ⟨g,t,left⟩:=PrimeFactors.JacobiResidueLift.true_pair p q pos
  obtain ⟨v,u,right⟩:=PrimeFactors.JacobiResidueLift.true_pair x y pos
  change candidate h a b g t=(p%(2*h),q%(2*h)) at left
  have fx : x%h=a:=first.symm
  have fy : y%h=b:=second.symm
  rw [fx,fy] at right
  have gv:=upper_bit h rfl pos four ao bo left right prod
  subst v
  have scores (j : ℕ) (jl : j<2*h) :
      scaledScore (2*h) j (candidate h a b g t)=scaledScore (2*h) j (candidate h a b g u) := by
    rw [left,right,score (by omega) (dvd_mul_right 2 h) po qo,
      score (by omega) (dvd_mul_right 2 h) xo yo,readings j jl]
  have px:=congrArg Prod.fst left
  have qy:=congrArg Prod.snd left
  have xx:=congrArg Prod.fst right
  have yy:=congrArg Prod.snd right
  simp only [Prod.fst,Prod.snd] at px qy xx yy
  change Represents (2*h) p q (x%(2*h)) (y%(2*h))
  unfold Represents
  rw [←px,←qy,←xx,←yy]
  by_cases same : t=u
  · subst u; exact Or.inl (Or.inl ⟨rfl,rfl⟩)
  have both (j : ℕ) (jl : j<2*h) : scaledScore (2*h) j (candidate h a b g true)=
      scaledScore (2*h) j (candidate h a b g false) := by
    cases t <;> cases u
    · exact (same rfl).elim
    · exact (scores j jl).symm
    · exact scores j jl
    · exact (same rfl).elim
  rcases gate dep al bl ao bo both with ⟨eq,rfl⟩|⟨eq,rfl⟩
  · cases t <;> cases u <;> simp only [candidate,lift,Bool.false_xor,Bool.true_xor,Bool.not_false,Bool.not_true,
      Bool.toNat_true,Bool.toNat_false,Nat.mul_one,Nat.mul_zero,Nat.add_zero,eq] <;> tauto
  · have comp {A B H : ℕ} (e : A+B=H) :
        A=2*H-(B+H) ∧ B=2*H-(A+H) ∧ A+H=2*H-B ∧ B+H=2*H-A := by omega
    obtain ⟨e1,e2,e3,e4⟩:=comp (show a+b=h from eq)
    cases t <;> cases u <;> simp only [candidate,lift,Bool.false_xor,Bool.true_xor,Bool.not_false,Bool.not_true,
      Bool.toNat_true,Bool.toNat_false,Nat.mul_one,Nat.mul_zero,Nat.add_zero] <;> tauto

private theorem restore {F p q u v X Y : ℕ} (xl : 0<X) (xh : X<F) (yl : 0<Y) (yh : Y<F)
    (back : ∀ A B, 0<A → A<F → 0<B → B<F → u%F=A → v%F=B → Represents F p q A B)
    (row : Represents F u v X Y) : Represents F p q X Y := by
  rcases row with (⟨a,b⟩|⟨a,b⟩)|(⟨a,b⟩|⟨a,b⟩)
  · exact back X Y xl xh yl yh a b
  · have h:=back Y X yl yh xl xh a b
    unfold Represents at h ⊢; tauto
  · have h:=back (F-X) (F-Y) (by omega) (by omega) (by omega) (by omega) a b
    unfold Represents at h ⊢
    rw [Nat.sub_sub_self xh.le,Nat.sub_sub_self yh.le] at h; tauto
  · have h:=back (F-Y) (F-X) (by omega) (by omega) (by omega) (by omega) a b
    unfold Represents at h ⊢
    rw [Nat.sub_sub_self xh.le,Nat.sub_sub_self yh.le] at h; tauto

private theorem start {p q x y : ℕ} (po : Odd p) (qo : Odd q) (xo : Odd x) (yo : Odd y)
    (prod : p*q≡x*y [MOD 4]) : Represents 4 p q (x%4) (y%4) := by
  have tab : ∀ a b c e : Fin 4, a.val%2=1 → b.val%2=1 → c.val%2=1 → e.val%2=1 →
      a.val*b.val%4=c.val*e.val%4 → Represents 4 a.val b.val c.val e.val := by unfold Represents; decide +kernel
  have odd (n : ℕ) (o : Odd n) : n%4%2=1:=(Nat.mod_mod_of_dvd n (by decide : 2∣4)).trans (Nat.odd_iff.mp o)
  have ext:=tab ⟨p%4,Nat.mod_lt _ (by decide)⟩ ⟨q%4,Nat.mod_lt _ (by decide)⟩
    ⟨x%4,Nat.mod_lt _ (by decide)⟩ ⟨y%4,Nat.mod_lt _ (by decide)⟩
    (odd p po) (odd q qo) (odd x xo) (odd y yo)
    ((Nat.mul_mod p q 4).symm.trans (prod.trans (Nat.mul_mod x y 4)))
  simpa only [Represents,Nat.mod_mod] using ext

/-- At every width 2^(k+2), every odd product, and every public remainder,
the complete proper prefix profile determines the pair of factor residues
up to swapping the two coordinates and negating both at once. -/
theorem classify (k : ℕ) {p q x y : ℕ} (po : Odd p) (qo : Odd q) (xo : Odd x) (yo : Odd y)
    (prod : p*q≡x*y [MOD 2^(k+2)])
    (readings : ∀ j<2^(k+2),raw (2^(k+2)) p q j=raw (2^(k+2)) x y j) :
    Represents (2^(k+2)) p q (x%2^(k+2)) (y%2^(k+2)) := by
  induction k generalizing p q x y with
  | zero => exact start po qo xo yo prod
  | succ k ih =>
    let h:=2^(k+2)
    have pos : 0<h:=Nat.two_pow_pos _
    have fine : 2^(k+1+2)=2*h := by rw [show k+1+2=k+2+1 by omega,pow_succ']
    rw [fine] at prod readings ⊢
    have low: h∣2*h:=dvd_mul_left ..
    have step:=ih po qo xo yo (prod.of_dvd low) (by
      intro j jl
      have eq:=readings (2*j) (by change j<h at jl; omega)
      simpa only [NinthPrefixRefinement.scale h 2 p q j (by decide),
        NinthPrefixRefinement.scale h 2 x y j (by decide)] using eq)
    have even : 2∣h:=pow_dvd_pow 2 (show 1≤k+2 by omega)
    have eo : 2∣2*h:=dvd_mul_right ..
    have lower {n d : ℕ} (o : Odd n) (ev : 2∣d) : 0<n%d := by
      have link:=(Nat.mod_mod_of_dvd n ev).trans (Nat.odd_iff.mp o); omega
    have cop {n : ℕ} (o : Odd n) : (2*h).Coprime n := by
      rw [←fine]; exact o.coprime_two_left.pow_left _
    obtain ⟨u,v,ux,vy,product,word,back⟩:=PrimeFactors.NinthPrefixExceptionalStates.normalize
      (by omega : 0<2*h) low (cop po) (cop qo) (lower xo even) (Nat.mod_lt x pos)
      (lower yo even) (Nat.mod_lt y pos) step
    have uodd : Odd u := Nat.odd_iff.mpr ((Nat.mod_mod_of_dvd u even).symm.trans
      ((congrArg (·%2) ux).trans ((Nat.mod_mod_of_dvd x even).trans (Nat.odd_iff.mp xo))))
    have vodd : Odd v := Nat.odd_iff.mpr ((Nat.mod_mod_of_dvd v even).symm.trans
      ((congrArg (·%2) vy).trans ((Nat.mod_mod_of_dvd y even).trans (Nat.odd_iff.mp yo))))
    exact restore (lower xo eo) (Nat.mod_lt _ (by omega)) (lower yo eo) (Nat.mod_lt _ (by omega))
      back (aligned (k:=k+2) (by omega) uodd vodd xo yo ux vy (product.trans prod)
        (fun j jl=>(word j).trans (readings j jl)))

private theorem read_of_orbit {k p q x y : ℕ} (po : Odd p) (qo : Odd q) (xo : Odd x) (yo : Odd y)
    (row : Represents (2^(k+2)) p q (x%2^(k+2)) (y%2^(k+2))) (j : ℕ) :
    raw (2^(k+2)) p q j=raw (2^(k+2)) x y j := by
  let L:=2^(k+2)
  have pos : 0<L:=Nat.two_pow_pos _
  have even : 2∣L:=pow_dvd_pow 2 (show 1≤k+2 by omega)
  have reduced (t : ℕ) (odd : Odd t) : (t%L)%2=1 := (Nat.mod_mod_of_dvd t even).trans (Nat.odd_iff.mp odd)
  have xpar:=reduced x xo
  have ypar:=reduced y yo
  obtain ⟨u,v,ux,vy,_,word,_⟩:=PrimeFactors.NinthPrefixExceptionalStates.normalize
    pos (dvd_refl L) (po.coprime_two_left.pow_left _) (qo.coprime_two_left.pow_left _)
    (by omega : 0<x%L) (Nat.mod_lt x pos) (by omega : 0<y%L) (Nat.mod_lt y pos) row
  have uodd : Odd u:=Nat.odd_iff.mpr ((Nat.mod_mod_of_dvd u even).symm.trans ((congrArg (·%2) ux).trans xpar))
  have vodd : Odd v:=Nat.odd_iff.mpr ((Nat.mod_mod_of_dvd v even).symm.trans ((congrArg (·%2) vy).trans ypar))
  change raw L p q j=raw L x y j
  rw [←word j,show raw L u v j=raw L (u%L) (v%L) j from DyadicParityLaneCollapse.reduce_factors pos even uodd vodd j,
    show raw L x y j=raw L (x%L) (y%L) j from DyadicParityLaneCollapse.reduce_factors pos even xo yo j,ux,vy]

private theorem reflected {m p q j : ℕ} (po : Odd p) (qo : Odd q)
    (pc : m.Coprime p) (qc : m.Coprime q) (jp : 0<j) (jl : j<m) :
    raw m p q (m-j)=raw m p q j := by
  have pos : 0<m:=by omega
  have term (w : ℕ) (cop : m.Coprime w) : j*w/m+(m-j)*w/m+1=w := by
    have eq : j*w+(m-j)*w=m*w := by rw [←Nat.add_mul]; congr 1; omega
    have no : ¬m∣j*w := fun dv=>Nat.not_dvd_of_pos_of_lt jp jl (cop.dvd_mul_right.mp dv)
    have add:=PrimeFactors.FractionalTotientSlices.sum_quotients pos (eq ▸ dvd_mul_right m w) no
    simpa only [eq,Nat.mul_div_cancel_left _ pos] using add
  have A:=term (p*q) (pc.mul_right qc)
  have B:=term p pc
  have C:=term q qc
  have ao:=Nat.odd_iff.mp (po.mul qo)
  have bo:=Nat.odd_iff.mp po
  have co:=Nat.odd_iff.mp qo
  unfold NinthPrefixRefinement.raw TripledDyadicPrefix.raw
  omega

private theorem folded {h i p q : ℕ} (pos : 0<h) (two : 2∣h) (io : Odd i)
    (le : i≤h) (po : Odd p) (qo : Odd q) :
    (raw (2*h) p q i+raw (2*h) p q (h-i))%2=raw h p q i := by
  have term (w : ℕ) (wo : Odd w) :
      (i*w/(2*h)+(h-i)*w/(2*h))%2=(w/2+i*w/h)%2 := by
    simpa only [Nat.mul_comm w i,Nat.mul_comm w (h-i)] using
      (DyadicParityLaneCollapse.reflected pos two io wo le)
  have A:=term (p*q) (po.mul qo)
  have B:=term p po
  have C:=term q qo
  obtain ⟨u,hu⟩:=po
  obtain ⟨v,hv⟩:=qo
  have eq : p*q=2*(2*(u*v)+u+v)+1 := by rw [hu,hv]; ring
  unfold NinthPrefixRefinement.raw TripledDyadicPrefix.raw
  omega

/-- All the proper positions strictly before the first quarter suffice for
every odd product residue, including three and five modulo eight. -/
theorem quarter (k : ℕ) {p q x y : ℕ} (po : Odd p) (qo : Odd q) (xo : Odd x) (yo : Odd y)
    (prod : p*q≡x*y [MOD 2^(k+2)])
    (early : ∀j, 4*j<2^(k+2) → raw (2^(k+2)) p q j=raw (2^(k+2)) x y j) :
    ∀j<2^(k+2),raw (2^(k+2)) p q j=raw (2^(k+2)) x y j := by
  induction k with
  | zero => exact fun j _=>read_of_orbit (k:=0) po qo xo yo (start po qo xo yo prod) j
  | succ k ih =>
    let h:=2^(k+2)
    have pos : 0<h:=Nat.two_pow_pos _
    have fine : 2^(k+1+2)=2*h := by rw [show k+1+2=k+2+1 by omega,pow_succ']
    rw [fine] at early prod ⊢
    have low : h∣2*h:=dvd_mul_left ..
    have four : 4∣h:=pow_dvd_pow 2 (show 2≤k+2 by omega)
    have two : 2∣h:=(by decide : 2∣4).trans four
    have coarse (j : ℕ) (jl : j<h) : raw h p q j=raw h x y j :=
      ih (prod.of_dvd low) (fun i small=>by
        change 4*i<h at small
        simpa only [NinthPrefixRefinement.scale h 2 p q i (by decide),
          NinthPrefixRefinement.scale h 2 x y i (by decide)] using early (2*i) (by omega)) j jl
    have first (j : ℕ) (jl : j≤h) : raw (2*h) p q j=raw (2*h) x y j := by
      by_cases eo : Even j
      · obtain ⟨i,rfl⟩:=eo
        rw [←two_mul,NinthPrefixRefinement.scale h 2 p q i (by decide),
          NinthPrefixRefinement.scale h 2 x y i (by decide)]
        exact coarse i (by omega)
      have jo:=Nat.not_even_iff_odd.mp eo
      by_cases small : 4*j<2*h
      · exact early j small
      have jp:=Nat.odd_iff.mp jo
      obtain ⟨t,ht⟩:=four
      have bound : 4*(h-j)<2*h:=by omega
      have rev:=early (h-j) bound
      have prev:=coarse j (by omega)
      have A:=folded pos two jo jl po qo
      have B:=folded pos two jo jl xo yo
      rw [rev,prev] at A
      have am : raw (2*h) p q j < 2:=Nat.mod_lt _ (by decide)
      have bm : raw (2*h) x y j < 2:=Nat.mod_lt _ (by decide)
      omega
    intro j jl
    by_cases small : j≤h
    · exact first j small
    have cop {n : ℕ} (o : Odd n) : (2*h).Coprime n := by
      rw [←fine]; exact o.coprime_two_left.pow_left _
    exact (reflected po qo (cop po) (cop qo) (by omega) jl).symm.trans
      ((first (2*h-j) (by omega)).trans (reflected xo yo (cop xo) (cop yo) (by omega) jl))

/-- At fixed public residue this is the exact equivalence relation, in both
directions. The raw integer formula agrees with inclusive Jacobi parities on
the proper positions for distinct prime representatives. -/
theorem profile_iff (k : ℕ) {p q x y : ℕ} (po : Odd p) (qo : Odd q) (xo : Odd x) (yo : Odd y)
    (prod : p*q≡x*y [MOD 2^(k+2)]) :
    (∀j<2^(k+2),raw (2^(k+2)) p q j=raw (2^(k+2)) x y j) ↔
      Represents (2^(k+2)) p q (x%2^(k+2)) (y%2^(k+2)) :=
  ⟨classify k po qo xo yo prod,fun row j _ => read_of_orbit po qo xo yo row j⟩

/-- The arithmetic classification also covers the two degenerate widths. -/
theorem classify_all (e : ℕ) {p q x y : ℕ} (po : Odd p) (qo : Odd q) (xo : Odd x) (yo : Odd y)
    (prod : p*q≡x*y [MOD 2^e]) (readings : ∀j<2^e,raw (2^e) p q j=raw (2^e) x y j) :
    Represents (2^e) p q (x%2^e) (y%2^e) := by
  rcases e with _|(_|k)
  · exact Or.inl (Or.inl ⟨(Nat.mod_one p).trans (Nat.mod_one x).symm, (Nat.mod_one q).trans (Nat.mod_one y).symm⟩)
  · exact Or.inl (Or.inl ⟨(Nat.odd_iff.mp po).trans (Nat.odd_iff.mp xo).symm,
      (Nat.odd_iff.mp qo).trans (Nat.odd_iff.mp yo).symm⟩)
  · exact classify k po qo xo yo prod readings

theorem measured (k : ℕ) {p q x y : ℕ} (pp : p.Prime) (qp : q.Prime) (xp : x.Prime) (yp : y.Prime)
    (pq : p≠q) (xy : x≠y) (po : Odd p) (qo : Odd q) (xo : Odd x) (yo : Odd y)
    (prod : p*q≡x*y [MOD 2^(k+2)]) :
    let L:=2^(k+2)
    (∀j<L,(JacobiEighthParity.characterSum (p*q) (j*(p*q)/L):ZMod 2)=
      (JacobiEighthParity.characterSum (x*y) (j*(x*y)/L):ZMod 2)) ↔
      Represents L p q (x%L) (y%L) := by
  dsimp only
  rw [←profile_iff k po qo xo yo prod]
  apply forall_congr' (fun j=>forall_congr' (fun small=>?_))
  rw [TripledDyadicPrefix.actual pp qp pq small,TripledDyadicPrefix.actual xp yp xy small,
    ZMod.natCast_eq_natCast_iff]
  simp only [NinthPrefixRefinement.raw,TripledDyadicPrefix.raw,Nat.ModEq,Nat.mod_mod]

/-- The extra product bit still permits the common shift by one full grid
width. This preserves the complete raw profile at all numerators. -/
theorem common_shift (k p q : ℕ) (po : Odd p) (qo : Odd q) :
    let L:=2^(k+2)
    (p+L)*(q+L)≡p*q [MOD 2*L] ∧ ∀j,raw L (p+L) (q+L) j=raw L p q j := by
  let L:=2^(k+2)
  have pos : 0<L:=Nat.two_pow_pos _
  have even : 2∣L:=pow_dvd_pow 2 (show 1≤k+2 by omega)
  have he:=even_iff_two_dvd.mpr even
  refine ⟨PlusGridAffineLifts.common_lift he po qo,?_⟩
  intro j
  have left:=DyadicParityLaneCollapse.reduce_factors pos even (po.add_even he) (qo.add_even he) j
  have right:=DyadicParityLaneCollapse.reduce_factors pos even po qo j
  simp only [Nat.add_mod_right] at left
  exact left.trans right.symm

/-- The extra product bit cuts the lifts to two possible classes. Starting
from either representative of a measured coarse row, the only alternatives
are its fine row and the common shift by one grid width. -/
theorem lifts (k : ℕ) {p q x y : ℕ} (po : Odd p) (qo : Odd q) (xo : Odd x) (yo : Odd y)
    (prod : p*q≡x*y [MOD 2*2^(k+2)])
    (readings : ∀j<2^(k+2),raw (2^(k+2)) p q j=raw (2^(k+2)) x y j) :
    let L:=2^(k+2)
    Represents (2*L) p q (x%(2*L)) (y%(2*L)) ∨
      Represents (2*L) p q ((x+L)%(2*L)) ((y+L)%(2*L)) := by
  let L:=2^(k+2)
  have pos : 0<L:=Nat.two_pow_pos _
  have low : L∣2*L:=dvd_mul_left ..
  have even : 2∣L:=pow_dvd_pow 2 (show 1≤k+2 by omega)
  have he:=even_iff_two_dvd.mpr even
  have two : 2∣2*L:=dvd_mul_right ..
  have lower {n d : ℕ} (odd : Odd n) (ev : 2∣d) : 0<n%d := by
    have link:=(Nat.mod_mod_of_dvd n ev).trans (Nat.odd_iff.mp odd); omega
  have cop {n : ℕ} (odd : Odd n) : (2*L).Coprime n := by
    change (2*2^(k+2)).Coprime n
    rw [←pow_succ']; exact odd.coprime_two_left.pow_left _
  obtain ⟨u,v,ux,_,product,_,back⟩:=PrimeFactors.NinthPrefixExceptionalStates.normalize
    (by omega : 0<2*L) low (cop po) (cop qo) (lower xo even) (Nat.mod_lt x pos)
    (lower yo even) (Nat.mod_lt y pos) (classify k po qo xo yo (prod.of_dvd low) readings)
  have uv : u*v≡x*y [MOD 2*L]:=product.trans prod
  by_cases same : u≡x [MOD 2*L]
  · have vy:=Nat.ModEq.cancel_left_of_coprime (cop xo) ((same.mul_right v).symm.trans uv)
    exact Or.inl (back _ _ (lower xo two) (Nat.mod_lt _ (by omega))
      (lower yo two) (Nat.mod_lt _ (by omega)) same vy)
  · have shift:=PrimeFactors.HalfIndicatorKernel.other_lift pos (show u≡x [MOD L] from ux) same
    have common:=PlusGridAffineLifts.common_lift he xo yo
    have vy:=Nat.ModEq.cancel_left_of_coprime (cop (xo.add_even he))
      ((shift.mul_right v).symm.trans (uv.trans common.symm))
    exact Or.inr (back _ _ (lower (xo.add_even he) two) (Nat.mod_lt _ (by omega))
      (lower (yo.add_even he) two) (Nat.mod_lt _ (by omega)) shift vy)

/-- Two different unordered simultaneous-sign classes attain the common lift
ambiguity in the product-one fiber at every width at least four. -/
theorem top_ambiguity (k : ℕ) :
    let L:=2^(k+2)
    (1+L)*(1+L)≡1 [MOD 2*L] ∧
    (∀j,raw L (1+L) (1+L) j=raw L 1 1 j) ∧
    ¬Represents (2*L) (1+L) (1+L) 1 1 := by
  let L:=2^(k+2)
  have large : 4≤L:=Nat.pow_le_pow_right (by decide : 0<2) (show 2≤k+2 by omega)
  obtain ⟨prod,read⟩:=common_shift k 1 1 (by decide) (by decide)
  refine ⟨by simpa using prod,read,?_⟩
  change ¬Represents (2*L) (1+L) (1+L) 1 1
  simp only [Represents,Nat.mod_eq_of_lt (by omega : 1+L<2*L)]
  omega

/-- Actual primes with a repeated, nonconstant profile at width 32 and
distinct fine classes, despite an identical product modulo 64. -/
theorem prime_control :
    5*7≡37*103 [MOD 64] ∧
    (∀j<32,(JacobiEighthParity.characterSum (5*7) (j*(5*7)/32):ZMod 2)=
      (JacobiEighthParity.characterSum (37*103) (j*(37*103)/32):ZMod 2)) ∧
    raw 32 5 7 1=1 ∧ raw 32 5 7 2=0 ∧ ¬Represents 64 5 7 37 39 := by
  refine ⟨by decide,?_,by decide,by decide,?_⟩
  · exact (measured 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide : 5*7≡37*103 [MOD 2^(3+2)])).mpr (Or.inl (Or.inl ⟨rfl,rfl⟩))
  · unfold Represents; decide

end PrimeFactors.AllOddDyadicProfiles
