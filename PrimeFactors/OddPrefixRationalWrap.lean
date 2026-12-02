import PrimeFactors.OddPrefixDilatedWrap

/-! # A reduced rational slope on one residue class of numerator sites -/

namespace PrimeFactors.OddPrefixRationalWrap

open Finset OddPrefixFirstWrap OddPrefixShiftKernel
open private PrimeFactors.ThirdGridFlatProfiles.negative from PrimeFactors.ThirdGridFlatProfiles

/-- Ceiling of the rational slope at the rescaled integral phase. -/
def height (u v t : ℕ) := (t*u+(v-1))/v

private theorem height_edges {u v t : ℕ} (vp : 0<v) :
    t*u ≤ height u v t*v ∧ height u v t*v < t*u+v := by
  let z:=t*u+(v-1)
  have low:=Nat.div_mul_le_self z v
  have high:=Nat.lt_mul_div_succ z vp
  rw [Nat.mul_comm v,Nat.add_mul,one_mul] at high
  dsimp [height,z] at *
  omega

private theorem minus_one {v a w C : ℕ} (ap : a<v) (eq : w+a=C*v) :
    a+1=v ↔ w≡1 [MOD v] := by
  have zero : w+a ≡ 0 [MOD v] := by rw [eq]; exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left ..)
  constructor
  · intro h
    apply Nat.ModEq.add_right_cancel' a
    have e : 1+a=v := by omega
    rw [e]; exact zero.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm
  · intro h
    have z := (h.add_right a).symm.trans zero
    have dvd : v∣1+a := Nat.modEq_zero_iff_dvd.mp z
    have := Nat.le_of_dvd (by omega : 0<1+a) dvd
    omega

/-- Before the second possible threshold, each rational column consists
of a periodic baseline and just one candidate flip. No positivity or
reducedness of u is needed for this identity. -/
theorem lane {d u v j t : ℕ} [Fact d.Prime] (odd : Odd d) (vp : 0<v) (cop : v.Coprime d)
    (x : U d) (label : (v:ZMod d)*x.val=(u:ZMod d))
    (phase : j≡d*t [MOD 2*v]) (before : j*u<2*d) :
    column x (j:ZMod d) = (height u v t:Bit)
      + (if d≤j*u ∧ t*u≡1 [MOD v] then 1 else 0) := by
  let C:=height u v t
  let A:=C*v-t*u
  obtain ⟨cl,ch⟩:=height_edges (u:=u) (t:=t) vp
  change t*u≤C*v at cl
  change C*v<t*u+v at ch
  have sum : t*u+A=C*v := by dsimp [A]; omega
  have small : A<v := by dsimp [A]; omega
  have cm : j*u+d*A ≡ (d*C)*v [MOD 2*v] := by
    calc _ ≡ (d*t)*u+d*A [MOD 2*v] := (phase.mul_right u).add_right _
         _ = _ := by rw [mul_assoc,←mul_add,sum]; ring
  have vd : v ∣ j*u+d*A := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact (cm.of_dvd (dvd_mul_left v 2)).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left ..))
  let D:=(j*u+d*A)/v
  have lift : D*v=j*u+d*A := Nat.div_mul_cancel vd
  have par : D≡d*C [MOD 2] := Nat.ModEq.mul_right_cancel' vp.ne' (by rwa [lift])
  have bp : (D:Bit)=(C:Bit) := by
    have od : d≡1 [MOD 2] := Nat.odd_iff.mp odd
    exact (ZMod.natCast_eq_natCast_iff ..).mpr (par.trans (by simpa only [one_mul] using od.mul_right C))
  have base : (D:ZMod d)=(j:ZMod d)*x.val := by
    apply ((ZMod.isUnit_iff_coprime v d).mpr cop).mul_right_cancel
    have h:=congrArg (Nat.cast : ℕ→ZMod d) lift
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero] at h
    rw [mul_assoc,mul_comm x.val,label]
    exact h
  have upper : D<2*d := by
    apply Nat.lt_of_mul_lt_mul_right (show D*v<2*d*v from ?_)
    have ad:=Nat.mul_le_mul_left d (show A+1≤v by omega)
    have dv:=Nat.mul_le_mul_left d (show 1≤v from vp)
    nlinarith only [lift,ad,dv,before]
  have threshold : d≤D ↔ d≤j*u ∧ A+1=v := by
    by_cases edge : A+1=v
    · constructor
      · intro le
        have h:=Nat.mul_le_mul_right v le
        exact ⟨by rw [←edge] at h; rw [←edge] at lift; nlinarith only [h,lift],edge⟩
      · intro h
        apply Nat.le_of_mul_le_mul_right (c:=v) _ vp
        rw [lift,←edge]; nlinarith only [h.1]
    · have ad:=Nat.mul_le_mul_left d (show A+2≤v by omega)
      have low : D<d := by
        apply Nat.lt_of_mul_lt_mul_right (show D*v<d*v from ?_)
        nlinarith only [ad,lift,before]
      simp [edge,Nat.not_le.mpr low]
  rw [minus_one small sum] at threshold
  change (((j:ZMod d)*x.val).val:Bit)=_
  rw [←base,ZMod.val_natCast]
  by_cases crossed : d≤D
  · rw [if_pos (threshold.mp crossed),Nat.mod_eq_sub_mod crossed,Nat.mod_eq_of_lt (by omega),
      Nat.cast_sub crossed,bp,show (d:Bit)=1 from (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.odd_iff.mp odd),
      CharTwo.sub_eq_add]
  · rw [if_neg (fun h=>crossed (threshold.mpr h)),Nat.mod_eq_of_lt (by omega),bp,add_zero]

/-- The selected phase makes precisely the smallest denominator divide
the difference M*t−1 among all reduced denominators at the same numerator. -/
theorem isolate_phase (M : ℕ) (D : Finset ℕ) (nonempty : D.Nonempty)
    (reduced : ∀ v∈D, 0<v ∧ M.Coprime v) :
    ∃ t : ℕ, ∀ v∈D, (t*M≡1 [MOD v] ↔ v=D.min' nonempty) := by
  let L:=∏ v∈D,v
  let w:=D.min' nonempty
  have lp : 0<L := prod_pos fun v hv=>(reduced v hv).1
  haveI : NeZero L := ⟨lp.ne'⟩
  have co : M.Coprime L := Nat.Coprime.prod_right fun v hv=>(reduced v hv).2
  let m:=ZMod.unitOfCoprime M co
  let z : ZMod L := (1+w)*(m⁻¹).val
  have congr : z.val*M ≡ 1+w [MOD L] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,Nat.cast_add,Nat.cast_one]
    change (1+(w:ZMod L))*(m⁻¹).val*m.val=_
    rw [mul_assoc,Units.inv_mul,mul_one]
  refine ⟨z.val,?_⟩
  intro v hv
  have eq:=congr.of_dvd (show v∣L from dvd_prod_of_mem id hv)
  constructor
  · intro test
    have div : v∣w := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' 1 (by simpa using eq.symm.trans test))
    exact le_antisymm (Nat.le_of_dvd (reduced _ (min'_mem _ _)).1 div) (min'_le _ _ hv)
  · rintro rfl
    exact eq.trans (by simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).add_left 1)

/-- Two positive sites in the required phase bracket d/M. Every lower
positive numerator remains below its first threshold through both sites. -/
theorem bracket {d M s : ℕ} (sp : 0<s) (large : 4≤M) (room : 2*s*M^2≤d) (t : ℕ) :
    ∃ j : ℕ, 0<j ∧ j≡d*t [MOD 2*s] ∧ (j+2*s)≡d*t [MOD 2*s] ∧
      j*M<d ∧ d≤(j+2*s)*M ∧ (j+2*s)*M<2*d ∧ (j+2*s)*(M-1)<d := by
  let P:=2*s
  let B:=(d-1)/M
  let A:=d*t%P
  have pp : 0<P := by dsimp [P]; omega
  have mp : 0<M := by omega
  change P*M^2≤d at room
  have pm:=Nat.mul_pos pp mp
  have e : P*M*M=P*M^2 := by ring
  have im : P*M≤d := by
    have := Nat.mul_le_mul_left (P*M) (show 1≤M from mp)
    nlinarith only [this,room]
  have dp : 0<d := by omega
  have ap : A<P := Nat.mod_lt _ pp
  have wide : P*(M-1)≤B := by
    apply (Nat.le_div_iff_mul_le mp).mpr
    have lt:=Nat.mul_lt_mul_of_pos_left (show M-1<M by omega) pm
    nlinarith only [lt,room,show M-1+1=M by omega,show d-1+1=d by omega]
  have pw : P*2≤P*(M-1) := Nat.mul_le_mul_left P (by omega)
  have ab : A≤B := by omega
  let j:=A+(B-A)/P*P
  have lb : j≤B := by dsimp [j]; have := Nat.div_mul_le_self (B-A) P; omega
  have ub : B<j+P := by
    have z:=Nat.lt_mul_div_succ (B-A) pp
    rw [Nat.mul_comm P,Nat.add_mul,one_mul] at z
    dsimp [j]; omega
  have jb : j≡d*t [MOD P] := by dsimp [j,A]; simp [Nat.ModEq]
  have jp : 0<j := by omega
  have bm : B*M<d := (Nat.div_mul_le_self (d-1) M).trans_lt (by omega)
  have bm' := Nat.lt_mul_div_succ (d-1) mp
  rw [Nat.mul_comm M] at bm'
  change d-1<(B+1)*M at bm'
  have am := Nat.mul_le_mul_right M lb
  have mul := Nat.mul_le_mul_right M (show B+1≤j+P by omega)
  have jlim := Nat.mul_le_mul_right M (show j+P≤B+P by omega)
  have lower := Nat.mul_le_mul_right (M-1) (show j+P≤B+P by omega)
  have exp : B*(M-1)+B=B*M := by rw [←Nat.mul_succ, Nat.succ_eq_add_one,show M-1+1=M by omega]
  refine ⟨j,jp,jb,?_,by omega,by change d≤(j+P)*M; omega,?_,?_⟩
  · exact (show j+P ≡ j [MOD P] by simp [Nat.ModEq]).trans jb
  · change (j+P)*M<2*d
    nlinarith only [bm,im,jlim]
  · change (j+P)*(M-1)<d
    nlinarith only [lower,exp,bm,wide]

structure Fraction where
  num : ℕ
  den : ℕ

/-- A factor ending represented by a reduced positive fraction, up to sign. -/
structure Fits {d : ℕ} (s : ℕ) (x : U d) (f : Fraction) : Prop where
  positive : 0<f.den
  divides : f.den∣s
  reduced : f.num.Coprime f.den
  lift : ∃ y : U d, (f.den:ZMod d)*y.val=f.num ∧ (x=y ∨ x= -y)

private theorem pair_delta {d s j j' t : ℕ} [prime : Fact d.Prime] (odd : Odd d) (cop : s.Coprime d)
    {x : U d} {f : Fraction} (info : Fits s x f)
    (first : 0<j ∧ j<d) (last : 0<j' ∧ j'<d)
    (phase : j≡d*t [MOD 2*s]) (phase' : j'≡d*t [MOD 2*s])
    (under : j*f.num<d) (over : j'*f.num<2*d) :
    column x (j:ZMod d)+column x (j':ZMod d) =
      if d≤j'*f.num ∧ t*f.num≡1 [MOD f.den] then 1 else 0 := by
  obtain ⟨y,repr,sign⟩:=info.lift
  have co:=cop.coprime_dvd_left info.divides
  have dv:=Nat.mul_dvd_mul_left 2 info.divides
  have lo:=lane odd info.positive co y repr (phase.of_dvd dv) (by omega : j*f.num<2*d)
  have hi:=lane odd info.positive co y repr (phase'.of_dvd dv) over
  simp only [Nat.not_le.mpr under,false_and,if_false,add_zero] at lo
  have yz : column y (j:ZMod d)+column y (j':ZMod d)=_ :=
    (congrArg₂ (·+·) lo hi).trans (by rw [←add_assoc,CharTwo.add_self_eq_zero,zero_add])
  rcases sign with rfl|rfl
  · exact yz
  · have nz {n : ℕ} (hn : 0<n ∧ n<d) : (n:ZMod d)≠0 :=
      fun h=>Nat.not_dvd_of_pos_of_lt hn.1 hn.2 ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h)
    rw [PrimeFactors.ThirdGridFlatProfiles.negative odd y (nz first),PrimeFactors.ThirdGridFlatProfiles.negative odd y (nz last),
      show (1+column y (j:ZMod d))+(1+column y (j':ZMod d)) =
        (1+1)+(column y (j:ZMod d)+column y (j':ZMod d)) by abel,
      CharTwo.add_self_eq_zero,zero_add]
    exact yz

/-- In a finite list of distinct signed rational labels, two positions
in the first floor-third have opposite combined parity. There is no bound
on the number of labels. -/
theorem distinguish {ι : Type*} [Fintype ι] {d s M : ℕ} [prime : Fact d.Prime]
    (odd : Odd d) (cop : s.Coprime d) (sp : 0<s) (large : 4≤M) (room : 2*s*M^2≤d)
    (xs : ι→U d) (labels : ι→Fraction) (unique : Function.Injective labels)
    (fits : ∀ i, Fits s (xs i) (labels i))
    (largest : ∀ i, (labels i).num≤M) (attained : ∃ i, (labels i).num=M) :
    ∃ j : ℕ, 0<j ∧ j+2*s≤d/3 ∧
      (∑ i, column (xs i) (j:ZMod d)) + (∑ i, column (xs i) ((j+2*s:ℕ):ZMod d))=1 := by
  classical
  let I:=(univ : Finset ι).filter fun i=>(labels i).num=M
  let D:=I.image (fun i=>(labels i).den)
  have dn : D.Nonempty := by
    obtain ⟨i,hi⟩:=attained
    exact ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ i,hi⟩)⟩
  have reduced (v : ℕ) (hv:v∈D) : 0<v ∧ M.Coprime v := by
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hv
    have eq:=(mem_filter.mp hi).2
    exact ⟨(fits i).positive,eq ▸ (fits i).reduced⟩
  obtain ⟨t,iso⟩:=isolate_phase M D dn reduced
  obtain ⟨i₀,hi₀,hv₀⟩:=mem_image.mp (min'_mem D dn)
  have num₀ : (labels i₀).num=M := (mem_filter.mp hi₀).2
  obtain ⟨j,jp,left,right,below,above,top,short⟩:=bracket sp large room t
  have jlim : (j+2*s)*3<d :=
    (Nat.mul_le_mul_left _ (show 3≤M-1 by omega)).trans_lt short
  have delta (i : ι) : column (xs i) (j:ZMod d)+column (xs i) ((j+2*s:ℕ):ZMod d)
      = if i=i₀ then 1 else 0 := by
    have small:=(Nat.mul_le_mul_left j (largest i)).trans_lt below
    have upper:=(Nat.mul_le_mul_left (j+2*s) (largest i)).trans_lt top
    rw [pair_delta odd cop (fits i) ⟨jp,by omega⟩ ⟨by omega,by omega⟩ left right small upper]
    by_cases same : (labels i).num=M
    · have hden : (labels i).den∈D := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ i,same⟩)
      have uniq : (labels i).den = D.min' dn ↔ i=i₀ := by
        constructor
        · intro den
          apply unique
          cases a : labels i with
          | mk n v =>
            cases b : labels i₀ with
            | mk n' v' =>
              simp only [a,b] at same num₀ den hv₀
              congr 1 <;> omega
        · rintro rfl; exact hv₀
      simp only [same,above,true_and,iso _ hden,uniq]
    · have no : ¬d≤(j+2*s)*(labels i).num := by
        exact Nat.not_le.mpr ((Nat.mul_le_mul_left _ (show (labels i).num≤M-1 by have:=largest i; omega)).trans_lt short)
      have diff : i≠i₀ := by rintro rfl; exact same num₀
      simp [no,diff]
  refine ⟨j,jp,(Nat.le_div_iff_mul_le (by decide)).mpr jlim.le,?_⟩
  rw [←sum_add_distrib]
  simp only [delta,Finset.sum_ite_eq',mem_univ,if_true]

/-- Reduce the folded positive magnitude m of s*x as a fraction m/s. -/
def reduce (s m : ℕ) : Fraction := ⟨m/m.gcd s,s/m.gcd s⟩

noncomputable def folded {d : ℕ} (s : ℕ) (x : U d) := magnitude d ((s:ZMod d)*x.val).val

noncomputable def canonical {d : ℕ} (s : ℕ) (x : U d) := reduce s (folded s x)

private theorem restore {s : ℕ} (sp : 0<s) (m : ℕ) :
    (reduce s m).num*(s/(reduce s m).den)=m := by
  let g:=m.gcd s
  have gp:=Nat.gcd_pos_of_pos_right m sp
  have eq : (s/g)*g=s := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have dp : 0<s/g :=
    Nat.div_pos (Nat.le_of_dvd sp (Nat.gcd_dvd_right ..)) gp
  change (m/g)*(s/(s/g))=m
  have e : s/(s/g)=g := by
    calc s/(s/g) = ((s/g)*g)/(s/g) := congrArg (·/(s/g)) eq.symm
         _ = g := Nat.mul_div_cancel_left _ dp
  rw [e]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left ..)

theorem canonical_fits {d s : ℕ} [prime : Fact d.Prime] (sp : 0<s) (cop : s.Coprime d) (x : U d) :
    Fits s x (canonical s x) := by
  let z:=(s:ZMod d)*x.val
  let m:=folded s x
  let g:=m.gcd s
  have gp:=Nat.gcd_pos_of_pos_right m sp
  have dp : 0<s/g := Nat.div_pos (Nat.le_of_dvd sp (Nat.gcd_dvd_right ..)) gp
  have sm : s/g*g=s := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have mm : m/g*g=m := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have cc:=cop.coprime_dvd_left (show g∣s from Nat.gcd_dvd_right ..)
  have cu:=(ZMod.isUnit_iff_coprime g d).mpr cc
  have su:=(ZMod.isUnit_iff_coprime s d).mpr cop
  haveI : NeZero z := ⟨mul_ne_zero su.ne_zero x.ne_zero⟩
  have data : ∃ y : U d, (m:ZMod d)=(s:ZMod d)*y.val ∧ (x=y ∨ x= -y) := by
    by_cases small : z.val≤d-z.val
    · refine ⟨x,?_,Or.inl rfl⟩
      change ((min z.val (d-z.val):ℕ):ZMod d)=z
      rw [min_eq_left small,ZMod.natCast_zmod_val]
    · refine ⟨-x,?_,Or.inr (neg_neg x).symm⟩
      change ((min z.val (d-z.val):ℕ):ZMod d)=(s:ZMod d)*(-x.val)
      rw [min_eq_right (by omega),←ZMod.val_neg_of_ne_zero z,ZMod.natCast_zmod_val,mul_neg]
  obtain ⟨y,rep,sign⟩:=data
  refine ⟨dp,⟨g,sm.symm⟩,Nat.coprime_div_gcd_div_gcd gp,y,?_,sign⟩
  change ((s/g:ℕ):ZMod d)*y.val=((m/g:ℕ):ZMod d)
  apply cu.mul_right_cancel
  have sm':(((s/g:ℕ):ZMod d)*(g:ZMod d))=s := by exact_mod_cast congrArg (Nat.cast : ℕ→ZMod d) sm
  have mm':(((m/g:ℕ):ZMod d)*(g:ZMod d))=m := by exact_mod_cast congrArg (Nat.cast : ℕ→ZMod d) mm
  calc _ = (((s/g:ℕ):ZMod d)*(g:ZMod d))*y.val := by ring
       _ = _ := by rw [sm',mm',rep]

open private PrimeFactors.OddPrefixDilatedWrap.different_entries from PrimeFactors.OddPrefixDilatedWrap

/-- Under agreement of the entire ceiling third, a putative counterexample
has four distinct canonical reduced fractions. -/
theorem canonical_injective {d s : ℕ} [Fact d.Prime] (odd : Odd d) (sp : 0<s) (cop : s.Coprime d)
    {a b c e : U d} (pr : a*b=c*e)
    (read : ∀j : ℕ, 0<j → j≤ThirdGridFlatProfiles.cutoff d → Agrees a b c e j)
    (distinct : ¬Equivalent a b c e) :
    Function.Injective (fun i : Fin 4=>canonical s (![a,b,c,e] i)) := by
  let u:=OddPrefixDilatedWrap.unit s cop
  let xs : Fin 4 → U d:=![a,b,c,e]
  have clear:=PrimeFactors.OddPrefixDilatedWrap.different_entries (u:=u) odd pr read distinct
  have rule (x : U d) : folded s x=magnitude d (u*x).val.val := by
    simp [folded,u,OddPrefixDilatedWrap.unit]
  have nod : (List.ofFn (fun i=>folded s (xs i))).Nodup := by
    simpa [List.ofFn_succ,xs,rule,entries] using clear
  intro i j ij
  apply List.nodup_ofFn.mp nod
  change reduce s (folded s (xs i))=reduce s (folded s (xs j)) at ij
  have eq:=congrArg (fun f : Fraction=>f.num*(s/f.den)) ij
  simpa only [restore sp] using eq

/-- Two actual same-product pairs in the canonical rational box. The natural
M is the maximum of the four reduced numerators. -/
theorem identify {d s M : ℕ} [Fact d.Prime] (odd : Odd d) (sp : 0<s) (cop : s.Coprime d)
    {a b c e : U d} (pr : a*b=c*e) (room : 2*s*M^2≤d) (large : 4≤M)
    (upper : ∀ i : Fin 4, (canonical s (![a,b,c,e] i)).num≤M)
    (hit : ∃ i : Fin 4, (canonical s (![a,b,c,e] i)).num=M)
    (read : ∀j : ℕ, 0<j → j≤ThirdGridFlatProfiles.cutoff d → Agrees a b c e j) :
    Equivalent a b c e := by
  classical
  by_contra distinct
  let xs : Fin 4 → U d := ![a,b,c,e]
  obtain ⟨j,jp,top,flip⟩:=distinguish odd cop sp large room xs (fun i=>canonical s (xs i))
    (canonical_injective odd sp cop pr read distinct) (fun i=>canonical_fits sp cop _) upper hit
  have bound : d/3 ≤ ThirdGridFlatProfiles.cutoff d := by dsimp [ThirdGridFlatProfiles.cutoff]; omega
  have zero {n : ℕ} (ok : Agrees a b c e n) : (∑i, column (xs i) (n:ZMod d))=0 := by
    simp only [xs,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.sum_univ_zero,
      add_zero,Matrix.cons_val_fin_one]
    change column a n + (column b n+(column c n+column e n))=0
    rw [←add_assoc,show column a n+column b n=column c n+column e n from ok,CharTwo.add_self_eq_zero]
  rw [zero (read j jp (by omega)),zero (read (j+2*s) (by omega) (by omega)),zero_add] at flip
  exact zero_ne_one flip

/-- The nontrivial control has repeated maximal reduced numerator 13
with denominators 2 and 3. The second probe is the earliest difference. -/
theorem control : Nat.Prime 2029 ∧ 2*6*13^2≤2029 ∧
    1021*1353%2029=1357*1015%2029 ∧
    (∀j : Fin 159, raw 2029 1021 1353 j=raw 2029 1357 1015 j) ∧
    raw 2029 1021 1353 159 ≠ raw 2029 1357 1015 159 ∧
    reduce 6 (magnitude 2029 (6*1021%2029))=⟨13,2⟩ ∧
    reduce 6 (magnitude 2029 (6*1353%2029))=⟨1,3⟩ ∧
    reduce 6 (magnitude 2029 (6*1357%2029))=⟨13,3⟩ ∧
    reduce 6 (magnitude 2029 (6*1015%2029))=⟨1,2⟩ := by
  exact ⟨by norm_num,by decide,by decide,by decide +kernel,by decide,rfl,rfl,rfl,rfl⟩

end PrimeFactors.OddPrefixRationalWrap
