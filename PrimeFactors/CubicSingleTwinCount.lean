import PrimeFactors.CubicSingleTwinSlope
import PrimeFactors.CubicIrreducibleFamilyGap

/-! Converse to the slope parametrization. The projective Frobenius
rotation ensures the three coordinates are nonzero. Removing at most two
exceptional slopes from p+1 leaves exactly three roots per matching cubic. -/
namespace PrimeFactors.CubicSingleTwinCount

open Polynomial Finset CubicIrreducibleFamily CubicSingleTwinSlope
open scoped Classical
open private form n Z Xc Yc slope source param twistPoly targets target_degree target_iff
  homogeneous forward_iff two_ne from PrimeFactors.CubicSingleTwinSlope
open private counted from PrimeFactors.CubicIrreducibleFamilyCount

variable {p : ℕ} [Fact p.Prime]

private theorem target_count : (targets p).card=p+1 := by
  have der : derivative (twistPoly p)=X^p := by
    simp [twistPoly,derivative_X_pow,CharP.cast_eq_zero]
  have sep : (twistPoly p).Separable:=by
    rw [separable_def',der]
    exact ⟨1,1-X,by unfold twistPoly;rw [pow_succ];ring⟩
  have split : (twistPoly p).Splits (RingHom.id _) := IsAlgClosed.splits_domain _
  have card:=natDegree_eq_card_roots' split
  rw [map_id,target_degree] at card
  rw [targets,Multiset.toFinset_card_of_nodup (nodup_roots sep)]
  exact card.symm

private theorem absences :
    ((targets p).filter (fun t=>n t=0)).card≤2 := by
  let G : (Ext p)[X]:=X^2-X+1
  have deg : G.natDegree=2:=by unfold G;compute_degree; norm_num
  have nz : G≠0:=by intro e;rw [e,natDegree_zero] at deg;contradiction
  apply (card_le_degree_of_subset_roots (p:=G) ?_).trans deg.le
  intro t ht;rw [mem_roots nz,IsRoot.def]
  simpa only [G,eval_add,eval_sub,eval_pow,eval_X,eval_one,n] using (mem_filter.mp ht).2

private theorem lift_param (po : 2<p) {t : Ext p} (twist : t^p*(1-t)=1) (regular : n t≠0) :
    ∃u∈source p,param u=t := by
  let F:=frobenius (Ext p) p
  let c:=-(1-t)⁻¹^3
  have nz : 1-t≠0:=by intro h;rw [h,mul_zero] at twist;exact zero_ne_one twist
  have cn : c≠0:=neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero nz))
  have ft : F t=1/(1-t):=(eq_div_iff nz).mpr twist
  have fx : F (Xc t)=c*Yc t:=by
    dsimp only [Xc,Yc,Z,n,c]
    simp only [map_sub,map_add,map_pow,map_one,map_ofNat,map_mul,ft];field_simp [nz];ring
  have fy : F (Yc t)=c*Z t:=by
    dsimp only [Yc,Z,n,c]
    simp only [map_sub,map_add,map_pow,map_one,map_ofNat,map_mul,ft];field_simp [nz];ring
  have fz : F (Z t)=c*Xc t:=by
    dsimp only [Xc,Z,n,c]
    simp only [map_sub,map_add,map_pow,map_one,map_ofNat,map_mul,ft];field_simp [nz];ring
  have xz : Xc t≠Z t:=by
    intro eq;apply (mul_ne_zero (two_ne po) regular)
    dsimp only [Xc] at eq
    linear_combination -eq
  have zn : Z t≠0:=by
    intro h;apply xz;rw [h,map_zero] at fz
    exact ((mul_eq_zero.mp fz.symm).resolve_left cn).trans h.symm
  have yn : Yc t≠0:=by
    intro h;rw [h,map_zero] at fy;exact (mul_ne_zero cn zn) fy.symm
  have xn : Xc t≠0:=by
    intro h;rw [h,map_zero] at fx;exact (mul_ne_zero cn yn) fx.symm
  let u:=Xc t/Yc t
  let v:=Yc t/Z t
  let w:=Z t/Xc t
  have fu : F u=v:=by change F (Xc t/Yc t)=_;rw [map_div₀,fx,fy,mul_div_mul_left _ _ cn]
  have fv : F v=w:=by change F (Yc t/Z t)=_;rw [map_div₀,fy,fz,mul_div_mul_left _ _ cn]
  have fw : F w=u:=by change F (Z t/Xc t)=_;rw [map_div₀,fz,fx,mul_div_mul_left _ _ cn]
  have one : u*v*w=1:=by dsimp only [u,v,w];field_simp
  have uv : u*v=Xc t/Z t:=by dsimp only [u,v];field_simp
  have x1 : Xc t/Z t≠1:=fun e=>xz ((div_eq_one_iff_eq zn).mp e)
  have diff : Yc t-Z t=t*(Xc t-Z t):=by unfold Xc Yc;ring
  have decode : param u=t:=by
    change slope (u*(F u)) (F u)=t
    rw [fu,uv];change (v-1)/(Xc t/Z t-1)=t
    apply (div_eq_iff (sub_ne_zero.mpr x1)).mpr
    change Yc t/Z t-1=t*(Xc t/Z t-1)
    field_simp [zn];linear_combination diff
  have nor : u^(M p)=1:=by
    rw [show M p=1+p+p*p by unfold M;ring,pow_add,pow_add,pow_one,pow_mul]
    change u*(F u)*F (F u)=1
    rwa [fu,fv]
  have free : u^p≠u:=by
    intro h
    have fix : F (param u)=param u := by
      change F (((F u)-1)/(u*(F u)-1))=((F u)-1)/(u*(F u)-1)
      change F u=u at h
      rw [h];simp only [map_div₀,map_sub,map_one,map_mul,h]
    rw [decode] at fix
    have tt : t*(1-t)=1:=by change F t*(1-t)=1 at twist;rwa [fix] at twist
    apply regular;unfold n;linear_combination -tt
  obtain ⟨r,hr,ur⟩:=realization nor free
  have curve : form (Xc t/Z t) (Yc t/Z t) 1=0:=by
    unfold form;field_simp
    unfold Xc Yc n Z;ring
  have affine:=(homogeneous (div_ne_zero xn zn) (div_ne_zero yn zn)).mpr curve
  have left : (Xc t/Z t)/(Yc t/Z t)=u:=div_div_div_cancel_right₀ zn _ _
  have right : (Xc t/Z t)⁻¹=w:=inv_div ..
  rw [left,right] at affine
  refine ⟨u,mem_biUnion.mpr ⟨r,(forward_iff hr ur).mpr ?_,ur⟩,decode⟩
  change u^2*F u+(F u)^2*F (F u)+(F (F u))^2*u=u+F u+F (F u)
  rw [fu,fv];exact affine

/-- Exact number of irreducible coefficient rows with an ordinary
public-index match at p when the partner is p+2. -/
theorem exact_count (po : 2<p) : (forwardRows p).card=(p+1)/3 := by
  let good:=(targets p).filter (fun t=>n t≠0)
  have cover : good⊆(source p).image param:=by
    intro t ht
    obtain ⟨target,nonzero⟩:=mem_filter.mp ht
    exact mem_image.mpr (lift_param po ((target_iff _).mp target) nonzero)
  have bound:= (card_le_card cover).trans card_image_le
  have split := filter_card_add_filter_neg_card_eq_card (s:=targets p) (p:=fun t=>n t=0)
  change _+good.card=(targets p).card at split
  rw [target_count] at split
  have sub : forwardRows p⊆family p:=filter_subset _ _
  have gc : (source p).card=3*(forwardRows p).card:=counted sub
  rw [gc] at bound
  have exc:=absences (p:=p)
  have upper:=sharp_upper (p:=p) po
  omega

/-- For twin primes larger than three, exactly one p-th of the irreducible
rows passes the ordinary trace at the smaller prime. -/
theorem twin_rate (hp : 3<p) (hq : (p+2).Prime) :
    p*(forwardRows p).card=(family p).card := by
  have p3 : ¬3∣p:=fun d=>by rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp d with h|h <;> omega
  have q3 : ¬3∣p+2:=fun d=>by rcases (Nat.dvd_prime hq).mp d with h|h <;> omega
  have mod3 : p%3=2:=by omega
  have base : CubicIrreducibleFamilyCount.baseSize p=1 :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬3∣p-1)).gcd_eq_one
  have d:=CubicIrreducibleFamilyCount.denominator (p:=p)
  rw [base,M] at d
  have count:=exact_count (p:=p) (by omega)
  have e : 3*(forwardRows p).card=p+1:=by omega
  have d' : 3*(family p).card=p^2+p:=by omega
  nlinarith only [d',congrArg (p*·) e]

open CubicSingleTwinTrace
open private local_read from PrimeFactors.CubicSingleTwinTrace

/-- At any index, the two supplied recurrence values characterize a permutation
of the actual irreducible cubic roots, with no hypothesis on the index. -/
theorem matching_readings {r : Row p} (hr : r∈family p) (j : ℕ) :
    r∈matching p j ↔ read r j=r.1 ∧ read r.swap j=r.2 := by
  obtain ⟨u,hu⟩:=card_pos.mp (by rw [three hr];decide)
  let v:=u^p
  let w:=v^p
  let f:=algebraMap (ZMod p) (Ext p)
  obtain ⟨S,back,_,_,_⟩:=orbit hr hu
  obtain ⟨A,B,norm⟩:=parameters hr hu
  have one : u*v*w=1:=by
    change u*u^p*(u^p)^p=1
    rwa [show M p=1+p+p*p by unfold M;ring,pow_add,pow_add,pow_one,pow_mul] at norm
  have atBase (a : ZMod p) : ((a.val:ℕ):Ext p)=f a :=
    (map_natCast f a.val).symm.trans (congrArg f (ZMod.natCast_zmod_val a))
  have aa : ((r.1.val:ℤ):Ext p)=u+v+w:=by simpa only [Int.cast_natCast,atBase] using A
  have bb : ((r.2.val:ℤ):Ext p)=u*v+u*w+v*w:=by simpa only [Int.cast_natCast,atBase] using B
  have test:=CubicPartnerExamples.two_readings_iff u v w _ _ aa bb one j
  simp only [Int.cast_natCast,atBase] at test
  rw [←f.injective.eq_iff (a:=read r j),←f.injective.eq_iff (a:=read r.swap j)]
  simp only [CubicSingleTwinTrace.read,map_intCast,Prod.snd_swap,Prod.fst_swap]
  rw [test,match_iff hr hu,S]
  change u^j∈({u,v,w}:Finset _) ↔ _
  have move (t : Ext p) : (t^p)^j=(t^j)^p:=by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  constructor
  · intro hm
    simp only [mem_insert,mem_singleton] at hm
    change CubicRootPermutation.roots (u^j) ((u^p)^j) (((u^p)^p)^j)=_
    rw [move (u^p),move u]
    rcases hm with h|h|h <;> rw [h] <;> unfold CubicRootPermutation.roots <;>
      simp only [v,w,back,add_comm,add_assoc,add_left_comm]
  · intro eq
    have mem : u^j∈CubicRootPermutation.roots (u^j) (v^j) (w^j):=by simp [CubicRootPermutation.roots]
    rw [eq] at mem
    simpa [CubicRootPermutation.roots] using mem

/-- Among the irreducible rows that pass the ordinary test, the ones also
passing the actual reciprocal reading number exactly zero or two. -/
theorem both_count (po : 2<p) :
    ((forwardRows p).filter (fun r=>read r.swap (p*(p+2))=r.2)).card=
      if p%7=2 then 2 else 0 := by
  rw [←CubicIrreducibleFamilyGap.twins po]
  congr 1;ext r
  simp only [forwardRows,mem_filter,local_read]
  constructor
  · rintro ⟨⟨hr,one⟩,two⟩
    exact (matching_readings hr _).mpr ⟨one,two⟩
  · intro hm
    have hr:=(mem_filter.mp hm).1
    obtain ⟨one,two⟩:=(matching_readings hr _).mp hm
    exact ⟨⟨hr,one⟩,two⟩

end PrimeFactors.CubicSingleTwinCount
