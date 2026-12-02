import PrimeFactors.QuadraticPartnerRoots
import PrimeFactors.ShortQuadraticRepresentatives
import PrimeFactors.DivisorWeightedTail

/-! # Counting roots of minus one by their primitive norm representatives -/

namespace PrimeFactors.NegativeSquareRootMean
open Finset QuadraticPartnerRoots

/-- At square modulus an asymmetric pigeonhole box omits the far corner.
For nonsquares the closed square-root box already has norm below 2d. -/
private theorem short {d : ℕ} (dp : 0<d) (r : ZMod d) :
    ∃ x y : ℤ,(x≠0 ∨ y≠0) ∧ x.natAbs^2+y.natAbs^2<2*d ∧ (x:ZMod d)=r*(y:ZMod d) := by
  by_cases square : d.sqrt^2=d
  · classical
    haveI : NeZero d:=⟨dp.ne'⟩
    let h:=d.sqrt
    have eq : h^2=d:=square
    have hp : 0<h := Nat.pos_of_ne_zero (fun e=>dp.ne' (by simp [←eq,e]))
    let f (z : Fin (h+1) × Fin h) : ZMod d := (z.1.val:ZMod d)-r*z.2.val
    have room : Fintype.card (ZMod d)<Fintype.card (Fin (h+1) × Fin h) := by
      simp only [ZMod.card,Fintype.card_prod,Fintype.card_fin]; nlinarith only [eq,hp]
    obtain ⟨a,b,ne,same⟩:=Fintype.exists_ne_map_eq_of_card_lt f room
    let x:ℤ:=(a.1.val:ℤ)-b.1.val
    let y:ℤ:=(a.2.val:ℤ)-b.2.val
    have xb : x.natAbs≤h := by dsimp [x]; have:=a.1.isLt; have:=b.1.isLt; omega
    have yb : y.natAbs<h := by dsimp [y]; have:=a.2.isLt; have:=b.2.isLt; omega
    refine ⟨x,y,?_,by have:=Nat.pow_le_pow_left xb 2; have:=Nat.pow_lt_pow_left yb (by decide : 2≠0); omega,?_⟩
    · by_cases xa : x=0
      · right; intro ya; apply ne; apply Prod.ext <;> apply Fin.ext <;> dsimp [x,y] at xa ya <;> omega
      · exact Or.inl xa
    · dsimp [x,y,f] at *; push_cast; linear_combination same
  · obtain ⟨x,y,nz,xb,yb,rel⟩:=ShortQuadraticRepresentatives.short_relation dp r
    have strict:=(Nat.sqrt_le' d).lt_of_ne square
    have ax:=(Nat.pow_le_pow_left xb 2).trans_lt strict
    have ay:=(Nat.pow_le_pow_left yb 2).trans_lt strict
    exact ⟨x,y,nz,by omega,rel⟩

private theorem abs_cast {d : ℕ} (x : ℤ) :
    (x.natAbs:ZMod d)=(x:ZMod d) ∨ (x.natAbs:ZMod d)= -(x:ZMod d) := by
  rcases Int.natAbs_eq x with pos|neg
  · exact Or.inl (by simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ→ZMod d) pos.symm)
  · have eq:=congrArg (Int.cast : ℤ→ZMod d) neg
    simp only [Int.cast_neg,Int.cast_natCast] at eq
    exact Or.inr (by rw [eq,neg_neg])

private theorem quadrant {d : ℕ} {r : ZMod d} (sq : r^2= -1) {x y : ℤ}
    (rel : (x:ZMod d)=r*(y:ZMod d)) :
    ∃ a b : ℕ,a^2+b^2=x.natAbs^2+y.natAbs^2 ∧ (a:ZMod d)=r*(b:ZMod d) := by
  have neg : (x.natAbs:ZMod d)=r*(y.natAbs:ZMod d) ∨ (x.natAbs:ZMod d)= -(r*(y.natAbs:ZMod d)) := by
    rcases abs_cast (d:=d) x with h|h <;> rcases abs_cast (d:=d) y with g|g <;> rw [h,g,rel] <;> simp
  rcases neg with eq|eq
  · exact ⟨_,_,rfl,eq⟩
  · exact ⟨_,_,Nat.add_comm ..,by rw [eq,mul_neg,←mul_assoc,←pow_two,sq]; ring⟩

private theorem unit_den {d a b : ℕ} (dp : 0<d) (r : ℕ) (sq : (r:ZMod d)^2= -1)
    (norm : a^2+b^2=d) (rel : (a:ZMod d)=(r:ZMod d)*b) : IsUnit (b:ZMod d) := by
  have mult : (d:ℤ)∣(a:ℤ)-(r:ℤ)*b := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ d).mp (by
    simp only [Int.cast_mul,Int.cast_natCast]; exact rel.symm)
  have disc : (d:ℤ)∣(r:ℤ)^2+1 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by push_cast; simp [sq])
  obtain ⟨k,eq⟩:=mult
  obtain ⟨h,hh⟩:=disc
  have norm' : (a:ℤ)^2+(b:ℤ)^2=d := by exact_mod_cast norm
  have ar : (a:ℤ)=r*b+d*k := by linarith only [eq]
  rw [ar] at norm'
  have one : (h*b+2*r*k)*(b:ℤ)+k^2*d=1 := by
    apply mul_left_cancel₀ (a:=(d:ℤ)) (by exact_mod_cast dp.ne')
    linear_combination norm' - (b:ℤ)^2*hh
  have co : IsCoprime (b:ℤ) (d:ℤ) := ⟨h*b+2*r*k,k^2,one⟩
  apply (ZMod.isUnit_iff_coprime b d).mpr
  simpa only [Int.gcd,Int.natAbs_natCast] using Int.isCoprime_iff_gcd_eq_one.mp co

/-- Every distinct modular root has at least one representation with both
coordinates positive and a unit denominator. The result includes nonsquarefree d. -/
theorem represent {d r : ℕ} (large : 1<d) (root : r∈lanes d true) :
    ∃ a b : ℕ,0<a ∧ 0<b ∧ a^2+b^2=d ∧ IsUnit (b:ZMod d) ∧ (a:ZMod d)=(r:ZMod d)*b := by
  haveI : Fact (1<d):=⟨large⟩
  have dp : 0<d := by omega
  have sq : (r:ZMod d)^2= -1 := by
    have e : (r^2+1)%d=0 := (mem_filter.mp root).2
    have cast:=(ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr (Nat.dvd_iff_mod_eq_zero.mpr e)
    push_cast at cast; exact eq_neg_of_add_eq_zero_left cast
  obtain ⟨x,y,nz,lim,rel⟩:=short dp (r:ZMod d)
  have divides : (d:ℤ)∣x^2+y^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp; push_cast; rw [rel,mul_pow,sq]; ring
  have nat : d∣x.natAbs^2+y.natAbs^2 := by
    apply Int.natCast_dvd_natCast.mp; push_cast
    simpa only [Int.natCast_natAbs,sq_abs] using divides
  have positive : 0<x.natAbs^2+y.natAbs^2 := by
    rcases nz with h|h <;> have:=pow_pos (Int.natAbs_pos.mpr h) 2 <;> omega
  obtain ⟨k,hk⟩:=nat
  have kpos : 0<k := Nat.pos_of_mul_pos_left (hk ▸ positive)
  have klim : k<2 := (Nat.mul_lt_mul_left dp).mp (by omega)
  have eq : x.natAbs^2+y.natAbs^2=d := by simpa [show k=1 by omega] using hk
  obtain ⟨a,b,norm,relation⟩:=quadrant sq rel
  obtain norm:=norm.trans eq
  have ub:=unit_den dp r sq norm relation
  have ur : IsUnit (r:ZMod d) := (isUnit_pow_iff (n:=2) (by decide)).mp (by rw [sq]; exact isUnit_one.neg)
  have ua : IsUnit (a:ZMod d) := relation ▸ ur.mul ub
  exact ⟨a,b,Nat.pos_of_ne_zero (fun e=>ua.ne_zero (by simp [e])),
    Nat.pos_of_ne_zero (fun e=>ub.ne_zero (by simp [e])),norm,ub,relation⟩


private noncomputable def points (T : ℕ) :=
  ((Icc 1 T.sqrt) ×ˢ (Icc 1 T.sqrt)).filter (fun z=>z.1^2+z.2^2≤T)

private theorem inject {d e r s a b : ℕ} (de : d=e) (hr : r<d) (hs : s<e)
    (unit : IsUnit (b : ZMod d)) (rr : (a:ZMod d)=r*b) (rs : (a:ZMod e)=s*b) : r=s := by
  subst e
  exact ((ZMod.natCast_eq_natCast_iff ..).mp (unit.mul_right_cancel (rr.symm.trans rs))).eq_of_lt_of_lt hr hs

private theorem larger (T : ℕ) : (∑d∈Icc 2 T,(lanes d true).card)≤(points T).card := by
  classical
  let R : Finset (Σ _ : ℕ, ℕ) := (Icc 2 T).sigma (fun d=>lanes d true)
  have both (w : R) := mem_sigma.mp w.property
  have inside (w : R) := mem_Icc.mp (both w).1
  choose a b ap bp eq ub rel using fun w : R => represent (show 1<w.val.1 by have:=inside w; omega) (both w).2
  let f (w : R) : ↥(points T) := ⟨(a w,b w),by
    have le := (eq w).le.trans (inside w).2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ap w,Nat.le_sqrt'.mpr (by dsimp only [Prod.fst,Prod.snd]; omega)⟩,
      mem_Icc.mpr ⟨bp w,Nat.le_sqrt'.mpr (by dsimp only [Prod.fst,Prod.snd]; omega)⟩⟩,le⟩⟩
  have inj : Function.Injective f := by
    intro w v same
    have aeq : a w=a v := congrArg (fun z : ↥(points T)=>z.val.1) same
    have beq : b w=b v := congrArg (fun z : ↥(points T)=>z.val.2) same
    have de : w.val.1=v.val.1 := (eq w).symm.trans (by simpa only [aeq,beq] using eq v)
    have rr : w.val.2=v.val.2 := inject de (mem_range.mp (mem_filter.mp (both w).2).1)
      (mem_range.mp (mem_filter.mp (both v).2).1) (ub w) (rel w) (by rw [aeq,beq]; exact rel v)
    exact Subtype.ext (Sigma.ext de (heq_of_eq rr))
  simpa only [Fintype.card_coe,R,card_sigma] using Fintype.card_le_of_injective f inj

/-- Count each individual root, including the root at modulus one. -/
theorem head (T : ℕ) : (∑ d∈Icc 1 T,(lanes d true).card)≤T := by
  by_cases zero : T=0
  · simp [zero]
  have tp : 0<T := Nat.pos_of_ne_zero zero
  have eq : Icc 1 T=Ioc 0 T := by ext i; simp; omega
  have from2 : Ioc 1 T=Icc 2 T := by ext i; simp; omega
  have at1 : (∑ d∈Ioc 0 1,(lanes d true).card)=1 := by decide +kernel
  rw [eq,←sum_Ioc_consecutive _ (by decide : 0≤1) tp,from2,at1]
  have cols := larger T
  let h:=T.sqrt
  let rect := (Icc 1 h) ×ˢ (Icc 1 h)
  have rectCard : rect.card=h^2 := by simp [rect,pow_two]
  have subset : points T⊆rect := filter_subset ..
  have square : h^2≤T := Nat.sqrt_le' T
  by_cases equal : h^2=T
  · have hp : 0<h := Nat.pos_of_ne_zero (fun e=>zero (by simp [←equal,e]))
    have corner : (h,h)∈rect := mem_product.mpr ⟨mem_Icc.mpr ⟨hp,le_rfl⟩,mem_Icc.mpr ⟨hp,le_rfl⟩⟩
    have smaller : points T⊆rect.erase (h,h) := by
      intro z hz
      refine mem_erase.mpr ⟨?_,subset hz⟩
      intro hz'
      have cap := (mem_filter.mp hz).2
      subst z; change h^2+h^2≤T at cap; omega
    have count:=card_le_card smaller
    rw [card_erase_of_mem corner,rectCard,equal] at count
    omega
  · have count:=card_le_card subset
    rw [rectCard] at count; omega

/-- The two roots at 5 and 25 remain distinct. The square endpoints 1,4,25
are covered without granting a second copy for the corner. -/
theorem controls :
    (lanes 1 true).card=1 ∧ (lanes 2 true).card=1 ∧ (lanes 3 true).card=0 ∧
    (lanes 4 true).card=0 ∧ lanes 5 true={2,3} ∧ lanes 25 true={7,18} := by decide +kernel


private theorem partial_count {T : ℕ} (n : ℕ) :
    (∑i∈range n,(((lanes (T+i+1) true).card:ℝ)-1)) ≤ T := by
  have reindex : Ioc T (T+n)=Ico (T+1) ((T+1)+n) := by ext i; simp; omega
  have le : (∑d∈Ioc T (T+n),(lanes d true).card)≤T+n := by
    apply le_trans _ (head (T+n))
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun d hd=>mem_Icc.mpr ⟨by have:=(mem_Ioc.mp hd).1; omega,(mem_Ioc.mp hd).2⟩
    · intros; omega
  rw [reindex,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left] at le
  have same (i : ℕ) : T+1+i=T+i+1 := by omega
  simp only [same] at le
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  have lr : (∑i∈range n,((lanes (T+i+1) true).card:ℝ))≤(T:ℝ)+n := by exact_mod_cast le
  linarith

/-- A bound for the reciprocal-square sum on every finite tail, at any
positive cutoff T. Partial summation costs a factor two. -/
theorem reciprocal {T : ℕ} (tp : 0<T) (U : ℕ) :
    (∑i∈range U, ((lanes (T+i+1) true).card:ℝ)/((T:ℝ)+i+1)^2)≤(2:ℝ)/T := by
  let w (i : ℕ):ℝ:=1/((T:ℝ)+i+1)^2
  let g (i : ℕ):ℝ:=((lanes (T+i+1) true).card:ℝ)-1
  have tr : 0<(T:ℝ) := by exact_mod_cast tp
  have decrease (n : ℕ) : w (n+1) ≤ w n := by
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_left₀ (by positivity); push_cast; linarith
  have parts (n : ℕ) :
      (∑i∈range n, w i*g i) ≤ (T:ℝ)*w 0+w n*((∑i∈range n,g i)-T) := by
    induction n with
    | zero=>simp; ring_nf; rfl
    | succ n ih=>
      rw [sum_range_succ,sum_range_succ]
      have negative : (∑i∈range n,g i)+g n-(T:ℝ)≤0 := by
        have h:=partial_count (T:=T) (n+1); change (∑i∈range (n+1),g i)≤T at h
        rw [sum_range_succ] at h; linarith
      have compare:=mul_le_mul_of_nonpos_right (decrease n) negative
      linarith only [add_le_add_right ih (w n*g n),compare,
        show w n*((∑i∈range n,g i)+g n-(T:ℝ))=w n*((∑i∈range n,g i)-T)+w n*g n by ring]
  have first : (∑i∈range U,w i*g i)≤(T:ℝ)*w 0 :=
    (parts U).trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (by dsimp [w]; positivity) (sub_nonpos.mpr (partial_count U))))
  have second := (weakPhase_square_tail tp U).trans (sub_le_self _ (by positivity))
  have start : (T:ℝ)*w 0 ≤ 1/T := by
    dsimp [w]; push_cast; rw [add_zero,mul_one_div]
    apply (div_le_div_iff₀ (by positivity) tr).mpr
    nlinarith
  calc _ = (∑i∈range U,w i*g i)+(∑i∈range U,w i) := by
             rw [←sum_add_distrib]; apply sum_congr rfl; intro i _; dsimp [g,w]; ring
       _ ≤ 1/T+1/T := add_le_add (first.trans start) second
       _ = _ := by ring

/-- Weighted integer floor-square tail, with a constant uniform in the cutoff. -/
theorem floor_square_at {T : ℕ} (tp : 0<T) (U : ℕ) :
    T*(∑i∈range U,(lanes (T+i+1) true).card*(U/(T+i+1))^2)≤2*U^2 := by
  have h:=reciprocal tp U
  have cost : ((∑i∈range U,(lanes (T+i+1) true).card*(U/(T+i+1))^2:ℕ):ℝ)≤
      (U:ℝ)^2*2/T := by
    push_cast
    calc _ ≤ (U:ℝ)^2*(∑i∈range U, ((lanes (T+i+1) true).card:ℝ)/((T:ℝ)+i+1)^2) := by
               rw [mul_sum]; apply sum_le_sum; intro i _
               have round := Nat.cast_div_le (α:=ℝ) (m:=U) (n:=T+i+1)
               have sq:=pow_le_pow_left₀ (by positivity) round 2
               have mul:=mul_le_mul_of_nonneg_left sq (by positivity : 0≤((lanes (T+i+1) true).card:ℝ))
               push_cast at mul ⊢
               exact mul.trans_eq (by rw [div_pow]; ring)
         _ ≤ _ := by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left h (sq_nonneg (U:ℝ))
  have out := (le_div_iff₀ (by exact_mod_cast tp : 0<(T:ℝ))).mp cost
  have final : (T:ℝ)*(∑i∈range U,(lanes (T+i+1) true).card*(U/(T+i+1))^2:ℕ)≤2*(U:ℝ)^2 := by
    linarith only [out]
  exact_mod_cast final

theorem floor_square (b U : ℕ) :
    2^b*(∑i∈range U,(lanes (2^b+i+1) true).card*(U/(2^b+i+1))^2)≤2*U^2 :=
  floor_square_at (by positivity) U

end PrimeFactors.NegativeSquareRootMean
