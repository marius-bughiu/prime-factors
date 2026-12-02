import PrimeFactors.UnitRunCounts
import PrimeFactors.SquareWavePhase

/-! # Exact autocorrelation of a pair of square waves under a common shift -/

namespace PrimeFactors.SquareWaveShiftCorrelation

open Finset

private theorem abs_sign (w i : ℕ) : |sign w i|=1 := by simp [sign,abs_pow]

private theorem blocks (b c : ℕ) (f : ℕ→ℚ) :
    (∑i∈range (b*c),f i)=∑j∈range b,∑r∈range c,f (j*c+r) := by
  induction b with
  | zero=>simp
  | succ b ih=>rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

private theorem coprime_sum {h k : ℕ} (hp : 0<h) (kp : 0<k) (cop : h.Coprime k)
    (f g : ℕ→ℚ) : (∑z∈range (h*k), f (z%h)*g (z%k))=
      (∑x∈range h,f x)*(∑y∈range k,g y) := by
  rw [sum_mul_sum,←sum_product']
  apply sum_bij (fun z _=>(z%h,z%k))
  · intro z _; exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),mem_range.mpr (Nat.mod_lt _ kp)⟩
  · intro x hx y hy same
    have e:Nat.ModEq (h*k) x y:=(Nat.modEq_and_modEq_iff_modEq_mul cop).mp
      ⟨congrArg Prod.fst same,congrArg Prod.snd same⟩
    exact e.eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  · rintro ⟨x,y⟩ inRect
    obtain ⟨hx,hy⟩:=mem_product.mp inRect
    let z:=Nat.chineseRemainder cop x y
    exact ⟨z.val,mem_range.mpr (Nat.chineseRemainder_lt_mul cop x y hp.ne' kp.ne'),
      Prod.ext (Eq.trans z.property.1 (Nat.mod_eq_of_lt (mem_range.mp hx)))
        (Eq.trans z.property.2 (Nat.mod_eq_of_lt (mem_range.mp hy)))⟩
  · intros; rfl

private theorem residue_sign {w : ℕ} (wp : 0<w) (z t : ℕ) :
    sign w z*sign w (z+t)=sign w ((z%w)+t) := by
  have rep := Nat.mod_add_div z w
  have eq : z+t=(z%w+t)+w*(z/w) := by omega
  simp only [sign,eq,Nat.add_mul_div_left _ _ wp,pow_add]
  rw [mul_left_comm,←pow_add,←two_mul,pow_mul]; norm_num

private theorem shift_sum {w : ℕ} (wp : 0<w) (t : ℕ) :
    (∑z∈range w, sign w (z+t))=w*triangle w t := by
  let a:=t%w
  have al : a<w:=Nat.mod_lt _ wp
  have term (z : ℕ) (hz : z<w) : sign w (z+t)=
      (if z<w-a then sign w t else -(sign w t)) := by
    have e : z+t=(z+a)+w*(t/w) := by dsimp [a]; have:=Nat.mod_add_div t w; omega
    rw [sign,e,Nat.add_mul_div_left _ _ wp,pow_add]
    by_cases small : z<w-a
    · rw [if_pos small,Nat.div_eq_of_lt (by omega),pow_zero,one_mul]; rfl
    · rw [if_neg small,Nat.div_eq_of_lt_le (k:=1) (by omega) (by omega),pow_one,neg_one_mul]
      rfl
  have cut : ((range w).filter fun z=>z<w-a)=range (w-a) := by ext z; simp; omega
  have cut' : ((range w).filter fun z=>¬z<w-a)=Ico (w-a) w := by ext z; simp; omega
  rw [sum_congr rfl (fun z hz=>term z (mem_range.mp hz)),sum_ite,cut,cut',sum_const,sum_const,
    card_range,Nat.card_Ico,show w-(w-a)=a by omega]
  have wr : (w:ℚ)≠0 := by exact_mod_cast wp.ne'
  simp only [nsmul_eq_mul,Nat.cast_sub al.le,triangle]
  change ((w:ℚ)-a)*sign w t+a*(-sign w t)=(w:ℚ)*(sign w t*(1-2*(a:ℚ)/w))
  field_simp; ring

/-- A translated product of two coprime-period signs averages exactly to the
product of the two triangular autocorrelations on this integer grid. -/
theorem whole_shift {h k : ℕ} (hp : 0<h) (kp : 0<k) (cop : h.Coprime k) (s : ℕ) :
    (∑z∈range (h*k), (sign h z*sign h (z+s))*(sign k z*sign k (z+s)))=
      (h:ℚ)*k*(triangle h s*triangle k s) := by
  simp only [residue_sign hp,residue_sign kp]
  rw [coprime_sum hp kp cop (fun z=>sign h (z+s)) (fun z=>sign k (z+s)),
    shift_sum hp,shift_sum kp]; ring

private theorem step {w : ℕ} (wp : 0<w) (t : ℕ) :
    triangle w (t+1)=triangle w t-2*sign w t/w := by
  let a:=t%w
  have al : a<w:=Nat.mod_lt _ wp
  have wr : (w:ℚ)≠0 := by exact_mod_cast wp.ne'
  have e : t+1=(a+1)+w*(t/w) := by dsimp [a]; have:=Nat.mod_add_div t w; omega
  unfold triangle; nth_rw 1 [sign,e]
  rw [Nat.add_mul_div_left _ _ wp,pow_add]
  nth_rw 1 [e]
  rw [Nat.add_mul_mod_self_left]
  by_cases small : a+1<w
  · rw [Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small,pow_zero,one_mul]
    change (-1:ℚ)^(t/w)*(1-2*((a+1:ℕ):ℚ)/w)=sign w t*(1-2*(a:ℚ)/w)-2*sign w t/w
    dsimp [sign]; push_cast; ring
  · have eq : a+1=w := by omega
    rw [eq,Nat.div_self wp,Nat.mod_self,pow_one,neg_one_mul]
    have ar : (a:ℚ)+1=w := by exact_mod_cast eq
    change -sign w t*(1-2*(0:ℚ)/w)=sign w t*(1-2*(a:ℚ)/w)-2*sign w t/w
    field_simp; linear_combination 2*sign w t*ar

private theorem refined (w : ℕ) {v : ℕ} (vp : 0<v) (z r : ℕ) (rl : r<v) :
    sign (w*v) (z*v+r)=sign w z := by
  have eq : (z*v+r)/v=z := by rw [Nat.add_comm,Nat.mul_comm z v,Nat.add_mul_div_left _ _ vp,
    Nat.div_eq_of_lt rl,zero_add]
  rw [sign,sign, Nat.mul_comm w v, ←Nat.div_div_eq_div_mul,eq]

/-- Linear interpolation between the two adjacent integer shifts gives the
one-wave correlation on a v-fold subdivision. -/
theorem interpolate {w v : ℕ} (wp : 0<w) (vp : 0<v) (s : ℕ) :
    triangle (w*v) s=
    (1-(s%v:ℕ)/(v:ℚ))*triangle w (s/v)+(s%v:ℕ)/(v:ℚ)*triangle w (s/v+1) := by
  let q:=s/v
  let r:=s%v
  have rl : r<v:=Nat.mod_lt _ vp
  have qr : s=q*v+r:=by dsimp [q,r]; rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  have mod : s%(w*v)=(q%w)*v+r := by
    have l : (q%w)*v+r<w*v := by
      have m:=Nat.mul_le_mul_right v (show q%w+1≤w from Nat.mod_lt _ wp)
      rw [Nat.add_mul] at m; omega
    have ex : s=((q%w)*v+r)+(w*v)*(q/w) := by
      have e:=congrArg (·*v) (Nat.mod_add_div q w)
      dsimp only at e; rw [Nat.add_mul] at e; rw [qr]; nlinarith only [e]
    rw [ex,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]
  have same : sign (w*v) s=sign w q := qr ▸ refined w vp q r rl
  rw [step wp]
  simp only [triangle,mod,same]
  change sign w q*(1-2*((q%w*v+r:ℕ):ℚ)/(w*v:ℕ))=_
  have wr : (w:ℚ)≠0 := by exact_mod_cast wp.ne'
  have vr : (v:ℚ)≠0 := by exact_mod_cast vp.ne'
  change _=(1-(r:ℚ)/v)*(sign w q*(1-2*(q%w:ℕ)/(w:ℚ)))+
    (r:ℚ)/v*(sign w q*(1-2*(q%w:ℕ)/(w:ℚ))-2*sign w q/w)
  push_cast; field_simp; ring


/-- Product of both signs before and after the shift. -/
noncomputable def moved (h k v s i : ℕ) : ℚ :=
  (sign (h*v) i*sign (h*v) (i+s))*(sign (k*v) i*sign (k*v) (i+s))

private theorem slice {h k v : ℕ} (vp : 0<v) (s z r : ℕ) (rl : r<v) :
    let a:=s/v + (if r<v-s%v then 0 else 1)
    moved h k v s (z*v+r)=(sign h z*sign h (z+a))*(sign k z*sign k (z+a)) := by
  intro a
  let l:=s%v
  have ll : l<v:=Nat.mod_lt _ vp
  have sl : s=(s/v)*v+l := by dsimp [l]; rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  have sr : z*v+r+s=(z+s/v)*v+(r+l) := by nth_rw 1 [sl]; ring
  unfold moved
  rw [refined h vp _ _ rl,refined k vp _ _ rl,sr]
  by_cases small : r<v-l
  · have tt : r+l<v := by omega
    rw [refined h vp _ _ tt,refined k vp _ _ tt]
    simp [a,show r<v-s%v from small]
  · have ll' : r+l-v<v := by omega
    have e : (z+s/v)*v+(r+l)=(z+s/v+1)*v+(r+l-v) := by simp only [Nat.add_mul,one_mul]; omega
    rw [e,refined h vp _ _ ll',refined k vp _ _ ll']
    simp [a,show ¬r<v-s%v from small,Nat.add_assoc]

private theorem splits (A B : ℚ) (v r : ℕ) (rl : r≤v) :
    (∑j∈range v,if j<v-r then A else B)=((v:ℚ)-r)*A+r*B := by
  have left : ((range v).filter fun z=>z<v-r)=range (v-r) := by ext z; simp; omega
  have right : ((range v).filter fun z=>¬z<v-r)=Ico (v-r) v := by ext z; simp; omega
  rw [sum_ite,left,right,sum_const,sum_const,card_range,Nat.card_Ico,show v-(v-r)=r by omega]
  simp [nsmul_eq_mul,Nat.cast_sub rl]

/-- Fine cells split between exactly two consecutive coarse-grid shifts.
Both waves round in the same direction on each slice. -/
theorem mixture {h k v : ℕ} (hp : 0<h) (kp : 0<k) (vp : 0<v) (cop : h.Coprime k) (s : ℕ) :
    let q:=s/v
    let r:ℚ:=(s%v:ℕ)/v
    (∑i∈range (h*k*v),moved h k v s i)/(h*k*v:ℕ)=
      (1-r)*(triangle h q*triangle k q)+r*(triangle h (q+1)*triangle k (q+1)) := by
  intro q r
  rw [blocks,sum_comm]
  have sl (j) (jl:j<v) := sum_congr (rfl : range (h*k)=range (h*k)) (fun z _=>slice (h:=h) (k:=k) vp s z j jl)
  have sw (j) (jl:j<v) : (∑z∈range (h*k),moved h k v s (z*v+j))=
      if j<v-s%v then (h:ℚ)*k*(triangle h q*triangle k q)
      else (h:ℚ)*k*(triangle h (q+1)*triangle k (q+1)) := by
    rw [sl j jl]
    by_cases small : j<v-s%v
    · simp only [if_pos small,Nat.add_zero]; exact whole_shift hp kp cop q
    · simp only [if_neg small]; exact whole_shift hp kp cop (q+1)
  rw [sum_congr rfl (fun j hj=>sw j (mem_range.mp hj)),splits _ _ v (s%v) (Nat.mod_lt s vp).le]
  have hn : (h:ℚ)≠0:=by exact_mod_cast hp.ne'
  have kn : (k:ℚ)≠0:=by exact_mod_cast kp.ne'
  have vn : (v:ℚ)≠0:=by exact_mod_cast vp.ne'
  dsimp only [r]; push_cast; field_simp; ring

/-- The extra correlation from the shared fine residue is exactly a signed
Bernoulli variance divided by the product of the coprime periods. -/
theorem correction {h k v : ℕ} (hp : 0<h) (kp : 0<k) (vp : 0<v) (cop : h.Coprime k) (s : ℕ) :
    let r:ℚ:=(s%v:ℕ)/v
    (∑i∈range (h*k*v),moved h k v s i)/(h*k*v:ℕ)-
        triangle (h*v) s*triangle (k*v) s=
      (sign h (s/v)*sign k (s/v))*4*r*(1-r)/((h:ℚ)*k) := by
  intro r
  rw [mixture hp kp vp cop,interpolate hp vp,interpolate kp vp,step hp,step kp]
  dsimp only [r]; ring

/-- Absolute covariance bound for all integral shifts and positive subdivisions. -/
theorem shift_bound {h k v : ℕ} (hp : 0<h) (kp : 0<k) (vp : 0<v) (cop : h.Coprime k) (s : ℕ) :
    |(∑i∈range (h*k*v),moved h k v s i)/(h*k*v:ℕ)-
        triangle (h*v) s*triangle (k*v) s|≤1/((h:ℚ)*k) := by
  rw [correction hp kp vp cop,abs_div,abs_of_nonneg (by positivity : 0≤(h:ℚ)*k)]
  let r:ℚ:=(s%v:ℕ)/v
  have vr : 0<(v:ℚ):=by exact_mod_cast vp
  have ge : 0≤r:=by dsimp [r]; positivity
  have le : r≤1:=by dsimp [r]; rw [div_le_one vr]; exact_mod_cast (Nat.mod_lt s vp).le
  change |sign h (s/v)*sign k (s/v)*4*r*(1-r)|/((h:ℚ)*k)≤_
  simp only [abs_mul,abs_sign,one_mul,one_mul,abs_of_nonneg ge,abs_of_nonneg (sub_nonneg.mpr le)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_num; nlinarith only [sq_nonneg (2*r-1)]

end PrimeFactors.SquareWaveShiftCorrelation
