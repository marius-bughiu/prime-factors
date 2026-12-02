import PrimeFactors.EqualProductWaveFifth

/-! # Exact orbit imbalance for three stationary square-wave signs -/

namespace PrimeFactors.SquareWaveSharedDivisor

open Finset SquareWaveShiftCorrelation SquareWaveDisagreement
open private PrimeFactors.SquareWaveDisagreement.full PrimeFactors.SquareWaveDisagreement.full_bit
  PrimeFactors.SquareWaveDisagreement.per PrimeFactors.SquareWaveDisagreement.sum_rotate
  PrimeFactors.SquareWaveDisagreement.stay PrimeFactors.SquareWaveDisagreement.values
  from PrimeFactors.SquareWaveDisagreement

private theorem residue_sum {a d : ℕ} (dp : 0<d) (unit : a.Coprime d) (q : ℕ) (f : ℕ→ℚ) :
    (∑j∈range d, f ((a*j+q)%d))=∑j∈range d, f j := by
  let g (j : ℕ):=(a*j+q)%d
  have inj : Set.InjOn g ↑(range d) := by
    intro x hx y hy same
    have eq : a*x+q ≡ a*y+q [MOD d] :=same
    have red : a*x ≡ a*y [MOD d]:=(Nat.ModEq.refl q).add_right_cancel eq
    exact (red.cancel_left_of_coprime unit.symm).eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  have sub : (range d).image g⊆range d := by
    intro z hz; obtain ⟨j,_,rfl⟩:=mem_image.mp hz; exact mem_range.mpr (Nat.mod_lt _ dp)
  have setEq : (range d).image g=range d:=eq_of_subset_of_card_le sub (by rw [card_image_of_injOn inj])
  calc _ = ∑j∈(range d).image g, f j := (sum_image inj).symm
       _ = _ := by rw [setEq]

/-- Summing one sign on a coprime orbit of length d yields zero when d is
even. It yields exactly one excess sign, either way, when d is odd. -/
theorem orbit_sign {d a : ℕ} (dp : 0<d) (unit : a.Coprime d) (i : ℕ) :
    |∑j∈range d,sign d (i+2*a*j)|=(d%2:ℕ) := by
  let p:=i%2
  have pp : p<2:=Nat.mod_lt _ (by decide)
  have single (j : ℕ) : sign d (i+2*a*j)=sign d (p+2*((a*j+i/2)%d)) := by
    let x:=a*j+i/2
    have e : i+2*a*j=(p+2*(x%d))+(2*d)*(x/d) := by
      have one:=Nat.mod_add_div i 2
      have two:=congrArg (2*·) (Nat.mod_add_div x d)
      simp only [Nat.mul_add,←Nat.mul_assoc] at two; dsimp [p,x] at *; rw [Nat.mul_assoc 2 a j]; omega
    rw [e]; apply PrimeFactors.SquareWaveDisagreement.stay dp; exact dvd_mul_right ..
  rw [sum_congr rfl (fun j _=>single j),residue_sum dp unit (i/2) (fun j=>sign d (p+2*j))]
  let cut:=(d+1-p)/2
  have cb : cut≤d:=by dsimp [cut]; omega
  have term (j : ℕ) (jl : j<d) : sign d (p+2*j)=if j<cut then 1 else -1 := by
    unfold sign; dsimp [cut]
    by_cases small : p+2*j<d
    · rw [if_pos (by omega),Nat.div_eq_of_lt small,pow_zero]
    · rw [if_neg (by omega),Nat.div_eq_of_lt_le (k:=1) (by omega) (by omega),pow_one]
  have lo : ((range d).filter fun j=>j<cut)=range cut := by ext j; simp; omega
  have hi : ((range d).filter fun j=>¬j<cut)=Ico cut d := by ext j; simp; omega
  rw [sum_congr rfl (fun j hj=>term j (mem_range.mp hj)),sum_ite,lo,hi,sum_const,sum_const,
    card_range,Nat.card_Ico]
  simp only [nsmul_eq_mul,Nat.cast_sub cb,mul_one,mul_neg_one]
  rcases Nat.mod_two_eq_zero_or_one d with even|odd
  · have eq : 2*cut=d := by dsimp [cut]; omega
    have eq' : (2:ℚ)*cut=d := by exact_mod_cast eq
    rw [even]; simp only [Nat.cast_zero,abs_eq_zero]; linarith
  · rcases Nat.mod_two_eq_zero_or_one i with e|e
    · have eq : 2*cut=d+1 := by dsimp [cut,p]; omega
      have eq' : (2:ℚ)*cut=d+1 := by exact_mod_cast eq
      rw [odd,abs_of_nonneg (by linarith)]; push_cast; linarith
    · have eq : 2*cut+1=d := by dsimp [cut,p]; omega
      have eq' : (2:ℚ)*cut+1=d := by exact_mod_cast eq
      rw [odd,abs_of_nonpos (by linarith)]; push_cast; linarith

/-- The selected shift acts on just one of the four signs. -/
theorem exists_step {h k u v d : ℕ} (hp : 0<h) (vp : 0<v)
    (hk : h.Coprime k) (uv : u.Coprime v) (dp : 0<d) (dh : d∣h) (dv : d∣v) :
    ∃ S : ℕ, (∀ i, |∑j∈range d,sign (h*v) (i+S*j)|=(d%2:ℕ)) ∧
      2*(k*v)∣S ∧ 2*(h*u)∣S ∧ 2*(k*u)∣S := by
  obtain ⟨x,hx⟩:=dh
  obtain ⟨y,hy⟩:=dv
  let z:=x*v
  have zp : 0<z:=Nat.mul_pos (Nat.pos_of_mul_pos_left (hx ▸ hp)) vp
  let a:=k*u
  let S:=2*z*a
  have divid : h*v=d*z:=by rw [hx]; dsimp [z];ring
  have unit : a.Coprime d := Nat.coprime_mul_iff_left.mpr
    ⟨hk.symm.of_dvd_right ⟨x,hx⟩,uv.of_dvd_right ⟨y,hy⟩⟩
  refine ⟨S,?_,⟨x*u,by dsimp [S,z,a];ring⟩,⟨y*k,by dsimp [S,z,a];rw [hx,hy];ring⟩,
    ⟨z,by dsimp [S,a];ring⟩⟩
  intro i
  have eq (j : ℕ) : sign (h*v) (i+S*j)=sign d (i/z+2*a*j) := by
    unfold sign; rw [divid,Nat.mul_comm d z,←Nat.div_div_eq_div_mul,
      show S*j=z*(2*a*j) by dsimp [S];ring,Nat.add_mul_div_left _ _ zp]
  simpa only [eq] using orbit_sign dp unit (i/z)

/-- A common divisor of h and v fixes three signs. Each d-point orbit can
have at most d%2 excess of either value, uniformly in the initial cell. -/
theorem shared {h k u v d : ℕ} (hp : 0<h) (kp : 0<k) (up : 0<u) (vp : 0<v)
    (hk : h.Coprime k) (uv : u.Coprime v) (dp : 0<d) (dh : d∣h) (dv : d∣v) :
    |1-2*distance h k u v|≤(d%2:ℕ)/(d:ℚ) := by
  obtain ⟨S,first,dkv,dhu,dku⟩:=exists_step hp vp hk uv dp dh dv
  let L:=length h k u v
  have orbit (i : ℕ) : |∑j∈range d,PrimeFactors.SquareWaveDisagreement.full h k u v (i+S*j)|=(d%2:ℕ) := by
    let c:=sign (k*v) i*(sign (h*u) i*sign (k*u) i)
    have one (j : ℕ) : PrimeFactors.SquareWaveDisagreement.full h k u v (i+S*j)=
        sign (h*v) (i+S*j)*c := by
      unfold PrimeFactors.SquareWaveDisagreement.full
      rw [PrimeFactors.SquareWaveDisagreement.stay (Nat.mul_pos kp vp) (dkv.trans (dvd_mul_right S j)),
        PrimeFactors.SquareWaveDisagreement.stay (Nat.mul_pos hp up) (dhu.trans (dvd_mul_right S j)),
        PrimeFactors.SquareWaveDisagreement.stay (Nat.mul_pos kp up) (dku.trans (dvd_mul_right S j))]
      dsimp [c]; ring
    rw [sum_congr rfl (fun j _=>one j),←sum_mul,abs_mul,first]
    have signs (w : ℕ) : |sign w i|=1:=by simp [sign,abs_pow]
    simp [c,abs_mul,signs]
  let F:=PrimeFactors.SquareWaveDisagreement.full h k u v
  have p : Function.Periodic F L:=by
    intro i; change PrimeFactors.SquareWaveDisagreement.full h k u v (i+L)=_
    simp only [F,PrimeFactors.SquareWaveDisagreement.full_bit]
    exact congrArg (fun x : ℚ=>1-2*x) (PrimeFactors.SquareWaveDisagreement.per hp kp up vp i)
  have cap := (abs_sum_le_sum_abs (fun i=>∑j∈range d,F (i+S*j)) (range L)).trans
    (le_of_eq (sum_congr rfl (fun i _=>orbit i)))
  rw [sum_comm] at cap
  simp only [PrimeFactors.SquareWaveDisagreement.sum_rotate p,sum_const,card_range,nsmul_eq_mul] at cap
  have sum : (∑i∈range L,F i)=(L:ℚ)-2*(hits h k u v:ℚ) := by
    simp only [F,PrimeFactors.SquareWaveDisagreement.full_bit,sum_sub_distrib,sum_const,card_range,
      nsmul_eq_mul,mul_one,←mul_sum,hits,Nat.cast_sum,L]
  rw [sum,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at cap
  have lp : 0<L:=by dsimp [L,length]; positivity
  have lr : 0<(L:ℚ):=by exact_mod_cast lp
  have dr : 0<(d:ℚ):=by exact_mod_cast dp
  change |1-2*((hits h k u v:ℚ)/L)|≤_
  rw [show 1-2*((hits h k u v:ℚ)/L)=((L:ℚ)-2*(hits h k u v:ℚ))/L by field_simp,
    abs_div,abs_of_pos lr]
  apply (div_le_div_iff₀ lr dr).mpr
  linarith only [cap]


open private PrimeFactors.EqualProductWaveFifth.flip_left PrimeFactors.EqualProductWaveFifth.flip_right
  from PrimeFactors.EqualProductWaveFifth

theorem any_shared {h k u v d : ℕ} (hp : 0<h) (kp : 0<k) (up : 0<u) (vp : 0<v)
    (hk : h.Coprime k) (uv : u.Coprime v) (dp : 0<d) (left : d∣h ∨ d∣k) (right : d∣u ∨ d∣v) :
    |1-2*distance h k u v|≤(d%2:ℕ)/(d:ℚ) := by
  rcases left with dh|dk <;> rcases right with du|dv
  · rw [PrimeFactors.EqualProductWaveFifth.flip_right]
    exact shared hp kp vp up hk uv.symm dp dh du
  · exact shared hp kp up vp hk uv dp dh dv
  · rw [PrimeFactors.EqualProductWaveFifth.flip_left,PrimeFactors.EqualProductWaveFifth.flip_right]
    exact shared kp hp vp up hk.symm uv.symm dp dk du
  · rw [PrimeFactors.EqualProductWaveFifth.flip_left]
    exact shared kp hp up vp hk.symm uv dp dk dv

/-- All reduced rows whose base and dilation products share any prime
satisfy the proposed one-third bound, on both sides. -/
theorem one_third {h k u v : ℕ} (hp : 0<h) (kp : 0<k) (up : 0<u) (vp : 0<v)
    (hk : h.Coprime k) (uv : u.Coprime v) (share : ¬(h*k).Coprime (u*v)) :
    1/3≤distance h k u v ∧ distance h k u v≤2/3 := by
  obtain ⟨p,prime,dl,dr⟩:=Nat.Prime.not_coprime_iff_dvd.mp share
  have cap:=any_shared hp kp up vp hk uv prime.pos (prime.dvd_mul.mp dl) (prime.dvd_mul.mp dr)
  have size : (p%2:ℕ)/(p:ℚ)≤1/3 := by
    by_cases two : p=2
    · norm_num [two]
    · have range : 3≤p:=by have:=prime.two_le; omega
      apply (div_le_div_iff₀ (by exact_mod_cast prime.pos) (by norm_num)).mpr
      exact_mod_cast (show (p%2)*3≤1*p by omega)
  obtain ⟨low,hi⟩:=abs_le.mp (cap.trans size)
  constructor <;> linarith

end PrimeFactors.SquareWaveSharedDivisor
