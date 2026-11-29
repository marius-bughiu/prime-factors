import Mathlib.Tactic
import Mathlib.Algebra.CharP.Two

/-! # Halving the finite floor sum in the seventh bit

An odd multiplier m selects odd k with mk equal to 3 or 5 modulo 8.
The parity of the sum of floor(mk/T) in the lower half is unchanged on
halving a dyadic T down to 16. -/

namespace PrimeFactors.NegativeEightFloorParity

open Finset
abbrev Bit := ZMod 2

/-- Selector for the two odd residue classes with v₂(j⁸−1)=5. -/
def lane (m k : ℕ) : ℕ := if m*k%8=3 ∨ m*k%8=5 then 1 else 0

/-- A sum of ordinary floors, reduced modulo two after selection. -/
noncomputable def reading (m t : ℕ) : Bit :=
  ∑ k∈range (t/2),(lane m k:Bit)*(m*k/t:ℕ)

private theorem lane_period (m k b : ℕ) : lane m (8*b+k)=lane m k := by
  simp only [lane,show m*(8*b+k)=m*k+8*(m*b) by ring,Nat.add_mul_mod_self_left]

private theorem lane_reduce (m k : ℕ) : lane m k=lane (m%8) k := by
  unfold lane
  rw [Nat.mod_mul_mod]

private theorem lane_count (m b : ℕ) (odd : Odd m) : ∑ k∈range (8*b),lane m k=2*b := by
  have first : ∑ k∈range 8,lane m k=2 := by
    have table : ∀ r : Fin 8, Odd r.val → ∑ k∈range 8,lane r.val k=2 := by decide
    simpa only [←lane_reduce] using (table ⟨m%8,Nat.mod_lt _ (by decide)⟩
      (Nat.odd_iff.mpr (by rw [Nat.mod_mod_of_dvd _ (by decide : 2∣8)]; exact Nat.odd_iff.mp odd)))
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ,sum_range_add,ih]; simp_rw [lane_period,first]; omega

private theorem lane_reflect {m k b : ℕ} (small : k≤16*b) :
    lane m (16*b-k)=lane m k := by
  have sum : m*(16*b-k)+m*k=8*(2*m*b) := by
    rw [←Nat.mul_add,Nat.sub_add_cancel small]; ring
  unfold lane
  split_ifs <;> omega

/-- Two complementary positive remainders add to the denominator. The
halved quotients then differ by the parity of the single lower floor. -/
private theorem paired_quotient {a b m u : ℕ} (pos : 0<u) (nonzero : a%u≠0)
    (total : a+b=m*u) (odd : Odd m) :
    a/(2*u)+b/(2*u) ≡ m/2+a/u [MOD 2] := by
  have rem : (a%u+b%u)%u=0 := by rw [←Nat.add_mod,total,Nat.mul_mod_left]
  have carry : u≤a%u+b%u := by
    by_contra! small
    rw [Nat.mod_eq_of_lt small] at rem
    omega
  have q := Nat.add_div_eq_of_le_mod_add_mod carry pos
  rw [total,Nat.mul_div_cancel _ pos] at q
  rw [Nat.mul_comm 2 u,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul]
  change (_+_)%2=(_+_)%2
  have o := Nat.odd_iff.mp odd
  rcases Nat.mod_two_eq_zero_or_one (a/u) with even|even <;>
    rcases Nat.mod_two_eq_zero_or_one (b/u) with rem|rem <;> omega

private theorem pair_half (h : ℕ) (f : ℕ → Bit) (mid : f h=f (2*h)) :
    ∑ k∈range (2*h),f k=∑ k∈range h,(f k+f (2*h-k)) := by
  have slide : (∑ k∈range h,f (2*h-(k+1)))=∑ k∈range h,f (2*h-k) := by
    have eq := sum_range_succ' (fun k => f (2*h-k)) h
    rw [sum_range_succ,show 2*h-h=h by omega,mid,Nat.sub_zero] at eq
    exact (add_right_cancel eq).symm
  rw [two_mul,sum_range_add,sum_add_distrib,add_right_inj]
  conv_lhs => rw [←sum_range_reflect _ h]
  rw [←two_mul,←slide]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  congr 1
  omega

/-- All dyadic steps at and above U=16 share the same parity. -/
theorem halve {m b : ℕ} (odd : Odd m) (pos : 0<b) :
    reading m (2*(16*b))=reading m (16*b) := by
  let h := 8*b
  let u := 16*b
  let f (k : ℕ) : Bit := (lane m k:Bit)*(m*k/(2*u):ℕ)
  have uh : u=2*h := by dsimp [u,h]; ring
  have lp : 0<u := by dsimp [u]; omega
  have mid : f h=f (2*h) := by
    have zero (z : ℕ) : lane m (8*z)=0 := by
      simp [lane,show m*(8*z)=8*(m*z) by ring]
    dsimp only [f]
    rw [show 2*h=8*(2*b) by dsimp [h]; ring,show h=8*b by rfl,zero,zero]
    simp
  have row (k : ℕ) (hk : k<h) : f k+f (2*h-k)=
      (lane m k:Bit)*((m/2:ℕ)+(m*k/u:ℕ):ℕ) := by
    have small : k≤u := by omega
    have other := lane_reflect (m:=m) (b:=b) small
    rw [←uh]
    dsimp only [f]
    rw [other,←mul_add,←Nat.cast_add]
    by_cases sel : m*k%8=3 ∨ m*k%8=5
    · have nz : m*k%u≠0 := by
        intro eq
        obtain ⟨z,hz⟩ := Nat.dvd_of_mod_eq_zero eq
        have even : m*k=2*(8*b*z) := by rw [hz]; dsimp [u]; ring
        omega
      have tot : m*k+m*(u-k)=m*u := by rw [←Nat.mul_add]; congr 1; omega
      have p := (ZMod.natCast_eq_natCast_iff ..).mpr (paired_quotient lp nz tot odd)
      rw [p]
    · simp [lane,sel]
  have mass : ∑ k∈range h,(lane m k:Bit)=0 := by
    rw [←Nat.cast_sum,lane_count _ _ odd]
    push_cast
    rw [show (2:Bit)=0 by decide,zero_mul]
  change (∑ k∈range (2*u/2),f k)=∑ k∈range (u/2),(lane m k:Bit)*(m*k/u:ℕ)
  rw [Nat.mul_div_right _ (by decide : 0<2),uh,Nat.mul_div_right _ (by decide : 0<2),pair_half h f mid]
  rw [sum_congr rfl (fun k hk => row k (mem_range.mp hk))]
  simp only [Nat.cast_add,mul_add,sum_add_distrib,←sum_mul,mass,zero_mul,zero_add,←uh]

/-- The two floors at the 16 endpoint depend only on the second and
fourth binary digits of the odd multiplier. -/
theorem sixteen (m : ℕ) (odd : Odd m) :
    reading m 16=((m/2+m/8:ℕ):Bit) := by
  let r := m%16
  let b := m/16
  have re : m=r+16*b := (Nat.mod_add_div m 16).symm
  have small : r<16 := Nat.mod_lt _ (by decide)
  have ro : Odd r := Nat.odd_iff.mpr ((Nat.mod_mod_of_dvd m (by decide : 2∣16)).trans (Nat.odd_iff.mp odd))
  have same (k : ℕ) : lane m k=lane r k := by
    unfold lane
    have eq : m*k ≡ r*k [MOD 8] := (show m≡r [MOD 8] from by exact (Nat.mod_mod_of_dvd m (by decide : 8∣16)).symm).mul_right k
    change m*k%8=r*k%8 at eq
    rw [eq]
  have split (k : ℕ) : m*k/16=r*k/16+b*k := by
    conv_lhs => rw [re,show (r+16*b)*k=r*k+16*(b*k) by ring]
    rw [Nat.add_mul_div_left _ _ (by decide : 0<16)]
  have base : ∀ i : Fin 16, Odd i.val →
      reading i.val 16=((i.val/2+i.val/8:ℕ):Bit) ∧
      ∑ k∈range 8,(lane i.val k:Bit)*(k:Bit)=0 := by decide +kernel
  obtain ⟨val,tilt⟩ := base ⟨r,small⟩ ro
  have digits : ((r/2+r/8:ℕ):Bit)=((m/2+m/8:ℕ):Bit) :=
    (ZMod.natCast_eq_natCast_iff ..).mpr (by change (_+_)%2=(_+_)%2; omega)
  calc
    _ = reading r 16+(b:Bit)*(∑ k∈range 8,(lane r k:Bit)*(k:Bit)) := by
      unfold reading
      change (∑ k∈range 8,_)=(∑ k∈range 8,_)+_
      rw [mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro k _
      rw [same,split]
      push_cast
      ring
    _ = _ := by rw [tilt,mul_zero,add_zero,val,digits]

theorem dyadic_reading (m d : ℕ) (odd : Odd m) :
    reading m (16*2^d)=((m/2+m/8:ℕ):Bit) := by
  induction d with
  | zero => simpa using sixteen m odd
  | succ d ih =>
    rw [show 16*2^(d+1)=2*(16*2^d) by ring,halve odd (by positivity),ih]

/-- The triple of endpoint readings collapses to a single bit of the
square of the common residue. No primality assumption is needed. -/
theorem common_residue_bit {p q : ℕ} (po : Odd p) (qo : Odd q) (same : p%8=q%8) (d : ℕ) :
    reading p (16*2^d)+reading q (16*2^d)+reading (p*q) (16*2^d)=
      (((p%8)^2/8:ℕ):Bit) := by
  rw [dyadic_reading p d po,dyadic_reading q d qo,dyadic_reading _ _ (po.mul qo),
    ←Nat.cast_add,←Nat.cast_add]
  apply (ZMod.natCast_eq_natCast_iff ..).mpr
  let r := p%8
  let a := p/8
  let b := q/8
  have pe : p=r+8*a := (Nat.mod_add_div p 8).symm
  have qe : q=r+8*b := by rw [show r=q%8 from same]; exact (Nat.mod_add_div q 8).symm
  have eq : p*q=r^2+8*(r*(a+b)+8*(a*b)) := by
    conv_lhs => rw [pe,qe]
    ring
  have h := Nat.odd_iff.mp po
  have rr : r=1 ∨ r=3 ∨ r=5 ∨ r=7 := by dsimp [r]; omega
  change (_+_)%2=(_/8)%2
  rw [eq]
  rcases rr with h|h|h|h <;> change (_+_)%2=(r^2/8)%2 <;> rw [h] at * <;> omega

private noncomputable def selected (m : ℕ) : Finset ℕ :=
  (range 256).filter (fun k => m*k%8=3 ∨ m*k%8=5)

private theorem selected_card (m : ℕ) (odd : Odd m) : (selected m).card=64 := by
  have h := lane_count m 32 odd
  simpa only [lane,sum_boole,selected] using h

private def lower (x : ℕ) : ℕ :=
  if x%512<256 then x%512 else 512-x%512

private theorem lower_mem {m k : ℕ} (hk : k∈selected m) : lower (m*k)∈selected 1 := by
  obtain ⟨small,good⟩ := mem_filter.mp hk
  have residue := Nat.mod_mod_of_dvd (m*k) (by decide : 8∣512)
  have cap := Nat.mod_lt (m*k) (by decide : 0<512)
  simp only [selected,mem_filter,mem_range,one_mul,lower]
  split_ifs <;> omega

private theorem undo {m v k : ℕ} (inv : v*m≡1 [MOD 512]) (hk : k∈selected m) :
    v*lower (m*k)%512=k ∨ v*lower (m*k)%512=512-k := by
  obtain ⟨bound,good⟩ := mem_filter.mp hk
  have inside := mem_range.mp bound
  let r := m*k%512
  have rl : r<512 := Nat.mod_lt _ (by decide)
  have orig : v*r≡k [MOD 512] := ((Nat.mod_modEq (m*k) 512).mul_left v).trans
    (by simpa [Nat.mul_assoc] using inv.mul_right k)
  have val : v*r%512=k := Eq.trans (show v*r%512=k%512 from orig) (Nat.mod_eq_of_lt (by omega))
  by_cases low : r<256
  · exact Or.inl (by simpa only [lower,show (m*k)%512=r by rfl,if_pos low] using val)
  · right
    have sum : v*(512-r)+v*r=512*v := by rw [←Nat.mul_add,Nat.sub_add_cancel (by omega)]; ring
    have zero : (v*(512-r)%512+k)%512=0 := by rw [←val,←Nat.add_mod,sum]; simp
    have positive : 0<k := by
      by_contra! e
      have kk : k=0 := by omega
      simp [kk] at good
    simp only [lower,show (m*k)%512=r by rfl,if_neg low]
    omega

private theorem floor_complement {m k : ℕ} (hk : k∈selected m) :
    m*k/512+m*(512-k)/512+1=m := by
  obtain ⟨bound,good⟩ := mem_filter.mp hk
  have inside := mem_range.mp bound
  have total : m*k+m*(512-k)=m*512 := by rw [←Nat.mul_add]; congr 1; omega
  have residue : (m*k%512+(m*(512-k))%512)%512=0 := by rw [←Nat.add_mod,total]; simp
  have nz := Nat.mod_mod_of_dvd (m*k) (by decide : 8∣512)
  have carry : 512≤m*k%512+(m*(512-k))%512 := by omega
  have h := Nat.add_div_eq_of_le_mod_add_mod carry (by decide : 0<512)
  rw [total,Nat.mul_div_cancel _ (by decide : 0<512)] at h
  omega

/-- Parity of the inverse-indexed representatives u=(mk−j)/512 with
k=vj mod 512. Multiplication by v is inverse to multiplication by m. -/
noncomputable def inverseReading (m v : ℕ) : Bit :=
  ∑ j∈selected 1,((m*(v*j%512)/512:ℕ):Bit)

/-- Choosing the smaller signed representative permutes the selected
half-residues. The two alternative preimages have the same floor parity. -/
theorem reindex {m v : ℕ} (odd : Odd m) (inv : v*m≡1 [MOD 512]) :
    inverseReading m v=reading m 512 := by
  let f (k : ℕ) := lower (m*k)
  have restore {k : ℕ} (hk : k∈selected m) : lower (v*f k)=k := by
    obtain ⟨sm,good⟩ := mem_filter.mp hk
    have cap := mem_range.mp sm
    have positive : 0<k := by
      by_contra! e
      have kk : k=0 := by omega
      simp [kk] at good
    rcases undo inv hk with h|h <;> change v*f k%512=_ at h <;> unfold lower <;> rw [h] <;> split_ifs <;> omega
  have inj : Set.InjOn f (selected m) := by
    intro a ha b hb ab
    calc
      _ = lower (v*f a) := (restore ha).symm
      _ = lower (v*f b) := by rw [ab]
      _ = b := restore hb
  have cover : (selected m).image f=selected 1 := by
    apply eq_of_subset_of_card_le _ (by rw [card_image_of_injOn inj,selected_card _ odd,selected_card _ (by decide)])
    intro a ha
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    exact lower_mem hk
  unfold inverseReading
  conv_lhs => rw [←cover,sum_image inj]
  calc
    (∑ k∈selected m,((m*(v*f k%512)/512:ℕ):Bit)) = ∑ k∈selected m,((m*k/512:ℕ):Bit) := by
      apply sum_congr rfl
      intro k hk
      rcases undo inv hk with h|h <;> change v*f k%512=_ at h <;> rw [h]
      apply (ZMod.natCast_eq_natCast_iff ..).mpr
      have flip := floor_complement hk
      have o := Nat.odd_iff.mp odd
      change (_/512)%2=(_/512)%2
      omega
    _ = _ := by
      unfold reading selected lane
      rw [sum_filter]
      apply sum_congr rfl
      intro k _
      split_ifs <;> simp_all

theorem inverse_exists {m : ℕ} (odd : Odd m) : ∃ v : ℕ, v*m≡1 [MOD 512] := by
  have cop : m.Coprime 512 := (Nat.coprime_two_right.mpr odd).pow_right 9
  obtain ⟨v,h⟩ := Nat.exists_mul_emod_eq_one_of_coprime cop (by decide)
  exact ⟨v,by change v*m%512=1; simpa [Nat.mul_comm] using h⟩

theorem inverse_bit {p q vp vq vn : ℕ} (po : Odd p) (qo : Odd q) (same : p%8=q%8)
    (ip : vp*p≡1 [MOD 512]) (iq : vq*q≡1 [MOD 512]) (inN : vn*(p*q)≡1 [MOD 512]) :
    inverseReading p vp+inverseReading q vq+inverseReading (p*q) vn=(((p%8)^2/8:ℕ):Bit) := by
  rw [reindex po ip,reindex qo iq,reindex (po.mul qo) inN]
  exact common_residue_bit po qo same 5

theorem small_controls :
    reading 3 16+reading 11 16+reading 33 16=1 ∧
    reading 7 16+reading 31 16+reading 217 16=0 := by decide +kernel

end PrimeFactors.NegativeEightFloorParity
