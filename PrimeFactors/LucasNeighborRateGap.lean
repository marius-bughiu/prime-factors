import PrimeFactors.LucasNeighborConcentration

/-! A pointwise gap in the proportion of admissible norm residues passing a
Lucas test. The arithmetic statement applies to any unit trace. -/
namespace PrimeFactors.LucasNeighborRateGap

open Finset LucasNeighborConcentration UniformLucasNormCount UniformLucasNormExact
open private normalized index_le edges two_tier from PrimeFactors.LucasNeighborConcentration

/-- The probability denominator after removing nonunit norms and zero
discriminants in both prime fields. -/
def denominator (a b : ℕ) := (2*a-1)*(2*b-1)

/-- The two neighboring primes contribute a square and a possible extra one. -/
theorem twin (a : ℕ) : mass a (a+1)=a^2+(a.gcd 2-1)^2 := by
  have h (x : ℕ) : x.gcd (x+1)=1:=Nat.coprime_self_add_right.mpr (by simp)
  simp only [mass,cell,Bool.toNat_false,Bool.toNat_true,Nat.add_zero,h,Nat.gcd_self,
    Nat.add_sub_cancel,Nat.sub_self,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_add,add_zero]
  rw [show a+1+1=2+a by omega,Nat.gcd_add_self_right,add_comm]

theorem twin_quarter {a : ℕ} (ap : 0<a) : denominator a (a+1)<4*mass a (a+1) := by
  rw [twin]; unfold denominator
  have one : 2*a-1+1=2*a:=by omega
  have two : 2*(a+1)-1=2*a+1:=by omega
  rw [two]
  nlinarith [Nat.zero_le ((a.gcd 2-1)^2)]

/-- A nonedge pair has rate below one in 24, including the next rational
slope 3/2. This bound uses only the four arithmetic gcds. -/
theorem away_rate {a b : ℕ} (large : 256≤a) (lt : a<b) (band : b≤2*a) (away : ¬Edge a b) :
    24*mass a b < denominator a b := by
  obtain ⟨⟨i,j⟩,_,highest⟩:=exists_max_image univ (fun z : Bool×Bool=>cell a b z.1 z.2) univ_nonempty
  let h:=cell a b i j
  have pos : 0<a:=by omega
  have hp : 0<h:=Nat.gcd_pos_of_pos_left _ (by omega : 0<a+i.toNat)
  have cap (k l : Bool) : cell a b k l≤h:=highest (k,l) (mem_univ _)
  have den : (2*a-1)^2≤denominator a b :=by unfold denominator; rw [sq];gcongr
  by_cases small : 6*h≤a+1
  · have total : mass a b≤(h-1)^2+(h-1)^2+(h-1)^2+(h-1)^2 := by unfold mass; gcongr <;> apply cap
    have bound:=Nat.pow_le_pow_left (by omega : 10*(h-1)+1≤2*a-1) 2
    nlinarith only [total,bound,den,Nat.zero_le ((h-1)^2),Nat.zero_le (h-1)]
  have high : 1<h:=by omega
  let u:=(a+i.toNat)/h; let v:=(b+j.toNat)/h
  have row : a+i.toNat=h*u:=(Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)).symm
  have col : b+j.toNat=h*v:=(Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)).symm
  obtain ⟨up,uv,vu,co⟩:=normalized pos lt band i j high rfl row col
  have il:=index_le i
  have jl:=index_le j
  have ul : u≤5 := by
    by_contra no
    have gap : 6≤u:=by omega
    have big:=Nat.mul_le_mul_left h gap
    omega
  have u1 : u≠1 := by
    intro eq; rw [eq,Nat.mul_one] at row; rw [eq] at uv vu
    exact away (edges lt band i j row col uv vu)
  by_cases u2 : u=2
  · rw [u2] at row
    obtain ⟨v3,_,paid⟩:=second_tier pos lt band i j high rfl row col
    rw [v3] at col
    have lb:=Nat.mul_le_mul (by omega : 4*(h-1)+1≤2*a-1) (by omega : 6*(h-1)+3≤2*b-1)
    change _≤denominator a b at lb
    have hmin : 42≤h-1:=by omega
    nlinarith only [lb,paid,hmin]
  · have paid:=penalty pos lt i j high rfl row col
    have ur:=Nat.pow_le_pow_left (by omega : u-1≤4) 2
    have vr:=Nat.pow_le_pow_left (by omega : v-1≤9) 2
    have dr:=Nat.pow_le_pow_left (by omega : u+v-1≤14) 2
    have h3:=Nat.mul_le_mul_left h (by omega : 3≤u)
    have bound:=Nat.pow_le_pow_left (by omega : 6*(h-1)≤2*a-1) 2
    have m:=Nat.mul_le_mul (by omega : 25≤h-1) (by omega : 25≤h-1)
    nlinarith only [paid,ur,vr,dr,bound,den,m]

private theorem neighbor_eq (a : ℕ) (s : Bool) : neighbor (2*a+1) s=2*(a+(!s).toNat) := by
  cases s <;> simp [neighbor,shift]
  omega

/-- Transfer from the actual Lucas test to the half-neighbor mass and its
after-gating sample size. -/
theorem counts (P : ℤ) {a b : ℕ} (pos : 0<a) (lt : a<b) (pa : (2*a+1).Prime) (pb : (2*b+1).Prime)
    (unit : P.natAbs.Coprime ((2*a+1)*(2*b+1))) :
    (passing P ((2*a+1)*(2*b+1))).card=mass a b ∧ (valid P ((2*a+1)*(2*b+1))).card=denominator a b := by
  have ne : 2*a+1≠2*b+1:=by omega
  have x : 2<2*a+1:=by omega
  have y : 2<2*b+1:=by omega
  constructor
  · rw [exact_count P pa pb ne x y unit]
    have lane (s : Bool×Bool) : (common (2*a+1) (2*b+1) s-1)/2=cell a b (!s.1) (!s.2)-1 := by
      rw [common,neighbor_eq,neighbor_eq,Nat.gcd_mul_left];unfold cell;omega
    simp only [lane,Fintype.sum_prod_type,Fintype.sum_bool,Bool.not_false,Bool.not_true,mass]
    ac_rfl
  · rw [valid_count P pa pb ne x y unit];unfold denominator;congr 1

/-- The arithmetic bound one in 24 is a limit point. Here the odd inputs
are 4h−1 and 6h+1. The statement makes no simultaneous-primality claim. -/
theorem near_limit (h : ℕ) (large : 2≤h) :
    (h-2)*denominator (2*h-1) (3*h)≤24*h*mass (2*h-1) (3*h) := by
  have p : 2*h-1+1=2*h:=by omega
  have g : cell (2*h-1) (3*h) true false=h:=by
    simp only [cell,Bool.toNat_true,Bool.toNat_false,Nat.add_zero,p]
    rw [mul_comm 2 h,mul_comm 3 h,Nat.gcd_mul_left];norm_num
  have lower : (h-1)^2≤mass (2*h-1) (3*h) := by unfold mass; rw [g];omega
  have top : denominator (2*h-1) (3*h)≤(4*h)*(6*h):=by unfold denominator;gcongr <;> omega
  have x : h-1+1=h:=by omega
  have y : h-2+2=h:=by omega
  calc (h-2)*denominator (2*h-1) (3*h) ≤ (h-2)*((4*h)*(6*h)):=Nat.mul_le_mul_left _ top
       _ ≤ 24*h*(h-1)^2 := by
         have hx : h-1=h-2+1:=by omega
         have poly (t : ℕ) : t*((4*(t+2))*(6*(t+2)))≤24*(t+2)*(t+1)^2 := by ring_nf; omega
         simpa only [←hx,y] using poly (h-2)
       _ ≤ _ := Nat.mul_le_mul_left _ lower

/-- At one fixed binary width the two doubling edges either disappear or
force the first and last odd representatives of the entire width band. -/
theorem width_edge {X a b : ℕ} (even : Even X) (low : X≤2*a+1) (high : 2*b+1<2*X)
    (edge : Edge a b) : b=a+1 ∨ (2*a+1=X+1 ∧ 2*b+1+1=2*X) := by
  obtain ⟨t,xt⟩:=even
  unfold Edge at edge
  omega

private theorem width_bounds {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (lt : p<q)
    (lo : 2^1023≤p) (hi : q<2^1024) : ∃a b, p=2*a+1 ∧ q=2*b+1 ∧ 256≤a ∧
      a<b ∧ b+1<2*a := by
  have low : 1024≤2^1023:=by decide +kernel
  have twice : 2^1024=2*2^1023:=by rw [show 1024=1023+1 by decide,pow_succ,mul_comm]
  obtain ⟨a,pa⟩:=pp.odd_of_ne_two (by omega)
  obtain ⟨b,qb⟩:=qp.odd_of_ne_two (by omega)
  have split : 3∣2^1023+1:=by decide +kernel
  have no : p≠2^1023+1 := by
    intro eq
    rw [←eq] at split
    rcases (Nat.dvd_prime pp).mp split with bad|bad <;> omega
  have even : Even (2^1023 : ℕ):=by decide +kernel
  obtain ⟨v,hv⟩:=even
  exact ⟨a,b,pa,qb,by omega,by omega,by omega⟩

/-- For *every* two distinct sorted 1024-bit primes and every fixed unit
trace, twin primes pass more than a quarter of the valid norms. Every other
such pair passes fewer than one in 24. -/
theorem full_width (P : ℤ) {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (lt : p<q)
    (lo : 2^1023≤p) (hi : q<2^1024) (unit : P.natAbs.Coprime (p*q)) :
    (q=p+2 → (valid P (p*q)).card < 4*(passing P (p*q)).card) ∧
    (q≠p+2 → 24*(passing P (p*q)).card < (valid P (p*q)).card) := by
  obtain ⟨a,b,rfl,rfl,low,order,bound⟩:=width_bounds pp qp lt lo hi
  obtain ⟨pass,valids⟩:=counts P (by omega) order pp qp unit
  rw [pass,valids]
  constructor
  · intro gap
    have rise : b=a+1:=by omega
    rw [rise]; exact twin_quarter (by omega)
  · intro gap
    apply away_rate low order (by omega)
    unfold Edge
    omega

/-- Both primes are 9-bit, their product is 18-bit, and the additive
constant 84 in the numerator bound is attained. -/
theorem sharp : Nat.Prime 331 ∧ Nat.Prime 499 ∧ (331:ℕ)*499=165169 ∧
    cell 165 249 false false=3 ∧ cell 165 249 false true=5 ∧ cell 165 249 true false=83 ∧
    cell 165 249 true true=2 ∧ mass 165 249=6745 ∧ 4*mass 165 249=(165-1)^2+84 := by decide +kernel

end PrimeFactors.LucasNeighborRateGap
