import PrimeFactors.LucasRateSquareMenu

/-! A sharper pointwise bound on whole-product Lucas passes after the
weighted square menu returns no squares. -/
namespace PrimeFactors.LucasSquareRateSharp

set_option exponentiation.threshold 4096

open Finset LucasNeighborConcentration LucasNeighborRateGap LucasRateSquareMenu
open UniformLucasNormCount UniformLucasNormExact
open private index_le normalized from PrimeFactors.LucasNeighborConcentration
open private detect from PrimeFactors.LucasRateSquareMenu
open private width_bounds from PrimeFactors.LucasNeighborRateGap

/-- At reduced cofactors u<v the two linear terms in the denominator
provide slack beyond the square of the selected cell. -/
private theorem slack {a b h u v : ℕ} (i j : Bool) (hp : 0<h)
    (u2 : 2≤u) (v3 : 3≤v) (row : a+i.toNat=h*u) (col : b+j.toNat=h*v) :
    2*u*(h-1)+1≤2*a-1 ∧ 2*v*(h-1)+v≤2*b-1 := by
  have ih:=index_le i
  have jh:=index_le j
  have hx : h-1+1=h:=by omega
  rw [←hx,Nat.add_mul,one_mul,Nat.mul_comm (h-1)] at row col
  simp only [Nat.mul_assoc] at *
  omega

private theorem large_cofactor {L a b h u : ℕ} (order : a<b)
    (ul : 2*L+1≤u) (lower : 2*u*(h-1)+1≤2*a-1)
    (cap : mass a b≤4*(h-1)^2) :
    4*L*(L+1)*mass a b<denominator a b := by
  have uu:=Nat.pow_le_pow_left ul 2
  have scale : 4*L*(L+1)≤u^2:=by nlinarith only [uu]
  have square_lt : (2*u*(h-1))^2<(2*a-1)^2:=Nat.pow_lt_pow_left (by omega) (by decide)
  have den : (2*a-1)^2≤denominator a b:=by unfold denominator;rw [sq];gcongr
  calc 4*L*(L+1)*mass a b ≤ u^2*(4*(h-1)^2):=Nat.mul_le_mul scale cap
       _ = (2*u*(h-1))^2:=by ring
       _ < _ :=square_lt.trans_le den

private theorem height {L a h u : ℕ} (Lp : 2≤L) (width : 256*L^3≤a)
    (size : a≤h*u) (ul : u≤2*L) : 28*u^2<h-1 := by
  by_contra! no
  have hlim : h≤28*u^2+1:=by omega
  have outer : a≤(28*(2*L)^2+1)*(2*L):=
    size.trans ((Nat.mul_le_mul_right u hlim).trans (by gcongr))
  obtain ⟨k,eq⟩:=Nat.exists_eq_add_of_le Lp
  rw [eq] at outer width
  nlinarith only [outer,width,Nat.zero_le k,Nat.zero_le (k^2),Nat.zero_le (k^3)]

private theorem large_cell {L a b h u v : ℕ} (Lp : 2≤L) (width : 256*L^3≤a)
    (ul : u≤2*L) (lo : L≤u) (uv : u<v) (vu : v≤2*u) (size : a≤h*u)
    (base : 2*u*(h-1)+1≤2*a-1) (more : 2*v*(h-1)+v≤2*b-1)
    (charge : mass a b≤(h-1)^2+(u-1)^2+(v-1)^2+(u+v-1)^2) :
    4*L*(L+1)*mass a b<denominator a b := by
  have h1:=height Lp width size ul
  have pu:=Nat.pow_le_pow_left (show u-1≤u by omega) 2
  have pv:=Nat.pow_le_pow_left (show v-1≤2*u by omega) 2
  have pd:=Nat.pow_le_pow_left (show u+v-1≤3*u by omega) 2
  have sum : mass a b≤(h-1)^2+14*u^2:=by nlinarith only [charge,pu,pv,pd]
  have scale : 4*L*(L+1)≤4*u*v:=by gcongr; omega
  have uvpos : 0<2*u*v:=Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  have paid:=Nat.mul_lt_mul_of_pos_left h1 uvpos
  calc 4*L*(L+1)*mass a b ≤ (4*u*v)*((h-1)^2+14*u^2):=Nat.mul_le_mul scale sum
       _ < (2*u*(h-1))*(2*v*(h-1)+v):=by nlinarith only [paid]
       _ ≤ _ :=Nat.mul_le_mul (by omega) more

/-- A cubic lower bound on the half-neighbor a suffices uniformly in k. -/
theorem arithmetic {a b k : ℕ} (kp : 0<k) (width : 256*(k+1)^3≤a)
    (order : a<b) (band : b+1≤2*a) (miss : Misses ((2*a+1)*(2*b+1)) k) :
    4*(k+1)*(k+2)*mass a b<denominator a b := by
  let L:=k+1
  have Lp : 2≤L:=by dsimp [L];omega
  have ap : 0<a:=lt_of_lt_of_le (by positivity) width
  obtain ⟨⟨i,j⟩,_,highest⟩:=exists_max_image univ (fun z : Bool×Bool=>cell a b z.1 z.2) univ_nonempty
  let h:=cell a b i j
  have hp : 0<h:=Nat.gcd_pos_of_pos_left _ (by omega : 0<a+i.toNat)
  have cap (r s : Bool) : cell a b r s≤h:=highest (r,s) (mem_univ _)
  have m : mass a b≤4*(h-1)^2:=by
    have le : mass a b≤(h-1)^2+(h-1)^2+(h-1)^2+(h-1)^2:=by
      unfold mass;gcongr <;> apply cap
    omega
  by_cases high : 1<h
  · let u:=(a+i.toNat)/h
    let v:=(b+j.toNat)/h
    have row : a+i.toNat=h*u:=(Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)).symm
    have col : b+j.toNat=h*v:=(Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)).symm
    obtain ⟨up,uv,vu,co⟩:=normalized ap order (by omega) i j high rfl row col
    have lo : L≤u:=by
      apply Nat.le_of_not_gt
      intro low
      have small : u≤k:=by dsimp [L] at low;omega
      exact (detect i j uv row col).elim (miss u v up small uv vu).1 (miss u v up small uv vu).2
    have strict : u<v:=by
      apply lt_of_le_of_ne uv
      intro eq
      have one : u=1:=by simpa [←eq] using co
      omega
    obtain ⟨base,more⟩:=slack i j hp (by omega) (by omega) row col
    by_cases small : u≤2*L
    · exact large_cell Lp width small lo strict vu ((Nat.le_add_right ..).trans_eq row) base more
        (penalty ap order i j high rfl row col)
    · exact large_cofactor order (by omega) base m
  · have one : h=1:=by omega
    rw [one] at m
    have zero : mass a b=0:=by omega
    rw [zero,Nat.mul_zero,denominator]
    exact Nat.mul_pos (by omega) (by omega)

/-- For 1024-bit primes the sharper rate applies throughout L=k+1≤2^338. -/
theorem certified (P : ℤ) {p q k : ℕ} (pp : p.Prime) (qp : q.Prime) (lt : p<q)
    (lo : 2^1023≤p) (hi : q<2^1024) (unit : P.natAbs.Coprime (p*q))
    (kp : 0<k) (limit : k+1≤2^338) (miss : Misses (p*q) k) :
    4*(k+1)*(k+2)*(passing P (p*q)).card<(valid P (p*q)).card := by
  obtain ⟨a,b,rfl,rfl,_,order,band⟩:=width_bounds pp qp lt lo hi
  obtain ⟨pa,va⟩:=counts P (by omega) order pp qp unit
  rw [pa,va]
  have cap:=Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left limit 3)
  have scale : 256*(2^338)^3=2^1022:=by decide +kernel
  have two : 2^1023=2*2^1022:=by decide +kernel
  rw [scale] at cap
  exact arithmetic kp (by omega) order band.le miss

end PrimeFactors.LucasSquareRateSharp
