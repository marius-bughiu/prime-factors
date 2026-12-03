import PrimeFactors.UniformLucasNormExact

/-! Concentration of the four squared half-neighbor gcds in the exact
Lucas norm count for a fixed unit trace. -/
namespace PrimeFactors.LucasNeighborConcentration

open Finset

def cell (a b : ℕ) (i j : Bool) : ℕ := (a+i.toNat).gcd (b+j.toNat)

def mass (a b : ℕ) := (cell a b false false-1)^2+(cell a b false true-1)^2+
  (cell a b true false-1)^2+(cell a b true true-1)^2

private theorem left_dvd (a b : ℕ) (i j : Bool) : cell a b i j∣a+i.toNat := Nat.gcd_dvd_left ..
private theorem right_dvd (a b : ℕ) (i j : Bool) : cell a b i j∣b+j.toNat := Nat.gcd_dvd_right ..

private theorem adjacent (n : ℕ) (i : Bool) : (n+i.toNat).Coprime (n+(!i).toNat) := by
  cases i <;> simp

/-- Distinct cells always have coprime gcds, including diagonal cells. -/
theorem pairwise {a b : ℕ} (i j k l : Bool) (different : (i,j)≠(k,l)) :
    (cell a b i j).Coprime (cell a b k l) := by
  by_cases same : i=k
  · subst k
    have opposite : l= !j:=by cases l <;> cases j <;> simp_all
    subst l
    exact Nat.Coprime.of_dvd (right_dvd ..) (right_dvd ..) (adjacent b j)
  · have opposite : k= !i:=by cases k <;> cases i <;> simp_all
    subst k
    exact Nat.Coprime.of_dvd (left_dvd ..) (left_dvd ..) (adjacent a i)

/-- The two gcds in each row or each column divide the same neighbor, while
their other arguments are consecutive. -/
theorem products (a b : ℕ) (i j : Bool) :
    cell a b i j*cell a b i (!j) ∣ a+i.toNat ∧
    cell a b i j*cell a b (!i) j ∣ b+j.toNat := by
  exact ⟨(Nat.Coprime.of_dvd (right_dvd ..) (right_dvd ..) (adjacent b j)).mul_dvd_of_dvd_of_dvd (left_dvd ..) (left_dvd ..),
    (Nat.Coprime.of_dvd (left_dvd ..) (left_dvd ..) (adjacent a i)).mul_dvd_of_dvd_of_dvd (right_dvd ..) (right_dvd ..)⟩

/-- The two diagonals divide the difference and the sum plus one. -/
theorem diagonals (a b : ℕ) :
    cell a b false false*cell a b true true∣b-a ∧
    cell a b false true*cell a b true false∣a+b+1 := by
  have co (j k : Bool) : (cell a b false j).Coprime (cell a b true k) :=
    Nat.Coprime.of_dvd (left_dvd ..) (left_dvd ..) (adjacent a false)
  constructor
  · apply (co false true).mul_dvd_of_dvd_of_dvd
    · simpa using Nat.dvd_sub (right_dvd a b false false) (left_dvd a b false false)
    · simpa only [Bool.toNat_true,Nat.add_sub_add_right] using Nat.dvd_sub (right_dvd a b true true) (left_dvd a b true true)
  · apply (co true false).mul_dvd_of_dvd_of_dvd
    · simpa [Nat.add_assoc] using Nat.dvd_add (left_dvd a b false true) (right_dvd a b false true)
    · simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using Nat.dvd_add (left_dvd a b true false) (right_dvd a b true false)

private theorem opposite {a b : ℕ} (lt : a<b) (i j : Bool) :
    cell a b i j*cell a b (!i) (!j) ≤ a+b+1 := by
  obtain ⟨d,s⟩:=diagonals a b
  have ds:=(Nat.le_of_dvd (by omega : 0<b-a) d).trans (by omega : b-a≤a+b+1)
  have ss:=Nat.le_of_dvd (by omega : 0<a+b+1) s
  cases i <;> cases j <;> first | exact ds | exact ss | simpa [Nat.mul_comm] using ds | simpa [Nat.mul_comm] using ss

private theorem around (a b : ℕ) (i j : Bool) : mass a b=(cell a b i j-1)^2+
    (cell a b i (!j)-1)^2+(cell a b (!i) j-1)^2+(cell a b (!i) (!j)-1)^2 := by
  cases i <;> cases j <;> simp only [mass,Bool.not_true,Bool.not_false] <;> ac_rfl

/-- After taking out the gcd h of one cell, the three others are bounded
by the corresponding cofactors u, v and u+v. -/
theorem cofactors {a b h u v : ℕ} (pos : 0<a) (lt : a<b) (i j : Bool) (hp : 1<h)
    (eq : cell a b i j=h) (row : a+i.toNat=h*u) (col : b+j.toNat=h*v) :
    cell a b i (!j)≤u ∧ cell a b (!i) j≤v ∧ cell a b (!i) (!j)≤u+v := by
  obtain ⟨rd,cd⟩:=products a b i j
  rw [row,eq] at rd; rw [col,eq] at cd
  have ap : 0<a+i.toNat := by omega
  have bp : 0<b+j.toNat:=by omega
  have r:=Nat.le_of_dvd (row ▸ ap) rd
  have c:=Nat.le_of_dvd (col ▸ bp) cd
  have o:=opposite lt i j
  rw [eq] at o
  refine ⟨Nat.le_of_mul_le_mul_left r (by omega),Nat.le_of_mul_le_mul_left c (by omega),?_⟩
  by_contra! bad
  have hmul:=Nat.mul_le_mul_left h bad
  have ax : a≤h*u:= (Nat.le_add_right ..).trans_eq row
  have bx : b≤h*v:= (Nat.le_add_right ..).trans_eq col
  rw [Nat.mul_succ,Nat.mul_add] at hmul
  omega

def Edge (a b : ℕ) : Prop := b=a+1 ∨ b=2*a ∨ b+1=2*a

private theorem index_le (i : Bool) : i.toNat≤1 := by cases i <;> decide

private theorem normalized {a b h u v : ℕ} (pos : 0<a) (lt : a<b) (band : b≤2*a)
    (i j : Bool) (hp : 1<h) (eq : cell a b i j=h)
    (row : a+i.toNat=h*u) (col : b+j.toNat=h*v) :
    0<u ∧ u≤v ∧ v≤2*u ∧ u.Coprime v := by
  have il:=index_le i
  have jl:=index_le j
  have val:=eq; unfold cell at val; rw [row,col,Nat.gcd_mul_left] at val
  have co : u.Coprime v:=Nat.eq_of_mul_eq_mul_left (by omega : 0<h) (val.trans (Nat.mul_one h).symm)
  refine ⟨?_,Nat.le_of_mul_le_mul_left (by omega) (by omega : 0<h),?_,co⟩
  · by_contra! no
    have z : u=0:=by omega
    rw [z,Nat.mul_zero] at row
    omega
  · by_contra! no
    have big:=Nat.mul_le_mul_left h no
    rw [Nat.mul_succ] at big
    have eqmul : h*(2*u)=2*(h*u):=by ring
    omega

private theorem edges {a b h v : ℕ} (lt : a<b) (band : b≤2*a) (i j : Bool)
    (row : a+i.toNat=h) (col : b+j.toNat=h*v) (vp : 1≤v) (small : v≤2) : Edge a b := by
  unfold Edge
  obtain (rfl|rfl) : v=1 ∨ v=2 := by omega
  all_goals cases i <;> cases j <;> simp only [Bool.toNat_false,Bool.toNat_true,Nat.add_zero,Nat.mul_one] at row col <;> omega

/-- A cell larger than half the upper row neighbor can occur only at the
twin or one of the two lower neighbors of the doubling boundary. -/
theorem large_edge {a b : ℕ} (pos : 0<a) (lt : a<b) (band : b≤2*a) (i j : Bool)
    (big : a+1<2*cell a b i j) : Edge a b := by
  let h:=cell a b i j
  have hp : 1<h:=by change a+1<2*h at big;omega
  let u:=(a+i.toNat)/h; let v:=(b+j.toNat)/h
  have row : a+i.toNat=h*u:=(Nat.mul_div_cancel' (left_dvd ..)).symm
  have col : b+j.toNat=h*v:=(Nat.mul_div_cancel' (right_dvd ..)).symm
  obtain ⟨up,uv,vu,_⟩:=normalized pos lt band i j hp rfl row col
  have u1 : u=1 := by
    by_contra! no
    have hx:=Nat.mul_le_mul_left h (by omega : 2≤u)
    have :=index_le i
    change a+1<2*h at big
    omega
  rw [u1,Nat.mul_one] at row; rw [u1] at uv vu
  exact edges lt band i j row col uv vu

theorem penalty {a b h u v : ℕ} (pos : 0<a) (lt : a<b) (i j : Bool) (hp : 1<h)
    (eq : cell a b i j=h) (row : a+i.toNat=h*u) (col : b+j.toNat=h*v) :
    mass a b≤(h-1)^2+(u-1)^2+(v-1)^2+(u+v-1)^2 := by
  obtain ⟨r,c,o⟩:=cofactors pos lt i j hp eq row col
  rw [around a b i j,eq]; gcongr

private theorem two_tier {u v : ℕ} (two : u=2) (uv : u≤v) (vu : v≤2*u) (co : u.Coprime v) : v=3 := by
  subst u
  obtain ⟨k,hk⟩:=Nat.coprime_two_left.mp co
  omega

/-- A reduced row cofactor of two leaves only the four signed offsets from
three halves. The other three squared terms together contribute at most 21. -/
theorem second_tier {a b h v : ℕ} (pos : 0<a) (lt : a<b) (band : b≤2*a) (i j : Bool)
    (hp : 1<h) (eq : cell a b i j=h) (row : a+i.toNat=h*2) (col : b+j.toNat=h*v) :
    v=3 ∧ (2*(2*b+1)+5=3*(2*a+1) ∨ 2*(2*b+1)+1=3*(2*a+1) ∨
      2*(2*b+1)=3*(2*a+1)+1 ∨ 2*(2*b+1)=3*(2*a+1)+5) ∧ mass a b≤(h-1)^2+21 := by
  obtain ⟨_,uv,vu,co⟩:=normalized pos lt band i j hp eq row col
  have v3:=two_tier rfl uv vu co
  subst v
  refine ⟨rfl,?_,?_⟩
  · cases i <;> cases j <;> simp only [Bool.toNat_false,Bool.toNat_true,Nat.add_zero] at row col <;> omega
  · have bound:=penalty pos lt i j hp eq row col
    norm_num at bound
    omega

/-- Outside the three boundary relations this uniform bound is attained
by a pair of equal-width primes. No primality premise is needed here. -/
theorem concentrated {a b : ℕ} (large : 32≤a) (lt : a<b) (band : b≤2*a) (away : ¬Edge a b) :
    4*mass a b≤(a-1)^2+84 := by
  obtain ⟨⟨i,j⟩,_,highest⟩:=exists_max_image univ (fun z : Bool×Bool=>cell a b z.1 z.2) univ_nonempty
  let h:=cell a b i j
  have pos : 0<a:=by omega
  have hp : 0<h:=Nat.gcd_pos_of_pos_left _ (by omega : 0<a+i.toNat)
  have cap (k l : Bool) : cell a b k l≤h:=highest (k,l) (mem_univ _)
  have ax : a-1+1=a:=by omega
  have hx : h-1+1=h:=by omega
  by_cases small : 4*h≤a+1
  · have total : mass a b≤(h-1)^2+(h-1)^2+(h-1)^2+(h-1)^2 := by
      unfold mass; gcongr <;> apply cap
    have sq:=Nat.pow_le_pow_left (by omega : 4*(h-1)≤a-1) 2
    nlinarith only [total,sq]
  have high : 1<h:=by omega
  let u:=(a+i.toNat)/h; let v:=(b+j.toNat)/h
  have row : a+i.toNat=h*u:=(Nat.mul_div_cancel' (left_dvd ..)).symm
  have col : b+j.toNat=h*v:=(Nat.mul_div_cancel' (right_dvd ..)).symm
  obtain ⟨up,uv,vu,co⟩:=normalized pos lt band i j high rfl row col
  have il:=index_le i
  have ul : u≤3 := by
    by_contra! no; have big:=Nat.mul_le_mul_left h no; omega
  have u1 : u≠1 := by
    intro eq; rw [eq,Nat.mul_one] at row; rw [eq] at uv vu
    exact away (edges lt band i j row col uv vu)
  have paid:=penalty pos lt i j high rfl row col
  rcases (by omega : u=2 ∨ u=3) with u2|u3
  · have v3:=two_tier u2 uv vu co
    rw [u2,v3] at paid; rw [u2] at row
    norm_num at paid
    have sq:=Nat.pow_le_pow_left (by omega : 2*(h-1)≤a-1) 2
    nlinarith only [paid,sq]
  · rw [u3] at vu paid row
    have pv:=Nat.pow_le_pow_left (by omega : v-1≤5) 2
    have puv:=Nat.pow_le_pow_left (by omega : 3+v-1≤8) 2
    have sq:=Nat.pow_le_pow_left (by omega : 3*(h-1)+1≤a-1) 2
    have hs:=Nat.mul_le_mul (by omega : 8≤h-1) (by omega : 8≤h-1)
    nlinarith only [paid,pv,puv,sq,hs]

end PrimeFactors.LucasNeighborConcentration
