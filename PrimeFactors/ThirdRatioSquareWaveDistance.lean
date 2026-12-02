import PrimeFactors.UnitRunCounts

/-! # Exact square-wave distance for equal products with a ratio of three

The cell index k runs over 3uv equal cells of a doubled phase. Multiplication
of the signed column at a slope by its triple is negative exactly on the
middle third. Two middle-third tests can be counted by CRT, stratified by
the residue of k modulo three. -/

namespace PrimeFactors.ThirdRatioSquareWaveDistance

open Finset UnitRunCounts
open private PrimeFactors.UnitRunCounts.cell PrimeFactors.UnitRunCounts.cell_card from PrimeFactors.UnitRunCounts

def middle (w k : ℕ) : Prop := w≤k%(3*w) ∧ k%(3*w)<2*w
noncomputable instance (w k : ℕ) : Decidable (middle w k) := inferInstanceAs (Decidable (_ ∧ _))

/-- Cells of a full doubled phase where exactly one middle-third test holds. -/
noncomputable def cells (u v : ℕ) :=
  (range (3*(u*v))).filter fun k=>¬(middle u k ↔ middle v k)

def chi (w : ℕ) : ℤ := if w%3=0 then 0 else if w%3=1 then 1 else -1

private noncomputable def bin (w r : ℕ) := (range w).filter fun z=>w≤3*z+r ∧ 3*z+r<2*w
private theorem small {w r z : ℕ} (h : z∈bin w r) : z<w := mem_range.mp (mem_filter.mp h).1

private theorem to_bin {w r : ℕ} (wp : 0<w) (rl : r<3) (z : ℕ) :
    middle w (3*z+r) ↔ z%w∈bin w r := by
  have sm:=Nat.mod_lt z wp
  have cut : 3*(z%w)+r<3*w:=by omega
  have eq : 3*z+r=(3*(z%w)+r)+(3*w)*(z/w):=by
    have := congrArg (3*·) (Nat.mod_add_div z w)
    simp only [Nat.mul_add,←Nat.mul_assoc] at this; omega
  simp only [middle,bin,mem_filter,mem_range,sm,true_and,eq,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt cut]

private theorem bin_formula (w : ℕ) {r : ℕ} (rl : r<3) :
    3*((bin w r).card:ℤ)=w+(if r=1 then 2 else -1)*chi w := by
  have setEq : bin w r=Ico ((w+2-r)/3) ((2*w+2-r)/3):=by
    ext z; simp only [bin,mem_filter,mem_range,mem_Ico]; omega
  rw [setEq,Nat.card_Ico]
  unfold chi; split_ifs <;> omega

private theorem diff_count {u v : ℕ} (up : 0<u) (vp : 0<v) (cop : u.Coprime v) (r : ℕ) :
    let A:=bin u r
    let B:=bin v r
    let H:=((range (u*v)).filter fun z=>¬(z%u∈A ↔ z%v∈B)).card
    (H:ℤ)=A.card*v+B.card*u-2*(A.card*B.card:ℕ) := by
  let A:=bin u r
  let B:=bin v r
  let X:=PrimeFactors.UnitRunCounts.cell u v A (range v \ B)
  let Y:=PrimeFactors.UnitRunCounts.cell u v (range u \ A) B
  have pieces : ((range (u*v)).filter fun z=>¬(z%u∈A ↔ z%v∈B))=X∪Y:=by
    ext z
    simp only [X,Y,PrimeFactors.UnitRunCounts.cell,mem_union,mem_filter,mem_sdiff,mem_range,Nat.mod_lt _ up,Nat.mod_lt _ vp,true_and]
    tauto
  have dis : Disjoint X Y:=by
    rw [disjoint_left]; intro z hx hy
    exact (mem_sdiff.mp (mem_filter.mp hy).2.1).2 (mem_filter.mp hx).2.1
  have x:=PrimeFactors.UnitRunCounts.cell_card up vp cop (A:=A) (B:=range v \ B) (fun _ h=>small h)
    (fun _ h=>mem_range.mp (mem_sdiff.mp h).1)
  have y:=PrimeFactors.UnitRunCounts.cell_card up vp cop (A:=range u \ A) (B:=B)
    (fun _ h=>mem_range.mp (mem_sdiff.mp h).1) (fun _ h=>small h)
  have asub : A⊆range u:=filter_subset _ _
  have bsub : B⊆range v:=filter_subset _ _
  have ac:=card_le_card asub
  have bc:=card_le_card bsub
  change (((range (u*v)).filter fun z=>¬(z%u∈A ↔ z%v∈B)).card:ℤ)=_
  rw [pieces,card_union_of_disjoint dis]
  change ((PrimeFactors.UnitRunCounts.cell u v A (range v \ B)).card+(PrimeFactors.UnitRunCounts.cell u v (range u \ A) B).card:ℕ)=(_ : ℤ)
  rw [x,y,card_sdiff asub,card_sdiff bsub]
  push_cast [ac,bc]
  simp only [card_range]; dsimp only [A,B]; ring

private theorem fiber {u v r : ℕ} (up : 0<u) (vp : 0<v) (rl : r<3) :
    ((cells u v).filter fun k=>k%3=r).card =
      ((range (u*v)).filter fun z=>¬(z%u∈bin u r ↔ z%v∈bin v r)).card := by
  apply card_bij (fun k _=>k/3)
  · intro k hk
    obtain ⟨h,rem⟩:=mem_filter.mp hk
    obtain ⟨lim,cond⟩:=mem_filter.mp h
    have low:=mem_range.mp lim
    have krep : 3*(k/3)+r=k := by omega
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa only [←to_bin up rl,←to_bin vp rl,krep] using cond⟩
  · intro a ha b hb eq
    have ra:=(mem_filter.mp ha).2
    have rb:=(mem_filter.mp hb).2
    omega
  · intro z hz
    obtain ⟨lim,cond⟩:=mem_filter.mp hz
    have low:=mem_range.mp lim
    refine ⟨3*z+r,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩,by omega⟩
    simpa only [to_bin up rl,to_bin vp rl] using cond

/-- Exact number of disagreeing cells. Dividing by 3uv gives the limiting
distance 4/9 times (1−chi(u)chi(v)/(uv)). -/
theorem count_exact {u v : ℕ} (up : 0<u) (vp : 0<v) (cop : u.Coprime v) :
    3*((cells u v).card:ℤ)=4*((u:ℤ)*v-chi u*chi v) := by
  let H:=fun r=>((cells u v).filter fun k=>k%3=r).card
  have split : (cells u v).card=H 0+H 1+H 2:=by
    have h:=card_eq_sum_card_fiberwise (s:=cells u v) (t:=range 3) (f:=fun k=>k%3)
      (fun _ _=>mem_range.mpr (Nat.mod_lt _ (by decide)))
    simpa [H,sum_range_succ,add_assoc] using h
  have term (r) (rl : r<3) :
      9*(H r:ℤ)=3*(u:ℤ)*(v+(if r=1 then 2 else -1)*chi v)
        +3*(v:ℤ)*(u+(if r=1 then 2 else -1)*chi u)
        -2*((u:ℤ)+(if r=1 then 2 else -1)*chi u)*(v+(if r=1 then 2 else -1)*chi v) := by
    dsimp only [H]; rw [fiber up vp rl,diff_count up vp cop]; push_cast
    rw [←bin_formula u rl,←bin_formula v rl]; ring
  have a:=term 0 (by decide)
  have b:=term 1 (by decide)
  have c:=term 2 (by decide)
  norm_num at a b c
  rw [split]; push_cast; dsimp only [H] at a b c ⊢
  linarith only [a,b,c]

/-- The two floor signs at slopes w and 3w differ exactly on the
middle third of their doubled phase. This connects the cell count to
the four-floor Hamming discrepancy. -/
theorem floor_pair {w : ℕ} (wp : 0<w) (k : ℕ) :
    (k/(3*w)+k/w)%2=1 ↔ middle w k := by
  let r:=k%(3*w)
  let a:=k/(3*w)
  have lower:=Nat.mod_lt k (by omega : 0<3*w)
  have eq : k=r+w*(3*a):=by
    dsimp [r,a]; rw [show w*(3*(k/(3*w)))=(3*w)*(k/(3*w)) by ring,Nat.mod_add_div]
  have div : k/w=r/w+3*a:=by nth_rw 1 [eq]; exact Nat.add_mul_div_left _ _ wp
  have sm : r<3*w:=lower
  change (a+k/w)%2=1 ↔ w≤r ∧ r<2*w
  rw [div]
  by_cases lo : r<w
  · rw [Nat.div_eq_of_lt lo]; omega
  by_cases mid : r<2*w
  · rw [Nat.div_eq_of_lt_le (k:=1) (by omega) (by omega)]; omega
  · rw [Nat.div_eq_of_lt_le (k:=2) (by omega) (by omega)]; omega

/-- At least one third of the cell mass differs, with equality only on
the unordered primitive parameter pair 1,4. -/
theorem sharp {u v : ℕ} (up : 0<u) (vp : 0<v) (cop : u.Coprime v) (ne : u≠v) :
    u*v≤(cells u v).card ∧
      ((cells u v).card=u*v ↔ (u=1 ∧ v=4) ∨ (u=4 ∧ v=1)) := by
  have eq:=count_exact up vp cop
  have chi_bound : chi u*chi v≤1 := by unfold chi; split_ifs <;> decide
  by_cases low : u*v≤4
  · have ul:=Nat.le_trans (Nat.le_mul_of_pos_right u vp) low
    have vl:=Nat.le_trans (Nat.le_mul_of_pos_left v up) low
    interval_cases u <;> interval_cases v <;> first | omega | decide +kernel
  · have big : 4<(u:ℤ)*v:=by exact_mod_cast Nat.lt_of_not_ge low
    have rich : u*v<(cells u v).card:=by
      exact_mod_cast (show (u:ℤ)*v<(cells u v).card by linarith only [eq,big,chi_bound])
    exact ⟨rich.le,⟨fun h=>(rich.ne' h).elim,by rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> omega⟩⟩

/-- The measured column raw(n,j) is the parity of the canonical remainder
of j*n. This identity uses oddness of the grid width, not primality. -/
private theorem raw_pair {l : ℕ} (odd : Odd l) (n j : ℕ) :
    (j*n%l+j*(3*n)%l)%2=(j*n/l+j*(3*n)/l)%2 := by
  have one : (l:ZMod 2)=1 := (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.odd_iff.mp odd)
  have parity (m : ℕ) : ((m%l:ℕ):ZMod 2)+((m/l:ℕ):ZMod 2)=m:=by
    have e:=congrArg (Nat.cast : ℕ→ZMod 2) (Nat.mod_add_div m l)
    simpa [one] using e
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast
  let a:=((j*n%l:ℕ):ZMod 2)
  let b:=((j*(3*n)%l:ℕ):ZMod 2)
  let c:=((j*n/l:ℕ):ZMod 2)
  let e:=((j*(3*n)/l:ℕ):ZMod 2)
  have x : a+c=(j:ZMod 2)*n := by simpa [a,c] using parity (j*n)
  have y : b+e=(j:ZMod 2)*n := by simpa [b,e,show (3:ZMod 2)=1 by decide] using parity (j*(3*n))
  have eq:=x.trans y.symm
  change a+b=c+e
  calc a+b = a+b+(c+c) := by rw [CharTwo.add_self_eq_zero,add_zero]
       _ = (a+c)+(b+c) := by abel
       _ = (b+e)+(b+c) := by rw [eq]
       _ = (b+b)+(c+e) := by abel
       _ = c+e := by rw [CharTwo.add_self_eq_zero,zero_add]

/-- Every actual modular site for the two supplied rows (u,3v) and
(3u,v) disagrees exactly when the corresponding doubled-phase cell does. -/
theorem actual_site {l u v : ℕ} (odd : Odd l) (up : 0<u) (vp : 0<v) (j : ℕ) (jl : j<l) :
    (j*u%l+j*(3*v)%l)%2 ≠ (j*(3*u)%l+j*v%l)%2 ↔
      3*(u*v)*j/l∈cells u v := by
  let Q:=3*(u*v)
  let k:=Q*j/l
  have lp : 0<l:=by have := Nat.odd_iff.mp odd; omega
  have qp : 0<Q:=by dsimp [Q]; positivity
  have kl : k<Q:=(Nat.div_lt_iff_lt_mul lp).mpr (Nat.mul_lt_mul_of_pos_left jl qp)
  have div (a b : ℕ) (h : Q=a*b) (bp : 0<b) : k/b=j*a/l := by
    dsimp [k]; rw [h,Nat.div_div_eq_div_mul,show a*b*j=(j*a)*b by ring,Nat.mul_div_mul_right _ _ bp]
  have mu : middle v k ↔ (j*u%l+j*(3*u)%l)%2=1 := by
    rw [raw_pair odd,←div u (3*v) (by dsimp [Q]; ring) (by omega),
      ←div (3*u) v (by dsimp [Q]; ring) vp]
    exact (floor_pair vp k).symm
  have mv : middle u k ↔ (j*v%l+j*(3*v)%l)%2=1 := by
    rw [raw_pair odd,←div v (3*u) (by dsimp [Q]; ring) (by omega),
      ←div (3*v) u (by dsimp [Q]; ring) up]
    exact (floor_pair up k).symm
  change _ ↔ k∈cells u v
  simp only [cells,mem_filter,mem_range,kl,true_and,mu,mv]; omega

private def edge (Q n : ℕ) := (n+(Q-1))/Q

private theorem enclosure {Q : ℕ} (qp : 0<Q) (n : ℕ) :
    n≤Q*edge Q n ∧ Q*edge Q n<n+Q := by
  have lo:=Nat.div_mul_le_self (n+(Q-1)) Q
  have hi:=Nat.lt_mul_div_succ (n+(Q-1)) qp
  dsimp [edge]
  rw [Nat.mul_comm _ Q] at lo
  rw [Nat.mul_add,Nat.mul_one] at hi
  omega

private theorem reach {Q n t : ℕ} (qp : 0<Q) : edge Q n≤t ↔ n≤Q*t := by
  obtain ⟨le,lt⟩:=enclosure qp n
  constructor
  · intro h; exact le.trans (Nat.mul_le_mul_left Q h)
  · intro h; by_contra! h'
    have h1 : t+1≤edge Q n:=h'
    have h2:=Nat.mul_le_mul_left Q h1
    rw [Nat.mul_add,Nat.mul_one] at h2; omega

/-- Unequally rounded counts on an equally spaced grid incur less than
one sample of error per selected half-open cell. -/
theorem grid_error {Q l : ℕ} (qp : 0<Q) (lp : 0<l) (A : Finset ℕ) (inside : A⊆range Q) :
    let N:=((range l).filter fun j=>Q*j/l∈A).card
    |(Q:ℤ)*N-l*A.card|≤(Q:ℤ)*A.card := by
  let T:=(range l).filter fun j=>Q*j/l∈A
  have maps : Set.MapsTo (fun j=>Q*j/l) T A:=fun _ hj=>(mem_filter.mp hj).2
  have count:=card_eq_sum_card_fiberwise maps
  have one (k) (hk:k∈A) :
      |(Q:ℤ)*((T.filter fun j=>Q*j/l=k).card:ℕ)-l|≤Q := by
    have bound:=mem_range.mp (inside hk)
    have cut : T.filter (fun j=>Q*j/l=k)=Ico (edge Q (k*l)) (edge Q ((k+1)*l)):=by
      ext j; simp only [T,mem_filter,mem_range,mem_Ico,reach qp,←not_le]
      have eq : Q*j/l=k ↔ k*l≤Q*j ∧ Q*j<(k+1)*l:=
        ⟨fun h=>⟨(Nat.le_div_iff_mul_le lp).mp h.ge,(Nat.div_lt_iff_lt_mul lp).mp (by omega)⟩,
          fun h=>Nat.le_antisymm (by have := (Nat.div_lt_iff_lt_mul lp).mpr h.2; omega)
            ((Nat.le_div_iff_mul_le lp).mpr h.1)⟩
      have top : (k+1)*l≤Q*l:=Nat.mul_le_mul_right l bound
      constructor
      · rintro ⟨_,yes⟩
        obtain ⟨x,y⟩:=eq.mp yes
        exact ⟨x,by omega⟩
      · rintro ⟨x,y⟩
        have hi : Q*j<(k+1)*l:=by omega
        have il:=Nat.lt_of_mul_lt_mul_left (hi.trans_le top)
        have yes:=eq.mpr ⟨x,hi⟩
        exact ⟨⟨by omega,yes▸hk⟩,yes⟩
    rw [cut,Nat.card_Ico]
    have mono : edge Q (k*l)≤edge Q ((k+1)*l):=
      Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right l (Nat.le_succ k)) _)
    push_cast [mono]
    obtain ⟨x,y⟩:=enclosure qp (k*l)
    obtain ⟨x',y'⟩:=enclosure qp ((k+1)*l)
    zify at x y x' y'
    rw [abs_le]; constructor <;> nlinarith only [x,y,x',y']
  change |(Q:ℤ)*(T.card:ℕ)-l*A.card|≤_
  rw [count,Nat.cast_sum,mul_sum]
  have sum_l : (l:ℤ)*A.card=∑ _k∈A,(l:ℤ):=by simp [mul_comm]
  rw [sum_l,←sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans ((sum_le_sum one).trans_eq (by simp [mul_comm]))

/-- The measured complete-grid count for these two actual modular rows
differs from its equal-cell prediction by at most one sample per marked
cell, uniformly in the grid width. -/
theorem measured_error {l u v : ℕ} (odd : Odd l) (up : 0<u) (vp : 0<v) :
    let Q:=3*(u*v)
    let C:=(cells u v).card
    let H:=((range l).filter fun j=>
      (j*u%l+j*(3*v)%l)%2≠(j*(3*u)%l+j*v%l)%2).card
    |(Q:ℤ)*H-l*C|≤(Q:ℤ)*C := by
  have lp : 0<l:=by have := Nat.odd_iff.mp odd; omega
  have eq : ((range l).filter fun j=>
      (j*u%l+j*(3*v)%l)%2≠(j*(3*u)%l+j*v%l)%2)=
      ((range l).filter fun j=>3*(u*v)*j/l∈cells u v):=by
    apply filter_congr; intro j hj; exact actual_site odd up vp j (mem_range.mp hj)
  dsimp only; rw [eq]
  exact grid_error (by positivity) lp _ (filter_subset _ _)

end PrimeFactors.ThirdRatioSquareWaveDistance
