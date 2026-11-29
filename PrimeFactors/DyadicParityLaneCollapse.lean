import PrimeFactors.QuadraticMomentPolynomial

/-! # Floor-sum parity on two opposite residue classes

Odd multiplication permutes residues modulo a power of two. This evaluates
the parity on a complete pair of residue lanes without iterating over it. -/

namespace PrimeFactors.DyadicParityLaneCollapse

open Finset

theorem sum_congr_mod {ι : Type*} (s : Finset ι) {f g : ι → ℕ}
    (agree : ∀ i ∈ s, f i ≡ g i [MOD 2]) : (∑ i ∈ s, f i) ≡ ∑ i ∈ s, g i [MOD 2] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | insert a s fresh ih =>
    simp only [sum_insert fresh]
    exact (agree _ (mem_insert_self ..)).add (ih (fun i hi => agree i (mem_insert_of_mem hi)))

private theorem floor_split {x y h w : ℕ} (hp : 0 < h) (sum : x+y=h*w) (nonzero : 0<x%h) :
    x/h+y/h+1=w := by
  have total : x%h+y%h+h*(x/h+y/h)=h*w := by
    rw [Nat.mul_add]
    have xx := Nat.mod_add_div x h
    have yy := Nat.mod_add_div y h
    omega
  have ax := Nat.mod_lt x hp
  have ay := Nat.mod_lt y hp
  have lower : h*(x/h+y/h)<h*w := by omega
  have upper : h*w<h*((x/h+y/h)+2) := by rw [Nat.mul_add,Nat.mul_two]; omega
  have lo := Nat.lt_of_mul_lt_mul_left lower
  have hi := Nat.lt_of_mul_lt_mul_left upper
  omega

/-- Pairing one term with its reflection replaces two floors by a single
floor at half the denominator, modulo two. -/
theorem reflected {h i w : ℕ} (hp : 0<h) (two : 2∣h) (io : Odd i) (wo : Odd w) (le : i≤h) :
    w*i/(2*h) + w*(h-i)/(2*h) ≡ w/2 + w*i/h [MOD 2] := by
  have prod := Nat.odd_iff.mp (wo.mul io)
  have modl := Nat.mod_mod_of_dvd (w*i) two
  have eq : w*i+w*(h-i)=h*w := by rw [←Nat.mul_add,Nat.add_sub_of_le le,Nat.mul_comm]
  have div := floor_split hp eq (by omega)
  have odd := Nat.odd_iff.mp wo
  rw [Nat.mul_comm 2 h,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul]
  change _%2=_%2
  by_cases parity : (w*i/h)%2=0 <;> omega

private theorem affine_residues {m w : ℕ} (cop : m.Coprime w) (mp : 0<m) (b : ℕ) :
    (∑ j∈range m, (w*j+b)%m) = ∑ j∈range m,j := by
  let f (j : ℕ) := (w*j+b)%m
  have inj : Set.InjOn f (range m) := by
    intro i hi j hj equal
    have modl : w*i+b ≡ w*j+b [MOD m] := equal
    exact (Nat.ModEq.cancel_left_of_coprime cop (modl.add_right_cancel' b)).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have cover : (range m).image f=range m := by
    apply eq_of_subset_of_card_le _ (by rw [card_image_of_injOn inj])
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.mod_lt _ mp)
  have perm := sum_image (f:=fun j : ℕ => j) inj
  rw [cover] at perm
  exact perm.symm

/-- Exact sum over a complete affine progression with coprime slope. -/
theorem complete {m w : ℕ} (mp : 0<m) (cop : m.Coprime w) (wo : Odd w) (b : ℕ) :
    (∑ j∈range m, (w*j+b)/m) = (w/2)*(m-1)+b := by
  have bal : m*(∑ j∈range m,(w*j+b)/m)+(∑ j∈range m,j) =
      w*(∑ j∈range m,j)+m*b := by
    calc
      _ = ∑ j∈range m,(w*j+b) := by
        rw [←affine_residues cop mp b,mul_sum,←sum_add_distrib]
        exact sum_congr rfl fun j _ => Nat.div_add_mod _ _
      _ = _ := by rw [sum_add_distrib, mul_sum, sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
  have tri := sum_range_id_mul_two m
  have eq : w=2*(w/2)+1 := by have := Nat.odd_iff.mp wo; omega
  conv at bal => rhs; rw [eq]
  apply Nat.eq_of_mul_eq_mul_left mp
  nlinarith only [bal, congrArg (fun z : ℕ => (w/2)*z) tri]

/-- Take i=b+Lj with 0≤j<M, together with the reflected indices LM−i.
The result depends only on the low bits of w when the base width L is dyadic. -/
theorem pair {L M b w : ℕ} (lp : 0<L) (mp : 0<M) (two : Even L)
    (bo : Odd b) (small : b<L) (wo : Odd w) (cop : M.Coprime w) :
    (∑ j∈range M, (w*(b+L*j)/(2*(L*M)) + w*(L*M-(b+L*j))/(2*(L*M)))) ≡
      w/2 + w*b/L [MOD 2] := by
  have decomp (j : ℕ) : w*(b+L*j)/(L*M) = (w*j+w*b/L)/M := by
    rw [←Nat.div_div_eq_div_mul,Nat.mul_add,show w*(L*j)=L*(w*j) by ring,
      Nat.add_mul_div_left _ _ lp,Nat.add_comm (w*b/L)]
  have first := sum_congr_mod (range M) (f:=fun j => w*(b+L*j)/(2*(L*M))+w*(L*M-(b+L*j))/(2*(L*M)))
    (g:=fun j => w/2 + (w*j+w*b/L)/M) (fun j hj => by
      have cap := Nat.mul_le_mul_left L (show j+1 ≤ M from mem_range.mp hj)
      rw [Nat.mul_succ] at cap
      dsimp only
      rw [←decomp]
      exact reflected (Nat.mul_pos lp mp) ((even_iff_two_dvd.mp two).trans (dvd_mul_right L M))
        (bo.add_even (two.mul_right j)) wo (by omega))
  dsimp only at first
  conv at first => rhs; rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,complete mp cop wo]
  simp only [Nat.cast_id] at first
  apply first.trans
  have eq : M*(w/2)=(M-1)*(w/2)+w/2 := by
    rw [←Nat.succ_mul,show (M-1).succ=M by omega]
  rw [eq, Nat.mul_comm (w/2) (M-1)]
  change _%2=_%2
  omega

private theorem blocks (m l : ℕ) (g : ℕ → ℕ) :
    (∑ t ∈ range (m*l), g t) = ∑ b ∈ range l, ∑ j ∈ range m, g (b+l*j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    simp only [sum_range_succ, sum_add_distrib]
    rw [Nat.mul_comm m l]
    congr 1
    exact sum_congr rfl fun i _ => congrArg g (Nat.add_comm _ _)

private theorem slide (n : ℕ) (g : ℕ → ℕ) (first : g 0=0) (last : g n=0) :
    (∑ i ∈ range n, g (i+1)) = ∑ i ∈ range n, g i := by
  have h := (sum_range_succ' g n).symm.trans (sum_range_succ g n)
  omega

private theorem mirror (n : ℕ) (g : ℕ → ℕ) (first : g 0=0) (mid : g n=0) :
    (∑ i ∈ range (2*n), g i) = ∑ i ∈ range n, (g (i+1)+g (2*n-(i+1))) := by
  rw [two_mul,sum_range_add,sum_add_distrib,slide _ _ first mid,add_right_inj]
  conv_lhs => rw [←sum_range_reflect _ n]
  apply sum_congr rfl
  intro i hi
  have lt := mem_range.mp hi
  congr 1
  omega

/-- A symmetric, periodically repeated mask on a half-period decodes from
a sum over the first half of its own period. The zero values at even
positions remove the two possible fixed residues. -/
theorem weighted {l m w : ℕ} (lp : 0<l) (mp : 0<m) (evenl : Even l) (wo : Odd w)
    (cop : m.Coprime w) (g : ℕ → ℕ) (zero : ∀ i, Even i → g i=0)
    (period : ∀ b j, g (b+2*l*j)=g b) (symm : ∀ b≤2*l, g (2*l-b)=g b) :
    (∑ i ∈ range ((2*l)*m), g i*(w*i/(2*((2*l)*m)))) ≡
      ∑ b ∈ range l,g b*(w/2+w*b/(2*l)) [MOD 2] := by
  let L := 2*l
  let U := 2*(L*m)
  let f (i : ℕ) := g i*(w*i/U)
  let A (b : ℕ) := ∑ j∈range m, f (b+L*j)
  have Aeq (b : ℕ) : A b = g b*(∑ j∈range m, w*(b+L*j)/U) := by
    simp only [A,f,period,L,mul_sum]
  have zA (b : ℕ) (eb : Even b) : A b=0 := by rw [Aeq,zero b eb,zero_mul]
  have mid (b : ℕ) (pos : 0<b) (small : b≤l) :
      A b+A (L-b) ≡ g b*(w/2+w*b/L) [MOD 2] := by
    rw [Aeq,Aeq,symm b (by omega),←Nat.mul_add]
    by_cases bo : Odd b
    · apply Nat.ModEq.mul_left
      conv_lhs => rhs; rw [←sum_range_reflect _ m]
      rw [←sum_add_distrib]
      have same (j : ℕ) (hj : j∈range m) : L-b+L*(m-1-j)=L*m-(b+L*j) := by
        have lt := mem_range.mp hj
        have prod := congrArg (fun x : ℕ => L*x) (show (m-1-j)+j+1=m by omega)
        simp only [Nat.mul_add,Nat.mul_one] at prod
        have fit : b≤L := by dsimp [L]; omega
        omega
      convert pair (L:=L) (M:=m) (by dsimp [L]; omega) mp (even_two_mul l) bo
        (by dsimp [L]; omega) wo cop using 1
      exact sum_congr rfl fun j hj => by rw [same j hj]
    · rw [zero b (Nat.not_odd_iff_even.mp bo),zero_mul,zero_mul]
  change (∑ i∈range (L*m),f i) ≡ _ [MOD 2]
  rw [Nat.mul_comm L m,blocks]
  change (∑ b∈range (2*l),A b) ≡ _ [MOD 2]
  rw [mirror l A (zA 0 (by decide)) (zA l evenl)]
  have lifted := sum_congr_mod (range l) (f:=fun i => A (i+1)+A (L-(i+1)))
      (g:=fun i => g (i+1)*(w/2+w*(i+1)/L))
      (fun i hi => mid (i+1) (by omega) (mem_range.mp hi))
  have slide' := slide l (fun b => g b*(w/2+w*b/L)) (by simp [zero 0 (by decide)])
    (by simp [zero l evenl])
  exact lifted.trans (by rw [slide'])

def threeFloors (L p q i : ℕ) := i*(p*q)/L + i*p/L + i*q/L

private theorem swap_args (L p q i : ℕ) : threeFloors L p q i = (p*q)*i/L + p*i/L + q*i/L := by
  rw [threeFloors,Nat.mul_comm i (p*q),Nat.mul_comm i p,Nat.mul_comm i q]

private theorem half_constants {p q : ℕ} (po : Odd p) (qo : Odd q) :
    ((p*q)/2+p/2+q/2)%2=0 := by
  obtain ⟨x,rfl⟩ := po
  obtain ⟨y,rfl⟩ := qo
  rw [show (2*x+1)*(2*y+1)=(2*(x*y)+x+y)*2+1 by ring]
  have eq (z : ℕ) : (z*2+1)/2=z := by omega
  rw [eq,show (2*x+1)/2=x by omega,show (2*y+1)/2=y by omega]
  omega

theorem weighted_three {l m p q : ℕ} (lp : 0<l) (mp : 0<m) (evenl : Even l)
    (po : Odd p) (qo : Odd q) (cp : m.Coprime p) (cq : m.Coprime q)
    (g : ℕ → ℕ) (zero : ∀ i, Even i → g i=0) (period : ∀ b j, g (b+2*l*j)=g b)
    (symm : ∀ b≤2*l, g (2*l-b)=g b) :
    (∑ i ∈ range ((2*l)*m), g i * threeFloors (2*((2*l)*m)) p q i) ≡
      ∑ b ∈ range l,g b * threeFloors (2*l) p q b [MOD 2] := by
  let h (w : ℕ) (o : Odd w) (c : m.Coprime w) := weighted lp mp evenl o c g zero period symm
  have all := ((h (p*q) (po.mul qo) (cp.mul_right cq)).add (h p po cp)).add (h q qo cq)
  let L:=2*l
  calc
    _ ≡ ∑ b∈range l, g b*(((p*q)/2+(p*q)*b/L)+(p/2+p*b/L)+(q/2+q*b/L)) [MOD 2] := by
      simpa only [swap_args,L,mul_add,sum_add_distrib] using all
    _ ≡ _ [MOD 2] := by
      apply sum_congr_mod
      intro b _
      apply Nat.ModEq.mul_left
      simp only [swap_args,L]
      have := half_constants po qo
      change _%2=_%2
      omega

private theorem shift_factor {L : ℕ} (lp : 0<L) (p q i j : ℕ) (odd : Odd q) :
    threeFloors L (p+L*j) q i ≡ threeFloors L p q i [MOD 2] := by
  rw [threeFloors,threeFloors,
      show i*((p+L*j)*q)=i*(p*q)+L*(i*q*j) by ring,
      show i*(p+L*j)=i*p+L*(i*j) by ring,Nat.add_mul_div_left _ _ lp,Nat.add_mul_div_left _ _ lp]
  obtain ⟨z,eq⟩ := odd
  have extra : i*q*j+i*j=2*(i*j*(z+1)) := by rw [eq]; ring
  change _%2=_%2
  omega

private theorem commute (L p q i : ℕ) : threeFloors L p q i=threeFloors L q p i := by
  unfold threeFloors
  rw [Nat.mul_comm p q]
  omega

theorem reduce_factors {L p q : ℕ} (lp : 0<L) (two : 2∣L) (po : Odd p) (qo : Odd q) (i : ℕ) :
    threeFloors L p q i ≡ threeFloors L (p%L) (q%L) i [MOD 2] := by
  have a := shift_factor lp (p%L) q i (p/L) qo
  rw [Nat.mod_add_div] at a
  have odd : Odd (p%L) := Nat.odd_iff.mpr ((Nat.mod_mod_of_dvd p two).trans (Nat.odd_iff.mp po))
  have b := shift_factor lp (q%L) (p%L) i (q/L) odd
  rw [Nat.mod_add_div,commute L q (p%L),commute L (q%L) (p%L)] at b
  exact a.trans b

end PrimeFactors.DyadicParityLaneCollapse
