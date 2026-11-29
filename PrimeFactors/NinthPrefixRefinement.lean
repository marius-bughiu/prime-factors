import PrimeFactors.TripledDyadicPrefix
import PrimeFactors.DyadicParityLaneCollapse

/-! # Distinguishing the fifth oriented sum bit near the first ninth

A finite base certificate leaves just the two small residue pairs. At every
higher grid, two points below the ninth separate the incompatible lifts,
except the original two pairs. One point above the ninth separates those. -/

namespace PrimeFactors.NinthPrefixRefinement

open DyadicParityLaneCollapse

abbrev raw (H p q j : ℕ) := TripledDyadicPrefix.raw j H p q

def width (k : ℕ) := 64*2^k

def oriented (s : ℕ) := if s%8=2 then s%32 else (32-s%32)%32

def Represents (H p q x y : ℕ) : Prop :=
  ((p%H=x ∧ q%H=y) ∨ (p%H=y ∧ q%H=x)) ∨
  ((p%H=H-x ∧ q%H=H-y) ∨ (p%H=H-y ∧ q%H=H-x))

def Aligned (H p q a b : ℕ) : Prop := p%H=1 ∧ q%H=9 ∧ a%H=3 ∧ b%H=3

/-- Clearing a common positive factor leaves a rational observation fixed. -/
theorem scale (H c p q j : ℕ) (pos : 0<c) : raw (c*H) p q (c*j)=raw H p q j := by
  simp only [raw,TripledDyadicPrefix.raw,Nat.mul_assoc,Nat.mul_div_mul_left _ _ pos]

/-- Numerators strictly below the first ninth at the common denominator. -/
noncomputable def lowMenu : ℕ → Finset ℕ
  | 0 => {1,2,4,5,6}
  | k+1 => insert 1 (insert (8*2^k+1) ((lowMenu k).image (2*·)))

/-- The last point is the first dyadic grid point above one ninth. -/
noncomputable def menu (k : ℕ) : Finset ℕ := insert (width k/9+1) (lowMenu k)

theorem low_bound (k : ℕ) {j : ℕ} (mem : j∈lowMenu k) : 9*j<width k := by
  induction k generalizing j with
  | zero => simp only [lowMenu,Finset.mem_insert,Finset.mem_singleton] at mem; dsimp [width]; omega
  | succ k ih =>
    have pos : 0<2^k := by positivity
    have fine : width (k+1)=128*2^k := by dsimp [width]; rw [pow_succ]; ring
    rw [fine]
    simp only [lowMenu,Finset.mem_insert,Finset.mem_image] at mem
    rcases mem with rfl|rfl|⟨b,hb,rfl⟩
    · omega
    · omega
    · have:=ih hb; dsimp only [width] at this; omega

theorem menu_bound (k : ℕ) {j : ℕ} (mem : j∈menu k) : j≤width k/9+1 := by
  rcases Finset.mem_insert.mp mem with rfl|hit
  · rfl
  · have:=low_bound k hit; omega

theorem menu_size (k : ℕ) : (menu k).card≤6+2*k := by
  have lo (r : ℕ) : (lowMenu r).card≤5+2*r := by
    induction r with
    | zero => decide
    | succ r ih =>
      have i:=Finset.card_image_le (s:=lowMenu r) (f:=(2*·))
      have b:=Finset.card_insert_le (8*2^r+1) ((lowMenu r).image (2*·))
      have a:=Finset.card_insert_le 1 (insert (8*2^r+1) ((lowMenu r).image (2*·)))
      dsimp only [lowMenu]; omega
  have a:=Finset.card_insert_le (width k/9+1) (lowMenu k)
  dsimp only [menu]; have:=lo k; omega

private theorem narrow {k p q a b : ℕ}
    (same : ∀ j∈lowMenu (k+1),raw (width (k+1)) p q j=raw (width (k+1)) a b j) :
    ∀ j∈lowMenu k,raw (width k) p q j=raw (width k) a b j := by
  intro j hj
  have m : 2*j∈lowMenu (k+1) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,hj,rfl⟩))
  have s:=same (2*j) m
  rw [show width (k+1)=2*width k by dsimp [width]; rw [pow_succ]; ring,
    scale _ _ _ _ _ (by decide),scale _ _ _ _ _ (by decide)] at s
  exact s

/-- The sparse final-width readings contain the five base observations. -/
theorem base_readings (k p q a b : ℕ) (same : ∀ j∈menu k,raw (width k) p q j=raw (width k) a b j) :
    ∀ j∈lowMenu 0,raw 64 p q j=raw 64 a b j := by
  have rec (t : ℕ) (h : ∀ j∈lowMenu t,raw (width t) p q j=raw (width t) a b j) :
      ∀ j∈lowMenu 0,raw 64 p q j=raw 64 a b j := by
    induction t with
    | zero => exact h
    | succ t ih => exact ih (narrow h)
  exact rec k (fun j hit=>same j (Finset.mem_insert_of_mem hit))

private theorem reduced {H p q : ℕ} (hp : 0<H) (two : 2∣H) (po : Odd p) (qo : Odd q) (j : ℕ) :
    raw H p q j=raw H (p%H) (q%H) j := reduce_factors hp two po qo j

private def code (p q : ℕ) := raw 64 p q 1+2*raw 64 p q 2+4*raw 64 p q 4+
  8*raw 64 p q 5+16*raw 64 p q 6

/-- Each bit of a mask records whether an attained five-bit observation
has a signed sum at least 16. The exceptional observation is treated separately. -/
private def mask : ℕ → ℕ
  | 0 => 16909316 | 1 => 134234688 | 2 => 270533185 | 3 => 196611
  | 4 => 131084 | 5 => 67682306 | 6 => 536887425 | _ => 16843009

private def Cert (p q : ℕ) : Prop :=
  let n:=(p*q)%64
  let w:=code p q
  if n=9 ∧ w=0 then
    (Represents 64 p q 1 9 ∧ oriented (p+q)=10) ∨ (Represents 64 p q 3 3 ∧ oriented (p+q)=26)
  else oriented (p+q)=(n+1)%16+16*(mask (n/8)/2^w%2)

private theorem base_table : ∀ i : Fin 64, ∀ v : Fin 8,
    let j:=i.val%8+8*v.val
    (i.val*j)%8=1 → Cert i.val j := by
  unfold Cert Represents
  decide +kernel

private theorem certificate (p q : ℕ) (one : (p*q)%8=1) : Cert p q := by
  let i : Fin 64 := ⟨p%64,Nat.mod_lt _ (by decide)⟩
  let j:=q%64
  let v : Fin 8 := ⟨j/8,by dsimp [j]; omega⟩
  have test : ∀ a b : Fin 8,(a.val*b.val)%8=1 → a.val=b.val := by decide +kernel
  have low:=test ⟨_,Nat.mod_lt p (by decide)⟩ ⟨_,Nat.mod_lt q (by decide)⟩ ((Nat.mul_mod ..).symm.trans one)
  have eq : i.val%8+8*v.val=j := by dsimp [i,j,v]; dsimp only at low; omega
  have h:=base_table i v
  dsimp only at h
  rw [eq] at h
  have prod : (p*q)%64=(i.val*j)%64 := Nat.mul_mod ..
  have sum : (p+q)%64=(i.val+j)%64 := Nat.add_mod ..
  have ori : oriented (p+q)=oriented (i.val+j) := by simp only [oriented,show (p+q)%8=(i.val+j)%8 by omega,show (p+q)%32=(i.val+j)%32 by omega]
  obtain ⟨po,qo⟩:=Nat.odd_mul.mp (Nat.odd_iff.mpr (show (p*q)%2=1 by omega))
  have cd : code p q=code i.val j := by
    simp only [code,reduced (H:=64) (by decide) (by decide) po qo]
    rfl
  have out:=h (by omega)
  dsimp only [Cert] at out ⊢
  rw [prod,ori,cd]
  simpa only [Represents,i,j,Nat.mod_mod] using out

/-- Agreement at the base grid and disagreement of the signed sums forces
exactly the two displayed unordered modular shapes up to simultaneous sign. -/
theorem base_sparse {p q a b : ℕ} (one : (p*q)%8=1) (prod : p*q≡a*b [MOD 64])
    (same : ∀ j∈lowMenu 0,raw 64 p q j=raw 64 a b j) (different : oriented (p+q)≠oriented (a+b)) :
    (Represents 64 p q 1 9 ∧ Represents 64 a b 3 3) ∨ (Represents 64 a b 1 9 ∧ Represents 64 p q 3 3) := by
  have h:=certificate p q one
  have h':=certificate a b (by have e:=prod.of_dvd (by decide : 8∣64); exact Eq.trans e.symm one)
  have cd : code p q=code a b := by simp only [code,same _ (by decide : 1∈lowMenu 0),same _ (by decide : 2∈lowMenu 0),
    same _ (by decide : 4∈lowMenu 0),same _ (by decide : 5∈lowMenu 0),same _ (by decide : 6∈lowMenu 0)]
  dsimp only [Cert] at h h'
  rw [show (p*q)%64=(a*b)%64 from prod,cd] at h
  split_ifs at h h' with hit
  · rcases h with ⟨s,h⟩|⟨s,h⟩ <;> rcases h' with ⟨t,h'⟩|⟨t,h'⟩ <;> first | exact Or.inl ⟨s,t⟩ | exact Or.inr ⟨t,s⟩ | omega
  · exact (different (h.trans h'.symm)).elim

theorem base {p q a b : ℕ} (one : (p*q)%8=1) (prod : p*q≡a*b [MOD 64])
    (same : ∀ j≤7,raw 64 p q j=raw 64 a b j) (different : oriented (p+q)≠oriented (a+b)) :
    (Represents 64 p q 1 9 ∧ Represents 64 a b 3 3) ∨ (Represents 64 a b 1 9 ∧ Represents 64 p q 3 3) := by
  apply base_sparse one prod _ different
  intro j mem
  exact same j (by have:=low_bound 0 mem; change 9*j<64 at this; omega)

private theorem half_shift (H w z : ℕ) (hp : 0<H) (small : w<2*H) :
    (w+H*z)/(2*H)=z/2+(if H≤w ∧ z%2=1 then 1 else 0) := by
  have eq : w+H*z=(w+H*(z%2))+(2*H)*(z/2) := by
    conv_lhs => rw [←Nat.mod_add_div z 2]
    ring
  rw [eq,Nat.add_mul_div_left _ _ (by omega)]
  by_cases odd : z%2=1
  · rw [odd,Nat.mul_one]
    by_cases big : H≤w
    · rw [if_pos ⟨big,rfl⟩,Nat.div_eq_of_lt_le (by omega : 1*(2*H)≤w+H) (by omega : w+H<(1+1)*(2*H))]
      omega
    · rw [if_neg (by simp [big]),Nat.div_eq_of_lt (by omega)]; omega
  · rw [show z%2=0 by omega,Nat.mul_zero,Nat.add_zero,if_neg (by simp : ¬(H≤w ∧ 0=1)),Nat.div_eq_of_lt small]; omega

private def piece (k r c z : ℕ) := z/2 + if 64*k≤(1+8*k*r)*c ∧ z%2=1 then 1 else 0

private theorem floor_at (k r c z : ℕ) (kp : 0<k) (bound : (1+8*k*r)*c<128*k) :
    (1+8*k*r)*(c+64*k*z)/(128*k)=4*(k*r*z)+piece k r c z := by
  have hk : 0<128*k := by omega
  rw [show (1+8*k*r)*(c+64*k*z)=((1+8*k*r)*c+64*k*z)+(128*k)*(4*(k*r*z)) by ring,
    Nat.add_mul_div_left _ _ hk]
  have h:=half_shift (64*k) ((1+8*k*r)*c) z (by omega) (by omega)
  rw [show 2*(64*k)=128*k by ring] at h
  rw [h]; exact Nat.add_comm ..

private def cross (k x y e f : ℕ) := x*f+y*e+64*k*e*f

private theorem sample (k r x y e f : ℕ) (kp : 0<k) (small : (1+8*k*r)*(x*y)<128*k)
    (sx : (1+8*k*r)*x<128*k) (sy : (1+8*k*r)*y<128*k) :
    raw (128*k) (x+64*k*e) (y+64*k*f) (1+8*k*r)=
      (piece k r (x*y) (cross k x y e f)+piece k r x e+piece k r y f)%2 := by
  dsimp only [raw,TripledDyadicPrefix.raw]
  rw [show (x+64*k*e)*(y+64*k*f)=x*y+64*k*(cross k x y e f) by dsimp [cross]; ring,
    floor_at k r (x*y) _ kp small,floor_at k r x e kp sx,floor_at k r y f kp sy]
  omega

private theorem cross_parity {k x y : ℕ} (kp : 0<k) (eq : 9+64*k*x≡9+64*k*y [MOD 128*k]) :
    x%2=y%2 := by
  have e : (9+64*k*x)%(64*k*2)=(9+64*k*y)%(64*k*2) := by simpa only [show 64*k*2=128*k by ring] using eq
  have h:=congrArg (·/(64*k)) e
  simpa only [Nat.mod_mul_right_div_self,Nat.add_mul_div_left _ _ (by omega : 0<64*k),
    Nat.div_eq_of_lt (by omega : 9<64*k),Nat.zero_add] using h

private theorem children (k : ℕ) (kp : 0<k) (e f u v : Fin 2)
    (prod : (1+64*k*e.val)*(9+64*k*f.val)≡(3+64*k*u.val)*(3+64*k*v.val) [MOD 128*k])
    (lo : raw (128*k) (1+64*k*e.val) (9+64*k*f.val) 1=raw (128*k) (3+64*k*u.val) (3+64*k*v.val) 1)
    (hi : raw (128*k) (1+64*k*e.val) (9+64*k*f.val) (8*k+1)=raw (128*k) (3+64*k*u.val) (3+64*k*v.val) (8*k+1)) :
    e.val=0 ∧ f.val=0 ∧ u.val=0 ∧ v.val=0 := by
  have expand (x y i j : ℕ) : (x+64*k*i)*(y+64*k*j)=x*y+64*k*(cross k x y i j) := by dsimp [cross]; ring
  rw [expand,expand] at prod
  have par:=cross_parity kp prod
  have A (r : ℕ) (hr : r=0 ∨ r=1) := sample k r 1 9 e.val f.val kp
    (by rcases hr with rfl|rfl <;> omega) (by rcases hr with rfl|rfl <;> omega) (by rcases hr with rfl|rfl <;> omega)
  have C (r : ℕ) (hr : r=0 ∨ r=1) := sample k r 3 3 u.val v.val kp
    (by rcases hr with rfl|rfl <;> omega) (by rcases hr with rfl|rfl <;> omega) (by rcases hr with rfl|rfl <;> omega)
  have zero (r : ℕ) : 1+8*r*0=1 := by simp
  have one (r : ℕ) : 1+8*r*1=8*r+1 := by omega
  have a0:=A 0 (Or.inl rfl); have c0:=C 0 (Or.inl rfl)
  have a1:=A 1 (Or.inr rfl); have c1:=C 1 (Or.inr rfl)
  rw [zero] at a0 c0; rw [one] at a1 c1
  have h0:=(a0.symm.trans lo).trans c0; have h1:=(a1.symm.trans hi).trans c1
  clear lo hi prod A C a0 a1 c0 c1
  have dry (c z : ℕ) (limit : c≤9) : piece k 0 c z=z/2 := by
    simp [piece,show ¬64*k≤c by omega]
  have small (c z : ℕ) (limit : c≤3) : piece k 1 c z=z/2 := by
    have bound : ¬64*k≤(1+8*k)*c := by
      have h:=Nat.mul_le_mul_left (1+8*k) limit
      omega
    simp [piece,bound]
  have nine (z : ℕ) : piece k 1 9 z=z/2+z%2 := by
    simp only [piece,Nat.mul_one,show 64*k≤(1+8*k)*9 by omega,true_and]
    split_ifs <;> omega
  norm_num only [Nat.reduceMul,Nat.one_mul] at h0 h1
  rw [dry 9 _ (by decide),dry 1 _ (by decide),dry 9 _ (by decide),dry 9 _ (by decide),
    dry 3 _ (by decide),dry 3 _ (by decide)] at h0
  rw [nine,small 1 _ (by decide),nine,nine,small 3 _ (by decide),small 3 _ (by decide)] at h1
  have half10 : (10+64*k)/2=5+32*k := by omega
  have half6 : (6+64*k)/2=3+32*k := by omega
  have even10 : (10+64*k)%2=0 := by omega
  have even6 : (6+64*k)%2=0 := by omega
  have odd5 : (5+32*k)%2=1 := by omega
  have even6' : (5+32*k+1)%2=0 := by omega
  have odd3 : (3+32*k)%2=1 := by omega
  fin_cases e <;> fin_cases f <;> fin_cases u <;> fin_cases v <;>
    norm_num [cross,half10,half6,even10,even6,odd5,even6',odd3] at par h0 h1 ⊢

private theorem child {p H c : ℕ} (hp : 0<H) (low : p%H=c) :
    ∃ e : Fin 2,p%(2*H)=c+H*e.val := by
  let a:=p%(2*H)
  have al : a<2*H := Nat.mod_lt _ (by omega)
  have same : a%H=c := (Nat.mod_mod_of_dvd p (dvd_mul_left H 2)).trans low
  refine ⟨⟨a/H,(Nat.div_lt_iff_lt_mul hp).mpr al⟩,?_⟩
  change a=c+H*(a/H)
  rw [←same,Nat.mod_add_div]

private theorem refine_step {k p q a b : ℕ} (kp : 0<k) (init : Aligned (64*k) p q a b)
    (prod : p*q≡a*b [MOD 128*k])
    (lo : raw (128*k) p q 1=raw (128*k) a b 1)
    (hi : raw (128*k) p q (8*k+1)=raw (128*k) a b (8*k+1)) : Aligned (128*k) p q a b := by
  obtain ⟨ip,iq,ia,ib⟩:=init
  have lift {x c : ℕ} (u : x%(64*k)=c) : ∃ e : Fin 2, x%(128*k)=c+64*k*e.val := by
    simpa only [show 2*(64*k)=128*k by ring] using child (by omega : 0<64*k) u
  obtain ⟨e,pe⟩:=lift ip; obtain ⟨f,qf⟩:=lift iq
  obtain ⟨u,au⟩:=lift ia; obtain ⟨v,bv⟩:=lift ib
  have two : 2∣64*k := (by decide : 2∣64).trans (dvd_mul_right ..)
  have z (x y : ℕ) (odd : Odd y) (h : x%(64*k)=y) : Odd x := Nat.odd_iff.mpr
    ((Nat.mod_mod_of_dvd x two).symm.trans (h ▸ Nat.odd_iff.mp odd))
  have two' : 2∣128*k := (by decide : 2∣128).trans (dvd_mul_right ..)
  have redP (j : ℕ):=reduced (by omega : 0<128*k) two' (z _ 1 (by decide) ip) (z _ 9 (by decide) iq) j
  have redA (j : ℕ):=reduced (by omega : 0<128*k) two' (z _ 3 (by decide) ia) (z _ 3 (by decide) ib) j
  have proj := (((Nat.mod_modEq p (128*k)).mul (Nat.mod_modEq q (128*k))).trans prod).trans
    ((Nat.mod_modEq a (128*k)).mul (Nat.mod_modEq b (128*k))).symm
  have l':=(redP 1).symm.trans (lo.trans (redA 1))
  have h':=(redP _).symm.trans (hi.trans (redA _))
  rw [pe,qf,au,bv] at proj l' h'
  obtain ⟨he,hf,hu,hv⟩:=children k kp e f u v proj l' h'
  simp [Aligned,pe,qf,au,bv,he,hf,hu,hv]

/-- Agreement strictly below the first ninth preserves only the unshifted
representatives at every depth after the finite base ambiguity is fixed. -/
theorem below_sparse (k p q a b : ℕ) (init : Aligned 64 p q a b) (prod : p*q≡a*b [MOD width k])
    (same : ∀ j∈lowMenu k,raw (width k) p q j=raw (width k) a b j) : Aligned (width k) p q a b := by
  induction k with
  | zero => simpa [width] using init
  | succ k ih =>
    let T:=2^k
    have tp : 0<T := by dsimp [T]; positivity
    have fine : width (k+1)=128*T := by dsimp [width,T]; rw [pow_succ]; ring
    have smaller : width k∣width (k+1) := ⟨2,by dsimp [width]; rw [pow_succ]; ring⟩
    have earlier:=ih (prod.of_dvd smaller) (narrow same)
    have l:=same 1 (Finset.mem_insert_self ..)
    have h:=same (8*2^k+1) (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    rw [fine] at prod l h ⊢
    exact refine_step tp earlier prod l h

theorem below (k p q a b : ℕ) (init : Aligned 64 p q a b) (prod : p*q≡a*b [MOD width k])
    (same : ∀ j,9*j<width k → raw (width k) p q j=raw (width k) a b j) : Aligned (width k) p q a b :=
  below_sparse k p q a b init prod (fun j hit=>same j (low_bound k hit))

/-- A grid ending at its first numerator strictly above one ninth separates
the two surviving shapes. The largest fraction is at most 1/9 + 1/width. -/
theorem normalized_sparse (k p q a b : ℕ) (init : Aligned 64 p q a b) (prod : p*q≡a*b [MOD width k])
    (same : ∀ j∈menu k,raw (width k) p q j=raw (width k) a b j) : False := by
  let H:=width k
  let j:=H/9+1
  have atGrid:=below_sparse k p q a b init prod (fun j hit=>same j (Finset.mem_insert_of_mem hit))
  obtain ⟨pp,qq,aa,bb⟩:=atGrid
  have big : 64≤H := by
    dsimp only [H,width]
    have h : 0<2^k := by positivity
    omega
  have two : 2∣H := (by decide : 2∣64).trans (dvd_mul_right ..)
  have z (x y : ℕ) (odd : Odd y) (h : x%H=y) : Odd x := Nat.odd_iff.mpr
    ((Nat.mod_mod_of_dvd x two).symm.trans (h ▸ Nat.odd_iff.mp odd))
  have left:=reduced (by omega : 0<H) two (z _ 1 (by decide) pp) (z _ 9 (by decide) qq) j
  have right:=reduced (by omega : 0<H) two (z _ 3 (by decide) aa) (z _ 3 (by decide) bb) j
  change p%H=1 at pp; change q%H=9 at qq; change a%H=3 at aa; change b%H=3 at bb
  rw [pp,qq] at left; rw [aa,bb] at right
  have eq:=(left.symm.trans (same j (Finset.mem_insert_self ..))).trans right
  have nine : j*9/H=1 := Nat.div_eq_of_lt_le (by dsimp [j]; omega) (by dsimp [j]; omega)
  have three : j*3/H=0 := Nat.div_eq_of_lt (by dsimp [j]; omega)
  have single : j/H=0 := Nat.div_eq_of_lt (by dsimp [j]; omega)
  norm_num [raw,TripledDyadicPrefix.raw,nine,three,single] at eq

theorem normalized (k p q a b : ℕ) (init : Aligned 64 p q a b) (prod : p*q≡a*b [MOD width k])
    (same : ∀ j≤width k/9+1,raw (width k) p q j=raw (width k) a b j) : False :=
  normalized_sparse k p q a b init prod (fun j mem=>same j (menu_bound k mem))

end PrimeFactors.NinthPrefixRefinement
