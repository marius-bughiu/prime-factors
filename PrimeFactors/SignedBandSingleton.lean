import PrimeFactors.SignedBandCompanionDivisors
import PrimeFactors.SignedMaskRunCount

/-! A group consisting of a signed binary power fixes the entire power-of-two
part of the product of the shifted roots. At the units digit this determines
a public height cutoff for the residual mask on equal-width products. -/
namespace PrimeFactors.SignedBandSingleton

open SignedBinaryWeight SignedMaskEncoding SignedBandQuadratic
open SignedBandCompanionDivisors
set_option exponentiation.threshold 2048

private theorem no_three {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (large : 5≤p)
    (lt : p<q) : ¬3∣p*q := by
  intro h
  rcases Nat.prime_three.dvd_mul.mp h with l|r
  · have := (Nat.dvd_prime hp).mp l; omega
  · have := (Nat.dvd_prime hq).mp r; omega

private theorem no_whole {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (large : 5≤p)
    (lt : p<q) (f g : ℕ→Bool) (apart : ∀ x∈target (p*q), f x.1=true → g x.1=false)
    {s t x y : ℤ} (hs : s=selected f (p*q)) (ht : t=selected g (p*q)) (sn : s≠0) (tn : t≠0)
    (sum : x+y=(p*q:ℕ)+s-t) (prod : x*y=(p*q:ℕ)*s) : ¬p*q∣x.natAbs := by
  intro div
  exact no_three hp hq large lt (three_of_saturated (Nat.mul_pos hp.pos hq.pos) f g apart hs ht
    sn tn sum prod (Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using div)))

private theorem split_abs {p q i : ℕ} {s x y : ℤ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (mag : s.natAbs=2^i) (prod : x*y=(p*q:ℕ)*s)
    (nx : ¬p*q∣x.natAbs) (ny : ¬p*q∣y.natAbs) :
    ∃ (u v : ℕ) (a b : ℤ), u+v=i ∧ a.natAbs=2^u ∧ b.natAbs=2^v ∧ a*b=s ∧
      ((x=p*a ∧ y=q*b) ∨ (y=p*a ∧ x=q*b)) := by
  have pq : p*q∣x.natAbs*y.natAbs := by
    rw [←Int.natAbs_mul,prod,Int.natAbs_mul,Int.natAbs_natCast]; exact dvd_mul_right ..
  have pd := hp.dvd_mul.mp ((dvd_mul_right p q).trans pq)
  have qd := hq.dvd_mul.mp ((dvd_mul_left q p).trans pq)
  have cop := (Nat.coprime_primes hp hq).mpr lt.ne
  have orient {x y : ℤ} (prod : x*y=(p*q:ℕ)*s) (px : p∣x.natAbs) (qy : q∣y.natAbs) :
      ∃ (u v : ℕ) (a b : ℤ), u+v=i ∧ a.natAbs=2^u ∧ b.natAbs=2^v ∧ a*b=s ∧ x=p*a ∧ y=q*b := by
    obtain ⟨a,xa⟩ := Int.natAbs_dvd_natAbs.mp (show (p:ℤ).natAbs∣x.natAbs by simpa using px)
    obtain ⟨b,yb⟩ := Int.natAbs_dvd_natAbs.mp (show (q:ℤ).natAbs∣y.natAbs by simpa using qy)
    have nz : ((p*q:ℕ):ℤ)≠0 := by exact_mod_cast Nat.mul_ne_zero hp.ne_zero hq.ne_zero
    have ab : a*b=s := mul_left_cancel₀ nz (by rw [←prod,xa,yb,Nat.cast_mul]; ring)
    have m : a.natAbs*b.natAbs=2^i := by rw [←Int.natAbs_mul,ab,mag]
    obtain ⟨u,_,au⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show a.natAbs∣2^i from ⟨_,m.symm⟩)
    obtain ⟨v,_,bv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show b.natAbs∣2^i from ⟨_,m.symm.trans (Nat.mul_comm ..)⟩)
    exact ⟨u,v,a,b,Nat.pow_right_injective (by decide : 2≤2) (by change 2^(u+v)=2^i; rwa [pow_add,←au,←bv]),
      au,bv,ab,xa,yb⟩
  rcases pd with px|py <;> rcases qd with qx|qy
  · exact False.elim (nx (cop.mul_dvd_of_dvd_of_dvd px qx))
  · obtain ⟨u,v,a,b,i,au,bv,ab,both⟩ := orient prod px qy
    exact ⟨u,v,a,b,i,au,bv,ab,Or.inl both⟩
  · obtain ⟨u,v,a,b,i,au,bv,ab,both⟩ := orient ((mul_comm y x).trans prod) py qx
    exact ⟨u,v,a,b,i,au,bv,ab,Or.inr both⟩
  · exact False.elim (ny (cop.mul_dvd_of_dvd_of_dvd py qy))

/-- The two shifted roots are exactly one signed dyadic multiple of each
prime, in some order. Their exponent sum is the observed digit position. -/
theorem root_split {p q i : ℕ} (hp : p.Prime) (hq : q.Prime) (large : 5≤p) (lt : p<q)
    (f g : ℕ→Bool) (apart : ∀ x∈target (p*q), f x.1=true → g x.1=false)
    {s t x y : ℤ} (hs : s=selected f (p*q)) (ht : t=selected g (p*q)) (sbit : s.natAbs=2^i)
    (tn : t≠0) (sum : x+y=(p*q:ℕ)+s-t) (prod : x*y=(p*q:ℕ)*s) :
    ∃ (u v : ℕ) (a b : ℤ), u+v=i ∧ a.natAbs=2^u ∧ b.natAbs=2^v ∧ a*b=s ∧
      ((x=p*a ∧ y=q*b) ∨ (y=p*a ∧ x=q*b)) := by
  have sn : s≠0 := by rintro rfl; exact (Nat.two_pow_pos i).ne' sbit.symm
  exact split_abs hp hq lt sbit prod
    (no_whole hp hq large lt f g apart hs ht sn tn sum prod)
    (no_whole hp hq large lt f g apart hs ht sn tn ((add_comm y x).trans sum) ((mul_comm ..).trans prod))

/-- Exact test using supplied factors to price or classify singleton
witnesses. The residual is the signed scaled-factor sum minus twice s. -/
theorem square_iff {p q i : ℕ} (hp : p.Prime) (hq : q.Prime) (large : 5≤p) (lt : p<q)
    (f g : ℕ→Bool) (apart : ∀ x∈target (p*q), f x.1=true → g x.1=false)
    {s t : ℤ} (hs : s=selected f (p*q)) (ht : t=selected g (p*q))
    (sbit : s.natAbs=2^i) (tn : t≠0) :
    (∃ w : ℤ, discriminant (p*q:ℕ) s t=w^2) ↔
      ∃ (u v : ℕ) (a b : ℤ), u+v=i ∧ a.natAbs=2^u ∧ b.natAbs=2^v ∧ a*b=s ∧
        (p*q:ℕ)+s-t=p*a+q*b := by
  constructor
  · rintro ⟨w,hw⟩
    have sq : (Int.sqrt (discriminant (p*q:ℕ) s t))^2=discriminant (p*q:ℕ) s t := by
      rw [hw,show w^2=w*w by ring,Int.sqrt_eq,Int.natCast_natAbs,sq_abs,sq]
    let x := high (p*q:ℕ) s t+s
    let y := low (p*q:ℕ) s t+s
    have sum : x+y=(p*q:ℕ)+s-t := by dsimp [x,y]; linear_combination square_sum sq
    obtain ⟨u,v,a,b,uv,au,bv,ab,xy⟩ := root_split hp hq large lt f g apart hs ht sbit tn sum
      (square_shifted_product sq)
    refine ⟨u,v,a,b,uv,au,bv,ab,?_⟩
    rcases xy with ⟨eqX,eqY⟩|⟨eqY,eqX⟩ <;> rw [eqX,eqY] at sum <;> linarith
  · rintro ⟨_,_,a,b,_,_,_,ab,z⟩
    refine ⟨p*a-q*b,?_⟩
    have eq : discriminant (p*q:ℕ) s t=((p*q:ℕ)+s-t)^2-4*(p*q:ℕ)*s := by
      unfold discriminant; ring
    rw [eq,z,←ab,Nat.cast_mul]
    ring

/-- In particular, changing the sign of the units digit switches between
the factor sum and the factor gap. -/
theorem units {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (large : 5≤p) (lt : p<q)
    (f g : ℕ→Bool) (apart : ∀ x∈target (p*q), f x.1=true → g x.1=false)
    {s t : ℤ} (hs : s=selected f (p*q)) (ht : t=selected g (p*q))
    (unit : s.natAbs=1) (tn : t≠0) (hit : ∃ w : ℤ, discriminant (p*q:ℕ) s t=w^2) :
    (s=1 ∧ |(p*q:ℕ)+s-t|=(p:ℤ)+q) ∨ (s= -1 ∧ |(p*q:ℕ)+s-t|=(q:ℤ)-p) := by
  obtain ⟨u,v,a,b,uv,au,bv,ab,total⟩ := (square_iff hp hq large lt f g apart hs ht
    (i:=0) (by simpa using unit) tn).mp hit
  obtain rfl : u=0 := by omega
  obtain rfl : v=0 := by omega
  have aOne : a=1 ∨ a= -1 := by omega
  have bOne : b=1 ∨ b= -1 := by omega
  have pq : (p:ℤ)≤q := by exact_mod_cast lt.le
  rw [total]
  rcases aOne with rfl|rfl <;> rcases bOne with rfl|rfl <;> norm_num at ab <;>
    rw [←ab] <;> norm_num <;> first | omega | (rw [abs_of_nonneg (by linarith)]; ring) |
      (rw [abs_of_nonpos (by linarith)]; ring)

/-- The remaining signed digits in their original increasing order. -/
noncomputable def residual (n : ℕ) (f g : ℕ→Bool) : List Digit :=
  (target n).filter (fun x => !(f x.1 || g x.1))

private theorem partition (xs : List Digit) (f g : ℕ→Bool)
    (apart : ∀ a∈xs,f a.1=true → g a.1=false) :
    value (xs.filter (fun x => !(f x.1 || g x.1)))=
      value xs-value (xs.filter (fun x => f x.1))-value (xs.filter (fun x => g x.1)) := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    have prev := ih (fun a ha => apart a (List.mem_cons_of_mem _ ha))
    have dis := apart x List.mem_cons_self
    cases a : f x.1 <;> cases b : g x.1 <;>
      simp [a,b,List.filter_cons,value] at dis prev ⊢ <;> omega

theorem residual_value {n : ℕ} (f g : ℕ→Bool)
    (apart : ∀ a∈target n,f a.1=true → g a.1=false) :
    value (residual n f g) = (n:ℤ)-selected f n-selected g n := by
  simpa only [residual,selected,(target_spec n).1] using partition (target n) f g apart

open private PrimeFactors.SignedBandSquareSaturation.abs_value from PrimeFactors.SignedBandSquareSaturation

private theorem top_bound {xs : List Digit} {d : Digit}
    (ordered : (xs++[d]).Pairwise (fun i j => i.1+2≤j.1)) :
    2*(2:ℤ)^d.1<3*|value (xs++[d])| ∧ 3*|value (xs++[d])|<4*(2:ℤ)^d.1 := by
  obtain ⟨prior,_,below⟩ := List.pairwise_append.mp ordered
  have lower := SignedBandSquareSaturation.lower_mass xs d.1 prior (fun i hi => below i hi d (by simp))
  have av := PrimeFactors.SignedBandSquareSaturation.abs_value xs
  have digit : |term d|=(2:ℤ)^d.1 := by cases b : d.2 <;> simp [term,sign,b]
  rw [show value (xs++[d])=value xs+term d by simp [value]]
  have tri := abs_add_le (value xs) (term d)
  have rev := abs_sub (value xs+term d) (value xs)
  rw [add_sub_cancel_left] at rev
  rw [digit] at tri rev
  constructor <;> linarith

private theorem all_through {xs : List Digit} {d : Digit}
    (ordered : (xs++[d]).Pairwise (fun i j => i.1+2≤j.1)) :
    ∀ x∈xs++[d], x.1≤d.1 := by
  intro x hx
  rcases List.mem_append.mp hx with prev|last
  · have := (List.pairwise_append.mp ordered).2.2 x prev d (by simp)
    omega
  · obtain rfl := List.mem_singleton.mp last
    exact le_rfl

/-- At the positive units digit, the residual ends at height h or h+1.
At the negative units digit, every exponent in it lies below h. The case
of an empty residual is included in the second conclusion. -/
theorem unit_height {p q h : ℕ} (hp : p.Prime) (hq : q.Prime) (large : 5≤p)
    (lt : p<q) (width : 4≤h) (lo : 2^(h-1)≤p) (hi : q<2^h)
    (f g : ℕ→Bool) (apart : ∀ a∈target (p*q), f a.1=true → g a.1=false)
    {s t : ℤ} (hs : s=selected f (p*q)) (ht : t=selected g (p*q))
    (unit : s.natAbs=1) (tn : t≠0) (hit : ∃ w : ℤ, discriminant (p*q:ℕ) s t=w^2) :
    (s=1 ∧ ∃ xs d, residual (p*q) f g=xs++[d] ∧ (d.1=h ∨ d.1=h+1)) ∨
    (s= -1 ∧ ∀ d∈residual (p*q) f g, d.1<h) := by
  let word := residual (p*q) f g
  have ordered : word.Pairwise (fun i j => i.1+2≤j.1) := (target_spec (p*q)).2.2.1.filter _
  have re : value word=(p*q:ℕ)-s-t := by simpa only [word,←hs,←ht] using residual_value f g apart
  have sumEq : (p*q:ℕ)+s-t=value word+2*s := by rw [re]; ring
  have top : (2:ℤ)^h=(2:ℤ)^(h-1)*2 := by
    conv_lhs => rw [show h=h-1+1 by omega,pow_succ]
  have B : (16:ℤ)≤2^h := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) width
  have L : (2:ℤ)^(h-1)≤p := by exact_mod_cast lo
  have H : (q:ℤ)<(2:ℤ)^h := by exact_mod_cast hi
  have pq : (p:ℤ)<q := by exact_mod_cast lt
  rcases units hp hq large lt f g apart hs ht unit tn hit with ⟨s1,z⟩|⟨s1,z⟩ <;>
    rw [sumEq,s1] at z
  · left; refine ⟨s1,?_⟩
    change ∃ xs d, word=xs++[d] ∧ (d.1=h ∨ d.1=h+1)
    rcases word.eq_nil_or_concat' with nil|⟨xs,d,wd⟩
    · simp [nil,value] at z
      linarith
    have bounds := top_bound (wd ▸ ordered)
    rw [←wd] at bounds
    have above := abs_add_le (value word) (2:ℤ)
    have below := abs_sub (value word+2) (2:ℤ)
    rw [add_sub_cancel_right] at below
    norm_num at above below z
    refine ⟨xs,d,wd,?_⟩
    by_cases small : d.1<h
    · have power := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show d.1+1≤h by omega)
      rw [pow_succ] at power
      linarith
    by_cases big : h+2≤d.1
    · have power := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) big
      rw [pow_add] at power
      linarith
    omega
  · right; refine ⟨s1,?_⟩
    change ∀ x∈word, x.1<h
    intro x hx
    rcases word.eq_nil_or_concat' with nil|⟨xs,d,wd⟩
    · simp [nil] at hx
    have bounds := top_bound (wd ▸ ordered)
    rw [←wd] at bounds
    have below := abs_add_le (value word-2) (2:ℤ)
    rw [sub_add_cancel] at below
    norm_num at z below
    rw [←sub_eq_add_neg] at z
    have cap : d.1<h := by
      apply lt_of_not_ge
      intro big
      have power := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) big
      linarith
    exact (all_through (wd ▸ ordered) x (wd ▸ hx)).trans_lt cap

/-- Two closed numerical tests before the integer square root. They use
only the input and the residual group once the balance q<2p is known. -/
theorem unit_interval {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (large : 5≤p)
    (lt : p<q) (balance : q<2*p) (f g : ℕ→Bool)
    (apart : ∀ a∈target (p*q), f a.1=true → g a.1=false) {s t : ℤ}
    (hs : s=selected f (p*q)) (ht : t=selected g (p*q)) (unit : s.natAbs=1)
    (tn : t≠0) (hit : ∃ w : ℤ, discriminant (p*q:ℕ) s t=w^2) :
    let z := (p*q:ℕ)+s-t
    (s=1 ∧ 4*(p*q:ℕ)≤z^2 ∧ 2*z^2<9*(p*q:ℕ)) ∨ (s= -1 ∧ 2*z^2<(p*q:ℕ)) := by
  dsimp only
  have bal : (q:ℤ)<2*p := by exact_mod_cast balance
  have less : (p:ℤ)<q := by exact_mod_cast lt
  have pos : 0<(p:ℤ) := by exact_mod_cast hp.pos
  have positive : 0<(2*(p:ℤ)-q)*(2*(q:ℤ)-p) := mul_pos (by linarith) (by linarith)
  rcases units hp hq large lt f g apart hs ht unit tn hit with ⟨s1,z⟩|⟨s1,z⟩ <;>
    have sq := congrArg (fun x : ℤ => x^2) z <;> simp only [sq_abs] at sq <;> push_cast at sq ⊢
  · left; exact ⟨s1,by nlinarith [sq_nonneg ((q:ℤ)-p)],by nlinarith⟩
  · right; exact ⟨s1,by nlinarith⟩

private theorem filter_one {xs : List Digit} {d : Digit}
    (ordered : xs.Pairwise (fun i j => i.1+2≤j.1)) (hd : d∈xs) :
    xs.filter (fun y=>y.1==d.1)=[d] := by
  induction xs with
  | nil => simp at hd
  | cons x xs ih =>
    obtain ⟨after,ordered⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp hd with dx|live
    · subst x
      have off : xs.filter (fun y=>y.1==d.1)=[] := List.filter_eq_nil_iff.mpr (by
        intro y hy
        have := after y hy
        simp only [beq_iff_eq]
        omega)
      simp [List.filter_cons,off]
    · have ne : x.1≠d.1 := by have := after d live; omega
      simp [List.filter_cons,ne,ih ordered live]

/-- Selecting a single occupied position from the actual public word gives
the stated signed digit. -/
theorem singleton {n : ℕ} {d : Digit} (live : d∈target n) :
    selected (fun k => k==d.1) n=term d := by
  simp [selected,filter_one (target_spec n).2.2.1 live,value]

/-- The factor-label criterion instantiated directly on one observed
public digit. Only the companion-mask test uses the other digits. -/
theorem public_square_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (large : 5≤p)
    (lt : p<q) {d : Digit} (live : d∈target (p*q)) (g : ℕ→Bool)
    (disjoint : g d.1=false) (nonzero : selected g (p*q)≠0) :
    (∃ w : ℤ, discriminant (p*q:ℕ) (term d) (selected g (p*q))=w^2) ↔
      ∃ (u v : ℕ) (a b : ℤ), u+v=d.1 ∧ a.natAbs=2^u ∧ b.natAbs=2^v ∧
        a*b=term d ∧ (p*q:ℕ)+term d-selected g (p*q)=p*a+q*b := by
  apply square_iff hp hq large lt (fun k => k==d.1) g _ (singleton live).symm rfl _ nonzero
  · intro x _ eq
    simpa only [beq_iff_eq.mp eq] using disjoint
  · cases b : d.2 <;> simp [term,sign,b,Int.natAbs_pow]

open private PrimeFactors.SignedMaskRunCount.apart_members from PrimeFactors.SignedMaskRunCount

/-- Only one of the two allowed positive-unit top positions can occur. -/
theorem top_unique {n h : ℕ} {a b : Digit} (ha : a∈target n) (hb : b∈target n)
    (pa : a.1=h ∨ a.1=h+1) (pb : b.1=h ∨ b.1=h+1) : a.1=b.1 := by
  have ab := PrimeFactors.SignedMaskRunCount.apart_members (target_spec n).2.2.1 ha hb
  have ba := PrimeFactors.SignedMaskRunCount.apart_members (target_spec n).2.2.1 hb ha
  omega

/-- Positions available for free choices after forcing the units digit and
the optional top residual digit. -/
noncomputable def lowPositions (n h : ℕ) : Finset ℕ :=
  ((target n).map Prod.fst).toFinset.filter (fun k => 2≤k ∧ k<h)

private theorem mem_low {i n h : ℕ} (a : i∈lowPositions n h) :
    (∃ d ∈ target n, d.1 = i) ∧ (2 ≤ i) ∧ (i < h) := by
  simpa only [lowPositions,Finset.mem_filter,List.mem_toFinset,List.mem_map] using a

/-- Once a unit power has been assigned its own group, no remaining
exponent can be at zero or one. -/
theorem residual_lower {n : ℕ} {f g : ℕ→Bool} {b : Bool} (live : (0,b)∈target n)
    (taken : f 0=true) {d : Digit} (hd : d∈residual n f g) : 2≤d.1 := by
  obtain ⟨there,free⟩ := List.mem_filter.mp hd
  have one := PrimeFactors.SignedMaskRunCount.apart_members (target_spec n).2.2.1 live there
  change d.1≠0+1 at one
  have zero : d.1≠0 := by
    intro eq
    simp [eq,taken] at free
  omega

/-- Dividing occupied positions by two is injective by nonadjacency. -/
theorem low_count (n h : ℕ) : (lowPositions n h).card≤(h-1)/2 := by
  classical
  have inj : Set.InjOn (fun i : ℕ => i/2) (lowPositions n h) := by
    intro i hi j hj eq
    obtain ⟨⟨a,ha,ae⟩,_⟩ := mem_low hi
    obtain ⟨b,hb,be⟩ := (mem_low hj).1
    have ab := PrimeFactors.SignedMaskRunCount.apart_members (target_spec n).2.2.1 ha hb
    have ba := PrimeFactors.SignedMaskRunCount.apart_members (target_spec n).2.2.1 hb ha
    change i/2=j/2 at eq
    omega
  have sub : (lowPositions n h).image (fun i=>i/2) ⊆ Finset.Icc 1 ((h-1)/2) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨_,small,big⟩ := mem_low hi
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  calc (lowPositions n h).card = _ := (Finset.card_image_of_injOn inj).symm
       _ ≤ _ := Finset.card_le_card sub
       _ = _ := by simp

/-- At most 2^511 subsets of the free low positions on the 1024-bit
factor-width model. This measures a search space, independently of hits. -/
theorem full_width_subsets (n : ℕ) : (lowPositions n 1024).powerset.card≤2^511 := by
  rw [Finset.card_powerset]
  exact Nat.pow_le_pow_right (by decide) (low_count n 1024)

/-- The mask records occupied exponents of a signed word; all signs come
from the input. -/
noncomputable def positions (xs : List Digit) : Finset ℕ := (xs.map Prod.fst).toFinset

private theorem mem_positions {i : ℕ} {xs : List Digit} :
    i∈positions xs ↔ ∃ d ∈ xs, d.1=i := by simp only [positions,List.mem_toFinset,List.mem_map]

private noncomputable def topPositions (n h : ℕ) : Finset ℕ :=
  (positions (target n)).filter (fun k => k=h ∨ k=h+1)

/-- Product-only residual masks. Positive sign forces the available top
position; negative sign excludes both top positions. -/
noncomputable def menu (n h : ℕ) (s : ℤ) : Finset (Finset ℕ) :=
  if s=1 then
    if (topPositions n h).Nonempty then
      (lowPositions n h).powerset.image (fun a => a ∪ topPositions n h)
    else ∅
  else (lowPositions n h).powerset

theorem menu_count (n h : ℕ) (s : ℤ) : (menu n h s).card≤2^((h-1)/2) := by
  classical
  have bound : (lowPositions n h).powerset.card≤2^((h-1)/2) := by
    rw [Finset.card_powerset]
    exact Nat.pow_le_pow_right (by decide) (low_count n h)
  unfold menu
  split_ifs <;> first | exact Finset.card_image_le.trans bound | exact bound | simp

/-- All hits from a public units digit occur in the bounded menu; the
companion and residual can have any size. -/
theorem menu_covers {p q h : ℕ} (hp : p.Prime) (hq : q.Prime) (large : 5≤p)
    (lt : p<q) (width : 4≤h) (lo : 2^(h-1)≤p) (hi : q<2^h)
    (f g : ℕ→Bool) (apart : ∀ a∈target (p*q), f a.1=true → g a.1=false)
    {b : Bool} (live : (0,b)∈target (p*q)) (taken : f 0=true) {s t : ℤ}
    (hs : s=selected f (p*q)) (ht : t=selected g (p*q))
    (unit : s.natAbs=1) (tn : t≠0) (hit : ∃ w : ℤ, discriminant (p*q:ℕ) s t=w^2) :
    positions (residual (p*q) f g) ∈ menu (p*q) h s := by
  classical
  let R := residual (p*q) f g
  have ground {d : Digit} (hd : d∈R) : d∈target (p*q) := (List.mem_filter.mp hd).1
  have low {d : Digit} (hd : d∈R) (below : d.1<h) : d.1∈lowPositions (p*q) h := by
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,ground hd,rfl⟩),
      residual_lower live taken hd,below⟩
  rcases unit_height hp hq large lt width lo hi f g apart hs ht unit tn hit with
    ⟨rfl,xs,d,wd,top⟩|⟨rfl,below⟩
  · have last : d∈R := by change d∈residual _ _ _; simp [wd]
    have topd : d.1∈topPositions (p*q) h := Finset.mem_filter.mpr ⟨mem_positions.mpr ⟨d,ground last,rfl⟩,top⟩
    rw [menu,if_pos rfl,if_pos ⟨_,topd⟩]
    refine Finset.mem_image.mpr ⟨(positions R).filter (· < h),Finset.mem_powerset.mpr ?_,?_⟩
    · intro k hk
      obtain ⟨hk,below⟩ := Finset.mem_filter.mp hk
      obtain ⟨x,xt,xe⟩ := mem_positions.mp hk
      exact xe ▸ low xt (xe ▸ below)
    · ext k
      constructor
      · intro hk
        rcases Finset.mem_union.mp hk with l|u
        · exact (Finset.mem_filter.mp l).1
        · obtain ⟨mem,place⟩ := Finset.mem_filter.mp u
          obtain ⟨y,hy,rfl⟩ := mem_positions.mp mem
          have eq := top_unique (ground last) hy top place
          exact mem_positions.mpr ⟨d,last,eq⟩
      · intro hk
        obtain ⟨x,hx,rfl⟩ := mem_positions.mp hk
        by_cases small : x.1<h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_positions.mpr ⟨x,hx,rfl⟩,small⟩)
        · have ord := (target_spec (p*q)).2.2.1.filter (fun a => !(f a.1 || g a.1))
          change R.Pairwise _ at ord
          have wm : R=xs++[d] := wd
          have upper := all_through (wm ▸ ord) x (wm ▸ hx)
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨mem_positions.mpr ⟨x,ground hx,rfl⟩,by omega⟩)
  · rw [menu,if_neg (by decide)]
    apply Finset.mem_powerset.mpr
    intro k hk
    obtain ⟨d,hd,rfl⟩ := mem_positions.mp hk
    exact low hd (below d hd)

end PrimeFactors.SignedBandSingleton
