import PrimeFactors.OddPrefixDivisorObstruction
import PrimeFactors.ResidueCount
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! # Counting off-diagonal constant rows across all public products -/

namespace PrimeFactors.OddPrefixFlatPopulation

open Finset OddPrefixShiftKernel
open scoped Classical
open private PrimeFactors.ThirdGridFlatProfiles.step from PrimeFactors.ThirdGridFlatProfiles

/-- Equality of the raw modular columns through site K, including zero. -/
def Match (d K a b : ℕ) :=
  ∀ j≤K, (j*a%d)%2=(j*b%d)%2

private theorem floor_data {d K a b : ℕ} (odd : Odd d) (ad : a<d) (bd : b<d)
    (kp : 0<K) (same : Match d K a b) :
    a%2=b%2 ∧ ∀j≤K, j*a/d=j*b/d := by
  have ab : a%2=b%2 := by simpa [Nat.mod_eq_of_lt ad,Nat.mod_eq_of_lt bd] using same 1 kp
  refine ⟨ab,?_⟩
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have prev:=ih (by omega)
    have decomp (x : ℕ) : ((j+1)*x%d)%2+((j+1)*x/d)%2 ≡ (j+1)*x [MOD 2] := by
      have e:=congrArg (·%2) (Nat.mod_add_div ((j+1)*x) d)
      change (((j+1)*x%d)%2+((j+1)*x/d)%2)%2=((j+1)*x)%2
      dsimp only at e
      rw [Nat.add_mod,Nat.mul_mod d _ 2,Nat.odd_iff.mp odd,one_mul,Nat.mod_mod] at e
      exact e
    have left:=decomp a
    have right:=decomp b
    have abj:=(Nat.ModEq.mul_left (j+1) (show a≡b [MOD 2] from ab))
    have reduced : ((j+1)*a/d)%2=((j+1)*b/d)%2:=by
      have eq:=left.trans (abj.trans right.symm)
      rw [same _ hj] at eq
      simpa [Nat.ModEq] using Nat.ModEq.add_left_cancel' _ eq
    have sa:=PrimeFactors.ThirdGridFlatProfiles.step ad j
    have sb:=PrimeFactors.ThirdGridFlatProfiles.step bd j
    omega

/-- A circular Dirichlet approximation gives an error strictly smaller than H,
including when the width is divided with downward rounding. -/
private theorem short {d H : ℕ} (hp : 0<H) (hd : H≤d) (c : ℕ) :
    ∃ (j : ℕ) (m : ℤ), 0<j ∧ j≤d/H ∧ |(j:ℤ)*c-m*d|<H := by
  have dp : 0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  set K:=d/H
  have kp : 0<K:=Nat.div_pos hd hp
  obtain ⟨j,jp,jk,err⟩:=Real.exists_nat_abs_mul_sub_round_le ((c:ℝ)/d) kp
  let m:=round ((j:ℝ)*((c:ℝ)/d))
  have eq : |(j:ℝ)*c-(m:ℝ)*d|=|(j:ℝ)*((c:ℝ)/d)-m| * d:=by
    calc
      _ = |((j:ℝ)*((c:ℝ)/d)-m)*d| := by congr 1; field_simp; ring
      _ = _ := by rw [abs_mul,abs_of_pos dp]
  have room : (d:ℝ)<(H:ℝ)*(K+1):=by
    exact_mod_cast (show d<H*(K+1) by dsimp [K]; exact Nat.lt_mul_div_succ _ hp)
  have bound : |(j:ℝ)*c-(m:ℝ)*d|<(H:ℝ) := calc
    _ ≤ 1/((K:ℝ)+1)*d := by rw [eq]; exact mul_le_mul_of_nonneg_right err dp.le
    _ < _ := by
      rw [one_div,inv_mul_eq_div]
      exact (div_lt_iff₀ (by positivity)).mpr room
  exact ⟨j,m,jp,jk,by exact_mod_cast bound⟩

/-- A distinct sorted constant row has a short modular description. Its center
c and half-gap h satisfy |jc−md|>jh, with the left side less than H. -/
theorem descriptor {d H a b : ℕ} [prime : Fact d.Prime] (odd : Odd d)
    (hp : 2≤H) (wide : 2*H<d) (ap : 0<a) (less : a<b) (bd : b<d)
    (same : Match d (d/H) a b) :
    ∃ c h j : ℕ, ∃ t : ℤ, 0<h ∧ a+h=c ∧ c+h=b ∧ 0<j ∧
      j*h<t.natAbs ∧ t.natAbs<H ∧ (j:ZMod d)*c=(t:ZMod d) := by
  have dpos:=prime.out.pos
  have hd : H≤d:=by omega
  have kp:=Nat.div_pos hd (show 0<H by omega)
  obtain ⟨parity,floors⟩:=floor_data odd (less.trans bd) bd kp same
  let h:=(b-a)/2
  let c:=a+h
  have ah : a+h=c := rfl
  have bh : c+h=b := by dsimp [c,h]; omega
  have gap : 0<h:=by dsimp [h]; omega
  obtain ⟨j,m,jp,jk,close⟩:=short (by omega : 0<H) hd c
  let t:ℤ:=(j:ℤ)*c-m*d
  have upper : t.natAbs<H := by
    exact_mod_cast (by simpa only [t,Int.natCast_natAbs] using close : (t.natAbs:ℤ)<H)
  have jd : j<d:=lt_of_le_of_lt jk (Nat.div_lt_self dpos (by omega))
  have rem : j*a%d≠0:=by
    intro eq
    rcases prime.out.dvd_mul.mp (Nat.dvd_of_mod_eq_zero eq) with h|h
    · exact Nat.not_dvd_of_pos_of_lt jp jd h
    · exact Nat.not_dvd_of_pos_of_lt ap (less.trans bd) h
  have lower : (j*a/d)*d<j*a:=by
    have eq:=Nat.mod_add_div (j*a) d
    rw [Nat.mul_comm d] at eq
    omega
  have upperFloor : j*b<(j*a/d+1)*d:=by
    rw [floors j jk]
    simpa only [Nat.mul_comm d] using Nat.lt_mul_div_succ (j*b) dpos
  have away : j*h<t.natAbs:=by
    by_contra! small
    have hn : t.natAbs≤j*h:=by omega
    have hz : |t|≤(j:ℤ)*h:=by
      rw [←Int.natCast_natAbs]
      exact_mod_cast hn
    obtain ⟨l,u⟩:=abs_le.mp hz
    dsimp only [t] at l u
    have ac : (c:ℤ)=a+h:=by exact_mod_cast ah.symm
    have bc : (b:ℤ)=c+h:=by exact_mod_cast bh.symm
    have l' : ((j*a/d:ℕ):ℤ)*d<(j:ℤ)*a:=by exact_mod_cast lower
    have u' : (j:ℤ)*b<(((j*a/d:ℕ):ℤ)+1)*d:=by exact_mod_cast upperFloor
    have x : ((j*a/d:ℕ):ℤ)*d<m*d := by
      rw [ac,mul_add] at u; linarith
    have y : m*d<(((j*a/d:ℕ):ℤ)+1)*d := by
      rw [bc,mul_add] at u'; linarith
    have dz : (0:ℤ)<d:=by exact_mod_cast dpos
    have := lt_of_mul_lt_mul_right x (by positivity)
    have := lt_of_mul_lt_mul_right y (by positivity)
    omega
  refine ⟨c,h,j,t,gap,ah,bh,jp,away,upper,?_⟩
  simp [t]

/-- Sorted, distinct positive factor residues whose normalized column sum is zero.
All public products are counted together. -/
noncomputable def sorted (d H : ℕ) : Finset (ℕ×ℕ) :=
  ((Icc 1 (d-1)) ×ˢ (Icc 1 (d-1))).filter fun z =>
    z.1<z.2 ∧ Match d (d/H) z.1 z.2

private noncomputable def decode (d : ℕ) [Fact d.Prime] (j h : ℕ) (t : ℤ) : ℕ×ℕ :=
  let center:ZMod d:=(t:ZMod d)/(j:ZMod d)
  ((center-h).val,(center+h).val)

private noncomputable def menu (d : ℕ) [Fact d.Prime] (H : ℕ) : Finset (ℕ×ℕ) :=
  (Icc 1 (H-2)).biUnion fun j =>
    (Icc 1 ((H-2)/j)).biUnion fun h =>
      (Icc (j*h+1) (H-1)).biUnion fun s =>
        {decode d j h s,decode d j h (-(s:ℤ))}

/-- Twice this bound counts both coordinate orders. -/
noncomputable def bound (H : ℕ) : ℕ :=
  2*∑j∈Icc 1 (H-2), ∑h∈Icc 1 ((H-2)/j), (H-1-j*h)

private theorem subset_menu {d H : ℕ} [prime : Fact d.Prime] (odd : Odd d)
    (hp : 2≤H) (wide : 2*H<d) : sorted d H⊆menu d H := by
  rintro ⟨a,b⟩ hr
  obtain ⟨box,less,same⟩:=mem_filter.mp hr
  obtain ⟨ha,hb⟩:=mem_product.mp box
  obtain ⟨ap,ad⟩:=mem_Icc.mp ha
  obtain ⟨bp,bd⟩:=mem_Icc.mp hb
  obtain ⟨c,h,j,t,gap,ac,bc,jp,far,near,eq⟩:=descriptor odd hp wide ap less (by omega) same
  have cap : j*h≤H-2:=by omega
  have jcap : j≤H-2:=by
    have := Nat.mul_le_mul_left j gap
    simpa using this.trans cap
  have jd : j<d:=by omega
  have nonzero : (j:ZMod d)≠0:=by
    exact fun z=>Nat.not_dvd_of_pos_of_lt jp jd ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp z)
  have center : (t:ZMod d)/(j:ZMod d)=c :=
    (div_eq_iff nonzero).mpr (by rw [←eq,mul_comm])
  have dec : decode d j h t=(a,b) := by
    have ac' : (a:ZMod d)+h=c:=by rw [←Nat.cast_add,ac]
    have bc' : (c:ZMod d)+h=b:=by rw [←Nat.cast_add,bc]
    have left : (c:ZMod d)-h=a:=by rw [←ac',add_sub_cancel_right]
    rw [decode,center,left,bc',ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : a<d),
      Nat.mod_eq_of_lt (by omega : b<d)]
  refine mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨jp,jcap⟩,mem_biUnion.mpr ⟨h,mem_Icc.mpr
    ⟨gap,(Nat.le_div_iff_mul_le jp).mpr ((mul_comm h j) ▸ cap)⟩,mem_biUnion.mpr
    ⟨t.natAbs,mem_Icc.mpr ⟨far,by omega⟩,?_⟩⟩⟩
  rcases le_or_gt 0 t with nonneg|neg
  · exact mem_insert.mpr (Or.inl (by rw [Int.natCast_natAbs,abs_of_nonneg nonneg,dec]))
  · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by rw [Int.natCast_natAbs,abs_of_neg neg,neg_neg,dec])))

/-- Uniform across *all* public product residues; diagonal rows were removed
before counting. The cost depends on H alone. -/
theorem population {d H : ℕ} [Fact d.Prime] (odd : Odd d) (hp : 2≤H) (wide : 2*H<d) :
    (sorted d H).card≤bound H := by
  refine (card_le_card (subset_menu odd hp wide)).trans ?_
  unfold menu bound
  simp only [Finset.mul_sum]
  apply card_biUnion_le.trans
  refine sum_le_sum fun j _=>card_biUnion_le.trans (sum_le_sum fun h _=>?_ )
  calc
    _ ≤ ∑ _s∈Icc (j*h+1) (H-1), 2 := card_biUnion_le.trans (sum_le_sum fun _ _=>card_le_two)
    _ = _ := by simp [Nat.card_Icc]; omega

/-- All distinct ordered rows with zero column sum, across every product. -/
noncomputable def offDiagonal (d H : ℕ) : Finset (ℕ×ℕ) :=
  sorted d H ∪ (sorted d H).image Prod.swap

theorem ordered_population {d H : ℕ} [Fact d.Prime] (odd : Odd d) (hp : 2≤H) (wide : 2*H<d) :
    (offDiagonal d H).card≤2*bound H := by
  have cap:=population odd hp wide
  have image:=card_image_le (s:=sorted d H) (f:=Prod.swap)
  exact (card_union_le ..).trans (by omega)

/-- At the rounded-down third there are two possible sorted off-diagonal rows. -/
theorem third {d : ℕ} [prime : Fact d.Prime] (odd : Odd d) (wide : 6<d) :
    sorted d 3={(1,3),(d-3,d-1)} := by
  have cap : (sorted d 3).card≤2:=by
    simpa only [show bound 3=2 by decide +kernel] using population (H:=3) odd (by decide) wide
  have first : Match d (d/3) 1 3:=by
    intro j jk
    have jsmall : j<d:=by omega
    have le : j*3≤d:=(Nat.mul_le_mul_right 3 jk).trans (Nat.div_mul_le_self ..)
    have strict : j*3<d:=by
      by_contra! h
      have eq : j*3=d:=by omega
      have hdvd : 3∣d:=⟨j,by omega⟩
      rcases (Nat.dvd_prime prime.out).mp hdvd with h|h <;> omega
    simp [Nat.mod_eq_of_lt jsmall,Nat.mod_eq_of_lt strict,Nat.mul_mod j 3 2]
  have low {x y : ℕ} (px : 0<x) (py : 0<y) (xd : x<d) (yd : y<d)
      (xy : x<y) (m : Match d (d/3) x y) : (x,y)∈sorted d 3 :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨px,by omega⟩,mem_Icc.mpr ⟨py,by omega⟩⟩,xy,m⟩
  have pos:=low (by omega : 0<1) (by omega : 0<3) (by omega) (by omega) (by omega) first
  have rev : Match d (d/3) (d-3) (d-1):=by
    intro j jk
    by_cases zero : j=0
    · simp [zero]
    have unit (a : ℕ) (ap : 0<a) (ad : a<d) :
        j*(d-a)%d=d-(j*a%d) := by
      have da : (d-a:ℕ)+a=d:=Nat.sub_add_cancel ad.le
      have nd : ¬d∣j*a:=fun h=>by
        rcases prime.out.dvd_mul.mp h with l|r
        · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) l
        · exact Nat.not_dvd_of_pos_of_lt ap ad r
      have nz : ((j*a:ℕ):ZMod d)≠0:=fun z=>nd ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp z)
      have neg : ((d-a:ℕ):ZMod d)=-(a:ZMod d):=by
        apply eq_neg_of_add_eq_zero_left
        rw [←Nat.cast_add,da,ZMod.natCast_self]
      have eq : ((j*(d-a):ℕ):ZMod d)= -((j*a:ℕ):ZMod d):=by simp [neg]
      haveI : NeZero ((j*a:ℕ):ZMod d):=⟨nz⟩
      simpa only [ZMod.val_natCast,ZMod.val_neg_of_ne_zero] using congrArg ZMod.val eq
    rw [unit 3 (by decide) (by omega),unit 1 (by decide) (by omega)]
    have h:=first j jk
    have ha:=Nat.mod_lt (j*3) prime.out.pos
    have hb:=Nat.mod_lt (j*1) prime.out.pos
    omega
  have neg:=low (by omega : 0<d-3) (by omega : 0<d-1) (by omega) (by omega) (by omega) rev
  have dis : (1,3) ≠ (d-3,d-1):=by intro eq; have := congrArg Prod.fst eq; simp only at this; omega
  apply (eq_of_subset_of_card_le (s:={(1,3),(d-3,d-1)}) (t:=sorted d 3) ?_ ?_).symm
  · simpa only [insert_subset_iff,singleton_subset_iff] using And.intro pos neg
  · simpa [dis] using cap

/-- For nonzero modular factors, the complete list of pairs whose individual
columns agree through the rounded-down third. -/
theorem match_third {d : ℕ} [prime : Fact d.Prime] (odd : Odd d) (wide : 6<d)
    {a b : ZMod d} (an : a≠0) (bn : b≠0) :
    Match d (d/3) a.val b.val ↔ a=b ∨
      (a=1 ∧ b=3) ∨ (a=3 ∧ b=1) ∨ (a= -1 ∧ b= -3) ∨ (a= -3 ∧ b= -1) := by
  have v1 : (1:ZMod d).val=1:=ZMod.val_one'' (by omega)
  have v3 : (3:ZMod d).val=3:=ZMod.val_ofNat_of_lt (by omega : 3<d)
  haveI : NeZero (3:ZMod d):=⟨fun z=>by rw [z,ZMod.val_zero] at v3; omega⟩
  have n1 : (-1:ZMod d).val=d-1:=by rw [ZMod.val_neg_of_ne_zero,v1]
  have n3 : (-3:ZMod d).val=d-3:=by rw [ZMod.val_neg_of_ne_zero,v3]
  have isSorted {x y : ZMod d} (xn : x≠0) (yn : y≠0) (lt : x.val<y.val)
      (m : Match d (d/3) x.val y.val) : (x.val,y.val)∈sorted d 3:=by
    have xp:=Nat.pos_of_ne_zero ((ZMod.val_eq_zero x).not.mpr xn)
    have yp:=Nat.pos_of_ne_zero ((ZMod.val_eq_zero y).not.mpr yn)
    have xd:=x.val_lt
    have yd:=y.val_lt
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨xp,by omega⟩,mem_Icc.mpr ⟨yp,by omega⟩⟩,lt,m⟩
  have classify {x y : ZMod d} (xn : x≠0) (yn : y≠0) (lt : x.val<y.val)
      (m : Match d (d/3) x.val y.val) : (x=1 ∧ y=3) ∨ (x= -3 ∧ y= -1):=by
    have yes:=isSorted xn yn lt m
    rw [third odd wide] at yes
    simp only [mem_insert,Prod.mk.injEq,mem_singleton] at yes
    rcases yes with h|h
    · exact Or.inl ⟨ZMod.val_injective d (h.1.trans v1.symm),ZMod.val_injective d (h.2.trans v3.symm)⟩
    · exact Or.inr ⟨ZMod.val_injective d (h.1.trans n3.symm),ZMod.val_injective d (h.2.trans n1.symm)⟩
  have swap {x y : ℕ} (h : Match d (d/3) x y) : Match d (d/3) y x := fun j jk=>(h j jk).symm
  constructor
  · intro m
    rcases lt_trichotomy a.val b.val with less|eq|more
    · rcases classify an bn less m with h|h <;> tauto
    · exact Or.inl (ZMod.val_injective d eq)
    · rcases classify bn an more (swap m) with h|h <;> tauto
  · have pos : (1,3)∈sorted d 3:=by rw [third odd wide]; simp
    have neg : (d-3,d-1)∈sorted d 3:=by rw [third odd wide]; simp
    have p : Match d (d/3) 1 3:=(mem_filter.mp pos).2.2
    have n : Match d (d/3) (d-3) (d-1):=(mem_filter.mp neg).2.2
    rintro (rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact fun _ _=>rfl
    · simpa only [v1,v3] using p
    · simpa only [v1,v3] using swap p
    · simpa only [n1,n3] using swap n
    · simpa only [n1,n3] using n

/-- Ordered first residues consistent with a fixed nonzero product and the
normalized all-zero word. The partner is prescribed by the product. -/
noncomputable def zeroFiber (d : ℕ) [Fact d.Prime] (r : ZMod d) : Finset (ZMod d) :=
  univ.filter fun a=>a≠0 ∧ Match d (d/3) a.val (r/a).val

noncomputable def roots (d : ℕ) [NeZero d] (r : ZMod d) : Finset (ZMod d) :=
  univ.filter fun a=>a^2=r

noncomputable def exceptional (d : ℕ) : Finset (ZMod d) := {1,3,-1,-3}

/-- Away from the one public product 3, only true diagonal rows occur. -/
theorem zeroFiber_eq {d : ℕ} [prime : Fact d.Prime] (odd : Odd d) (wide : 6<d)
    {r : ZMod d} (rn : r≠0) :
    zeroFiber d r=roots d r ∪ (if r=3 then exceptional d else ∅) := by
  have tn : (3:ZMod d)≠0:=by
    exact fun z=>Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega) ((ZMod.natCast_zmod_eq_zero_iff_dvd 3 d).mp z)
  ext a
  simp only [zeroFiber,roots,mem_union,mem_filter,mem_univ,true_and]
  by_cases az : a=0
  · subst a
    by_cases rr : r=3 <;> simp [rn,rn.symm,rr,exceptional,tn,tn.symm]
  rw [and_iff_right az]
  have bz:=div_ne_zero rn az
  rw [match_third odd wide az bz]
  have ratio {b : ZMod d} : r/a=b ↔ r=b*a:=div_eq_iff az
  have diag : a=r/a ↔ a^2=r:=by rw [eq_comm (a:=a),ratio,eq_comm (a:=r),pow_two]
  simp only [az,not_false_eq_true,true_and,diag,ratio]
  by_cases rr : r=3
  · subst r
    simp only [if_true,exceptional,mem_insert,mem_singleton]
    constructor
    · tauto
    · rintro (h|h|h|h|h)
      · tauto
      all_goals subst a; simp [tn]
  · simp only [if_neg rr,Finset.not_mem_empty,or_false]
    constructor
    · rintro (h|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩)
      · exact h
      all_goals exfalso; apply rr; simpa using h
    · exact Or.inl

/-- For a fixed nonzero product, the all-zero fiber has either zero or two
diagonal endings and precisely four extra endings in public class three. -/
theorem zeroFiber_card {d : ℕ} [prime : Fact d.Prime] (odd : Odd d) (wide : 6<d)
    {r : ZMod d} (rn : r≠0) :
    (zeroFiber d r).card=(if IsSquare r then 2 else 0)+(if r=3 then 4 else 0) := by
  have original : roots d r=squareRootsMod d r:=by
    ext x
    simp only [roots,squareRootsMod,mem_filter,mem_erase,mem_univ,and_true,true_and]
    exact ⟨fun h=>⟨fun z=>rn (by simpa [z] using h.symm),h⟩,And.right⟩
  have card : (roots d r).card=if IsSquare r then 2 else 0:=by
    rw [original]; split
    · exact card_squareRootsMod_of_square d (by omega) r rn ‹_›
    · exact card_squareRootsMod_of_nonsquare d r ‹_›
  rw [zeroFiber_eq odd wide rn]
  by_cases rr : r=3
  · rw [rr,if_pos rfl]
    have pos (i : ℕ) (ip : 0 < i) (id : i < d) : (i:ZMod d)≠0:=fun z=>
      Nat.not_dvd_of_pos_of_lt ip id ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp z)
    have two : (2:ZMod d)≠0:=pos 2 (by decide) (by omega)
    have six : (6:ZMod d)≠0:=pos 6 (by decide) (by omega)
    have v1:=ZMod.val_one'' (show d≠1 by omega)
    have v3 : (3:ZMod d).val=3:=ZMod.val_ofNat_of_lt (by omega : 3<d)
    haveI : NeZero (3:ZMod d):=⟨pos 3 (by decide) (by omega)⟩
    have n1 : (-1:ZMod d).val=d-1:=by rw [ZMod.val_neg_of_ne_zero,v1]
    have n3 : (-3:ZMod d).val=d-3:=by rw [ZMod.val_neg_of_ne_zero,v3]
    have no13 : (1:ZMod d)≠3 := fun e=>by have x:=congrArg ZMod.val e; rw [v1,v3] at x; omega
    have no1n1 : (1:ZMod d)≠ -1 := fun e=>by have x:=congrArg ZMod.val e; rw [v1,n1] at x; omega
    have no1n3 : (1:ZMod d)≠ -3 := fun e=>by have x:=congrArg ZMod.val e; rw [v1,n3] at x; omega
    have no3n1 : (3:ZMod d)≠ -1 := fun e=>by have x:=congrArg ZMod.val e; rw [v3,n1] at x; omega
    have no3n3 : (3:ZMod d)≠ -3 := fun e=>by have x:=congrArg ZMod.val e; rw [v3,n3] at x; omega
    have ec : (exceptional d).card=4:=by simp [exceptional,no13,no1n1,no1n3,no3n1,no3n3]
    have dis : Disjoint (roots d 3) (exceptional d):=by
      refine disjoint_left.mpr ?_
      intro x hx ex
      have square:=(mem_filter.mp hx).2
      simp only [exceptional,mem_insert,mem_singleton] at ex
      rcases ex with rfl|rfl|rfl|rfl
      · exact two (by linear_combination -square)
      · exact six (by linear_combination square)
      · exact two (by linear_combination -square)
      · exact six (by linear_combination square)
    simpa only [card_union_of_disjoint dis,ec,rr,if_pos rfl] using congrArg (·+4) card
  · simp [rr,card]

/-- At every explicitly nonzero site, an all-one sum of two columns says
precisely that their parity bits differ. -/
noncomputable def onesFiber (d : ℕ) [Fact d.Prime] (r : ZMod d) : Finset (ZMod d) :=
  univ.filter fun a=>a≠0 ∧ ∀j : ℕ, 0<j → j≤d/3 →
    (((j:ZMod d)*a).val)%2≠(((j:ZMod d)*(r/a)).val)%2

theorem onesFiber_eq {d : ℕ} [prime : Fact d.Prime] (odd : Odd d) (wide : 6<d)
    {r : ZMod d} (rn : r≠0) : onesFiber d r=zeroFiber d (-r) := by
  ext a
  simp only [onesFiber,zeroFiber,mem_filter,mem_univ,true_and]
  apply and_congr_right
  intro an
  have val (j : ℕ) (x : ZMod d) : (j*x.val)%d=((j:ZMod d)*x).val:=by
    rw [←ZMod.val_natCast,Nat.cast_mul,ZMod.natCast_zmod_val]
  have changeBit {j : ℕ} (jp : 0<j) (jk : j≤d/3) :
      (((j:ZMod d)*a).val%2≠((j:ZMod d)*(r/a)).val%2) ↔
      (j*a.val%d)%2=(j*(-r/a).val%d)%2:=by
    have jn : (j:ZMod d)≠0:=fun z=>Nat.not_dvd_of_pos_of_lt jp (by omega) ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp z)
    haveI : NeZero ((j:ZMod d)*(r/a)):=⟨mul_ne_zero jn (div_ne_zero rn an)⟩
    rw [val,val,neg_div,mul_neg,ZMod.val_neg_of_ne_zero]
    have lim:=((j:ZMod d)*(r/a)).val_lt
    have := Nat.odd_iff.mp odd
    omega
  constructor
  · intro neq j jk
    rcases Nat.eq_zero_or_pos j with rfl|jp
    · simp
    · exact (changeBit jp jk).mp (neq j jp jk)
  · exact fun match' _ jp jk=>(changeBit jp jk).mpr (match' _ jk)

/-- Exactly six ordered endings on each of the two ambiguous constant words
when three is a square. If it is a nonsquare each has just the four
signed and swapped versions of its sole exceptional pair. -/
theorem exceptional_counts {d : ℕ} [prime : Fact d.Prime] (odd : Odd d) (wide : 6<d) :
    (zeroFiber d 3).card=(if IsSquare (3:ZMod d) then 6 else 4) ∧
    (onesFiber d (-3)).card=(if IsSquare (3:ZMod d) then 6 else 4) := by
  have tn : (3:ZMod d)≠0:=fun z=>Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega)
    ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp z)
  have size:=zeroFiber_card odd wide tn
  rw [onesFiber_eq odd wide (neg_ne_zero.mpr tn),neg_neg]
  by_cases sq : IsSquare (3:ZMod d) <;> simpa [sq] using And.intro size size

/-- A supplied fixed-product word admits two genuinely different factor pairs. -/
def Ambiguous {d : ℕ} [Fact d.Prime] (F : Finset (ZMod d)) (r : ZMod d) :=
  ∃a∈F, ∃b∈F, ¬Equivalent a (r/a) b (r/b)

theorem zero_ambiguity {d : ℕ} [prime : Fact d.Prime] (odd : Odd d) (wide : 6<d)
    {r : ZMod d} (rn : r≠0) :
    Ambiguous (zeroFiber d r) r ↔ r=3 ∧ IsSquare r := by
  have tn : (3:ZMod d)≠0:=fun z=>Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega)
    ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp z)
  have no13 : (1:ZMod d)≠3:=by
    intro eq
    have := congrArg ZMod.val eq
    rw [ZMod.val_one'' (show d≠1 by omega),show (3:ZMod d).val=3 from ZMod.val_ofNat_of_lt (by omega : 3<d)] at this
    omega
  have diag {a : ZMod d} (h : a^2=r) : r/a=a:=by
    have an : a≠0:=by intro z; exact rn (by simpa [z] using h.symm)
    exact (div_eq_iff an).mpr (by simpa only [pow_two] using h.symm)
  rw [zeroFiber_eq odd wide rn]
  constructor
  · rintro ⟨a,ha,b,hb,distinct⟩
    by_cases rr : r=3
    · refine ⟨rr,?_⟩
      by_cases existsRoot : IsSquare r
      · exact existsRoot
      exfalso
      have empty : roots d r=∅:=by
        apply eq_empty_iff_forall_not_mem.mpr
        intro x hx
        exact existsRoot ⟨x,by simpa only [←pow_two] using (mem_filter.mp hx).2.symm⟩
      rw [empty,if_pos rr,empty_union] at ha hb
      simp only [exceptional,mem_insert,mem_singleton] at ha hb
      subst r
      rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;>
        exact distinct (by simp [Equivalent,tn,div_neg])
    · simp [rr,roots] at ha hb
      rw [diag ha,diag hb] at distinct
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ha.trans hb.symm) with eq|opp
      · exact (distinct (Or.inl ⟨eq,eq⟩)).elim
      · exact (distinct (Or.inr (Or.inr (Or.inl ⟨opp,opp⟩)))).elim
  · rintro ⟨rr,sq⟩
    obtain ⟨a,ax⟩:=sq
    have ar : a^2=r:=by simpa [pow_two] using ax.symm
    refine ⟨a,mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ar⟩),1,?_,?_⟩
    · apply mem_union_right; simp [rr,exceptional]
    rw [diag ar,div_one,rr]
    rintro (⟨h,j⟩|⟨h,j⟩|⟨h,j⟩|⟨h,j⟩)
    · exact no13 (h.symm.trans j)
    · exact no13 (j.symm.trans h)
    · exact no13 (neg_injective (h.symm.trans j))
    · exact no13 (neg_injective (j.symm.trans h))

theorem ones_ambiguity {d : ℕ} [Fact d.Prime] (odd : Odd d) (wide : 6<d)
    {r : ZMod d} (rn : r≠0) :
    Ambiguous (onesFiber d r) r ↔ r= -3 ∧ IsSquare (-r) := by
  have changeSign (a b c e : ZMod d) : Equivalent a b c e ↔ Equivalent a (-b) c (-e) := by
    simp only [Equivalent,neg_neg,neg_inj,neg_eq_iff_eq_neg]
    tauto
  rw [onesFiber_eq odd wide rn,←neg_eq_iff_eq_neg (a:=r) (b:=3),
    ←zero_ambiguity odd wide (neg_ne_zero.mpr rn)]
  unfold Ambiguous
  simp only [neg_div,←changeSign]

/-- Over all nonzero products only these two normalized flat fibers can be
ambiguous. Their combined population is twelve or zero. -/
theorem ambiguous_population {d : ℕ} [Fact d.Prime] (odd : Odd d) (wide : 6<d) :
    (if Ambiguous (zeroFiber d 3) 3 then (zeroFiber d 3).card else 0)+
      (if Ambiguous (onesFiber d (-3)) (-3) then (onesFiber d (-3)).card else 0)=
        if IsSquare (3:ZMod d) then 12 else 0 := by
  classical
  have tn : (3:ZMod d)≠0:=fun z=>Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega)
    ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp z)
  obtain ⟨zero,one⟩:=exceptional_counts odd wide
  by_cases sq : IsSquare (3:ZMod d) <;>
    simp [zero_ambiguity odd wide tn,ones_ambiguity odd wide (neg_ne_zero.mpr tn),zero,one,sq]

local instance : Fact (Nat.Prime 1009):=⟨by norm_num⟩

/-- The uniform ordered unit-pair sample at width 1,009 contains exactly
twelve rows made ambiguous by a constant normalized first-third word. -/
theorem example_1009 :
    (zeroFiber 1009 3).card=6 ∧ (onesFiber 1009 (-3)).card=6 ∧ (1009-1)^2=12*84672 := by
  have square : IsSquare (3:ZMod 1009):=⟨149,by decide +kernel⟩
  obtain ⟨left,right⟩:=exceptional_counts (d:=1009) (by decide) (by decide)
  exact ⟨by simpa [square] using left,by simpa [square] using right,by decide⟩

end PrimeFactors.OddPrefixFlatPopulation
