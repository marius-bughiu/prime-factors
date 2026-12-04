import PrimeFactors.PascalReadingUniformClass

/-! Exact label counts over every nonzero product parameter in a finite
field. Each (parameter,label) has equal weight in this population. -/
namespace PrimeFactors.PascalReadingGlobalLabels
open Finset PascalReadingCurve PascalReadingValueSet
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- At fixed x, a second coordinate y determines the third as 3-x-y and
the parameter as their product. Only y=0 and y=3-x are forbidden. -/
private theorem companion_sum (x : Fˣ) :
    (∑ a : Fˣ,(companions (a:F) x).card)=((domain : Finset F).erase (3-(x:F))).card := by
  classical
  let allowed := (domain : Finset F).erase (3-(x:F))
  let param := fun y : F => (x:F)*y*(3-(x:F)-y)
  have maps : Set.MapsTo param (↑allowed) (↑(domain : Finset F)) := by
    intro y hy
    obtain ⟨avoid,ym⟩ := mem_erase.mp hy
    exact mem_erase.mpr ⟨mul_ne_zero (mul_ne_zero x.ne_zero (mem_erase.mp ym).1)
      (by intro eq; apply avoid; linear_combination -eq),mem_univ _⟩
  have asFiber {a : F} (nz : a≠0) : companions a x=allowed.filter (param ·=a) := by
    ext y
    simp only [companions,allowed,domain,mem_filter,mem_erase,mem_univ,true_and,and_true]
    have ident : partner a x y=0 ↔ param y=a := by
      unfold partner param
      constructor
      · intro h; field_simp [x.ne_zero] at h; linear_combination -h
      · intro h; field_simp [x.ne_zero]; linear_combination -h
    rw [ident]
    constructor
    · intro h
      have prod : param y≠0 := h ▸ nz
      refine ⟨⟨?_,?_⟩,h⟩
      · rintro rfl; apply prod; simp [param]
      · rintro rfl; apply prod; simp [param]
    · exact And.right
  rw [sum_units_domain (fun a : F => (companions a x).card)]
  calc
    _ = ∑ a∈(domain : Finset F),(allowed.filter (param ·=a)).card :=
      sum_congr rfl fun a ha => congrArg card (asFiber (mem_erase.mp ha).1)
    _ = _ := (card_eq_sum_card_fiberwise maps).symm

/-- The nonzero triples on x+y+z=3 plus the three omitted curve points
for each nonzero parameter give exactly q² points in all. -/
theorem point_total (three : (3:F)≠0) : (∑ a:Fˣ,pointCount (a:F))=(Fintype.card F)^2 := by
  classical
  let q := Fintype.card F
  let u := Fintype.card Fˣ
  let threeUnit := Units.mk0 3 three
  have size : q=u+1 := Fintype.card_eq_card_units_add_one F
  have dom : (domain : Finset F).card+1=q := card_erase_add_one (mem_univ (0:F))
  have per (x : Fˣ) : (∑ a:Fˣ,(companions (a:F) x).card)+2=
      q+(if x=threeUnit then 1 else 0) := by
    rw [companion_sum]
    by_cases same : x=threeUnit
    · rw [if_pos same,same]; change (domain.erase (3-(3:F))).card+2=q+1
      rw [sub_self,erase_eq_of_not_mem (by simp [domain])]; omega
    · have diff : (3:F)-(x:F)≠0 := by
        intro h; apply same; apply Units.ext; change (x:F)=3; linear_combination -h
      have mem : (3:F)-x∈(domain : Finset F) := mem_erase.mpr ⟨diff,mem_univ _⟩
      rw [if_neg same]
      have := card_erase_add_one mem; omega
  have all := congrArg (fun f : Fˣ→ℕ => ∑ x,f x) (funext per)
  dsimp only at all
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,card_univ,sum_ite_eq',mem_univ,if_true] at all
  change (∑ x:Fˣ,∑ a:Fˣ,(companions (a:F) x).card)+u*2=u*q+1 at all
  simp only [point_count,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,card_univ]
  rw [sum_comm]
  change u*3+_=q^2
  rw [size] at all ⊢
  nlinarith only [all]

/-- The singular cubic at a=1 supplies precisely one exceptional point. -/
theorem missing_total (three : (3:F)≠0) :
    3*(∑ a:Fˣ,(missing (a:F)).card)+1=(Fintype.card F)^2 := by
  classical
  have per (a : Fˣ) : 3*(missing (a:F)).card+(if a=1 then 1 else 0)=pointCount (a:F) := by
    simpa only [Units.val_eq_one] using excluded_corrected a three
  have all := congrArg (fun f : Fˣ→ℕ => ∑ a,f a) (funext per)
  simpa only [sum_add_distrib,←mul_sum,sum_ite_eq',mem_univ,if_true,point_total three] using all

theorem excluded_labels {l : ℕ} [Fact l.Prime] (large : 3<l) :
    (∑ a:(ZMod l)ˣ,(missing (a:ZMod l)).card)=(l^2-1)/3 := by
  have three : (3:ZMod l)≠0 := fun h =>
    (Nat.not_dvd_of_pos_of_lt (by decide) large) ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h)
  have total := missing_total three
  rw [ZMod.card] at total
  omega

open private PrimeFactors.PascalReadingValueSet.fiber_at from PrimeFactors.PascalReadingValueSet
open PascalReadingUniformClass

noncomputable def labels (a : F) (j : ℕ) := univ.filter (fun c : F => (inputs a c).card=j)
noncomputable def frequency (F : Type*) [Field F] [Fintype F] [DecidableEq F] (j : ℕ) :=
  ∑ a:Fˣ,(labels (a:F) j).card

private theorem input_le_three (a : Fˣ) (c : F) : (inputs (a:F) c).card≤3 := by
  rcases (inputs (a:F) c).eq_empty_or_nonempty with none|⟨x,hx⟩
  · simp [none]
  obtain ⟨mem,lab⟩ := mem_filter.mp hx
  rw [←lab,PrimeFactors.PascalReadingValueSet.fiber_at a (mem_erase.mp mem).1]
  exact (card_insert_le ..).trans (by have := companion_bound (a:F) x; omega)

private theorem row_one (a : Fˣ) : (labels (a:F) 1).card=(singles (a:F)).card := by
  classical
  let r := fun x:Fˣ => reading (a:F) (x:F)
  have own (x : Fˣ) : (x:F)∈inputs (a:F) (r x) := mem_filter.mpr
    ⟨mem_erase.mpr ⟨x.ne_zero,mem_univ _⟩,rfl⟩
  have one (x : Fˣ) : x∈singles (a:F) ↔ (inputs (a:F) (r x)).card=1 := by
    constructor
    · intro use
      have eq : inputs (a:F) (r x)={(x:F)} := by
        apply eq_singleton_iff_unique_mem.mpr ⟨own x,?_⟩
        intro y hy
        obtain ⟨mem,lab⟩ := mem_filter.mp hy
        let v := Units.mk0 y (mem_erase.mp mem).1
        exact (congrArg Units.val ((mem_filter.mp use).2 v lab.symm)).symm
      rw [eq,card_singleton]
    · intro count
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro y same
      apply Units.ext
      exact card_le_one.mp count.le _ (own x) _
        (mem_filter.mpr ⟨(mem_filter.mp (own y)).1,same.symm⟩)
  have image : labels (a:F) 1=(singles (a:F)).image r := by
    ext c
    constructor
    · intro mem
      have count := (mem_filter.mp mem).2
      obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<(inputs (a:F) c).card)
      obtain ⟨valid,lab⟩ := mem_filter.mp hx
      let v := Units.mk0 x (mem_erase.mp valid).1
      have eq : r v=c := lab
      exact mem_image.mpr ⟨v,(one v).mpr (eq ▸ count),eq⟩
    · rintro mem
      obtain ⟨x,hx,rfl⟩ := mem_image.mp mem
      exact mem_filter.mpr ⟨mem_univ _,(one x).mp hx⟩
  rw [image]
  apply card_image_of_injOn
  intro x hx y _ eq
  exact (mem_filter.mp hx).2 y eq

private theorem one_total {l : ℕ} [Fact l.Prime] (large : 3<l) :
    frequency (ZMod l) 1=(l-1)*((l-1)/2)+1 := by
  classical
  have column (x : (ZMod l)ˣ) : (∑ a:(ZMod l)ˣ, if x∈singles (a:ZMod l) then 1 else 0)
      =(eligibleParams x).card := by
    rw [sum_units_domain (fun a : ZMod l => if x∈singles a then 1 else 0),sum_boole]
    apply congrArg card
    ext a; simp [domain,eligibleParams]
  calc
    _ = ∑ a:(ZMod l)ˣ,(singles (a:ZMod l)).card := sum_congr rfl fun a _ => row_one a
    _ = ∑ a:(ZMod l)ˣ,∑ x:(ZMod l)ˣ,if x∈singles (a:ZMod l) then 1 else 0 := by
      simp only [sum_ite_mem,univ_inter,sum_const,Nat.nsmul_eq_mul,mul_one]
    _ = ∑ x:(ZMod l)ˣ,(eligibleParams x).card := by rw [sum_comm]; exact sum_congr rfl fun x _ => column x
    _ = _ := total large

private theorem moment (f : ℕ→ℕ) :
    (∑ j∈range 4,frequency F j*f j)=∑ a:Fˣ,∑ c:F,f (inputs (a:F) c).card := by
  classical
  calc
    _ = ∑ j∈range 4,∑ a:Fˣ,(labels (a:F) j).card*f j := by simp only [frequency,sum_mul]
    _ = ∑ a:Fˣ,∑ j∈range 4,(labels (a:F) j).card*f j := sum_comm
    _ = _ := by
      apply sum_congr rfl; intro a _
      have cover : Set.MapsTo (fun c : F => (inputs (a:F) c).card) (↑(univ : Finset F)) (↑(range 4)) :=
        fun z _=>mem_range.mpr (show (inputs (a:F) z).card<4 from Nat.lt_succ_of_le (input_le_three a z))
      calc
        _ = ∑ j∈range 4,∑ c∈labels (a:F) j,f (inputs (a:F) c).card := by
          apply sum_congr rfl; intro j _
          symm; exact sum_const_nat fun c hc => congrArg f (mem_filter.mp hc).2
        _ = _ := sum_fiberwise_of_maps_to cover _

/-- Exact frequencies of zero, one, two, and three preimages in the full
(parameter,label) grid; the zero and singleton moments determine the
rest once the domain and codomain sizes are included. -/
theorem histogram {l : ℕ} [Fact l.Prime] (large : 3<l) :
    let n := frequency (ZMod l)
    n 0=(l^2-1)/3 ∧ n 1=(l-1)*((l-1)/2)+1 ∧ n 2=l-3 ∧ n 3=(l^2+11-6*l)/6 := by
  classical
  let n := frequency (ZMod l)
  have zero : n 0=(l^2-1)/3 := by
    rw [←excluded_labels large]; exact sum_congr rfl fun a _ => by simp [labels,missing,card_eq_zero]
  have one := one_total large
  have row (a : (ZMod l)ˣ) : (∑ c:ZMod l,(inputs (a:ZMod l) c).card)=l-1 := by
    have maps : Set.MapsTo (reading (a:ZMod l)) (↑(domain : Finset (ZMod l))) (↑(univ : Finset (ZMod l))) :=
      fun c _ => mem_univ _
    have parts := (card_eq_sum_card_fiberwise maps).symm
    exact parts.trans (by simp [domain,ZMod.card])
  have raw := moment (F:=ZMod l) (fun _=>1)
  have mass := moment (F:=ZMod l) id
  simp only [sum_range_succ,sum_range_zero,Nat.zero_add,Nat.mul_one,sum_const,Nat.nsmul_eq_mul,
    card_univ,ZMod.card,ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : l.Prime)] at raw
  simp only [sum_range_succ,sum_range_zero,id_eq,Nat.mul_zero,Nat.mul_one,Nat.zero_add,row,sum_const,
    Nat.nsmul_eq_mul,card_univ,ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : l.Prime)] at mass
  change n 0+n 1+n 2+n 3=(l-1)*l at raw
  change n 1+n 2*2+n 3*3=(l-1)*(l-1) at mass
  change n 1=(l-1)*((l-1)/2)+1 at one
  have three : (3:ZMod l)≠0 := fun h =>
    (Nat.not_dvd_of_pos_of_lt (by decide) large) ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h)
  have no := missing_total three
  rw [ZMod.card] at no
  have eq0 : (∑ a:(ZMod l)ˣ,(missing (a:ZMod l)).card)=n 0 := by rw [zero,excluded_labels large]
  rw [eq0] at no
  have odd := Nat.odd_iff.mp ((Fact.out : l.Prime).odd_of_ne_two (by omega))
  let t := (l-1)/2
  have lt : l=2*t+1 := by dsimp [t]; omega
  have half : l-1=2*t := by omega
  change n 1=(l-1)*t+1 at one
  rw [half] at raw mass one
  rw [lt] at raw no
  have ntwo : n 2+3=l := by nlinarith only [raw,mass,one,no,lt]
  have nthree : 6*n 3+6*l=l^2+11 := by nlinarith only [raw,mass,one,no,lt,ntwo,congrArg (·^2) lt]
  change n 0=_ ∧ n 1=_ ∧ n 2=_ ∧ n 3=_
  exact ⟨zero,one_total large,by omega,by omega⟩

/-- Pairs consisting of a nonzero parameter and a feasible label. -/
abbrev Allowed (F : Type*) [Field F] [Fintype F] [DecidableEq F] :=
  Σ a : Fˣ, ↥((univ : Finset F) \ missing (a:F))

theorem allowed_count {l : ℕ} [Fact l.Prime] (large : 3<l) :
    Fintype.card (Allowed (ZMod l))=((2*l-1)*(l-1))/3 := by
  classical
  have per (a : (ZMod l)ˣ) :
      ((univ : Finset (ZMod l)) \ missing (a:ZMod l)).card+(missing (a:ZMod l)).card=l := by
    simpa only [card_univ,ZMod.card] using card_sdiff_add_card_eq_card (subset_univ (missing (a:ZMod l)))
  have both := congrArg (fun f : (ZMod l)ˣ→ℕ => ∑ a,f a) (funext per)
  dsimp only at both
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,card_univ,ZMod.card_units_eq_totient,
    Nat.totient_prime (Fact.out : l.Prime)] at both
  have three : (3:ZMod l)≠0 := fun h =>
    (Nat.not_dvd_of_pos_of_lt (by decide) large) ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h)
  have miss := missing_total three
  rw [ZMod.card] at miss
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe]
  have low : l-1+1=l := by omega
  have high : 2*l-1=2*(l-1)+1 := by omega
  rw [high]
  have relation := congrArg (·^2) low
  have value : 3*(∑ a:(ZMod l)ˣ, ((univ : Finset (ZMod l)) \ missing (a:ZMod l)).card)=
      (2*(l-1)+1)*(l-1) := by
    nlinarith only [both,miss,relation,congrArg (fun x => (l-1)*x) low]
  omega

/-- Independent local parameter/label pairs, including one pair per prime
in a squarefree CRT menu. -/
theorem independent_menu {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι→ℕ) [∀ i,Fact (m i).Prime]
    (large : ∀ i,3<m i) :
    Fintype.card (∀ i,Allowed (ZMod (m i)))=∏ i,((2*m i-1)*(m i-1))/3 := by
  rw [Fintype.card_pi]
  exact prod_congr rfl fun i _ => allowed_count (large i)

end PrimeFactors.PascalReadingGlobalLabels
