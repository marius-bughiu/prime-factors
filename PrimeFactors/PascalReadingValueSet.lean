import PrimeFactors.PascalReadingCurve

/-! The public elliptic curve counts all excluded odd-prime binomial labels.
The count concerns the field model with every nonzero larger-factor class
allowed. A count of labels alone does not remove any feasible factor class. -/
namespace PrimeFactors.PascalReadingValueSet
open Finset PascalReadingCurve
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable def domain : Finset F := univ.erase 0
noncomputable def inputs (a c : F) := domain.filter (fun x => reading a x=c)
noncomputable def missing (a : F) := univ.filter (fun c : F => inputs a c=∅)

private theorem fiber_at (a : Fˣ) {x : F} (hx : x≠0) :
    inputs (a:F) (reading (a:F) x)=insert x (companions (a:F) x) := by
  ext y
  simp only [inputs,domain,mem_filter,mem_erase,mem_univ,and_true,mem_insert,companions,true_and]
  constructor
  · rintro ⟨hy,h⟩
    exact ((collision (a:F) x y hx hy).mp h.symm).elim (fun e => Or.inl e.symm) Or.inr
  · rintro (rfl|h)
    · exact ⟨hx,rfl⟩
    · have hy : y≠0 := by rintro rfl; simp [partner,a.ne_zero,hx] at h
      exact ⟨hy,((collision (a:F) x y hx hy).mpr (Or.inr h)).symm⟩

private theorem triple {a x y z : F} (hx : x≠0) (sum : x+y+z=3) (product : x*y*z=a) :
    companions a x={y,z} := by
  ext w
  simp only [companions,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
  have pay : a/x=y*z := (div_eq_iff hx).mpr (by linear_combination -product)
  have f : partner a x w=(w-y)*(w-z) := by unfold partner; rw [pay]; linear_combination w*sum
  rw [f,mul_eq_zero,sub_eq_zero,sub_eq_zero]

/-- The extra contribution at a singular parameter comes from the
single label whose cubic has one triple root. -/
theorem local_count_corrected (a : Fˣ) (three : (3:F)≠0) (c : F) :
    (∑ x∈inputs (a:F) c, (companions (a:F) x).card)=3*((inputs (a:F) c).card-1)+
      (if (a:F)=1 ∧ c= -1 then 1 else 0) := by
  classical
  by_cases singular : (a:F)=1 ∧ c= -1
  · have one : reading (1:F) 1= -1 := by norm_num [reading]
    have comp : companions (1:F) 1={1} := by
      simpa only [insert_eq_of_mem (mem_singleton_self _)] using
        triple (a:=(1:F)) (x:=1) (y:=1) (z:=1) one_ne_zero (by ring) (by ring)
    have input := fiber_at (1:Fˣ) (x:=1) one_ne_zero
    rw [Units.val_one,one,comp,insert_eq_of_mem (mem_singleton_self _)] at input
    simp [singular.1,singular.2,input,comp]
  rw [if_neg singular,Nat.add_zero]
  by_cases pos : (inputs (a:F) c).Nonempty
  · obtain ⟨x,hx⟩ := pos
    obtain ⟨mem,lab⟩ := mem_filter.mp hx
    have nx : x≠0 := (mem_erase.mp mem).1
    rw [←lab,fiber_at a nx]
    by_cases has : (companions (a:F) x).Nonempty
    · obtain ⟨y,hy⟩ := has
      have hy := (mem_filter.mp hy).2
      let z := 3-x-y
      have sum : x+y+z=3 := by dsimp [z]; ring
      have product : x*y*z=(a:F) := by
        unfold partner at hy
        field_simp [nx] at hy
        dsimp [z]; linear_combination -hy
      have ny : y≠0 := by rintro rfl; simp [a.ne_zero.symm] at product
      have nz : z≠0 := by intro e; rw [e,mul_zero] at product; exact a.ne_zero product.symm
      have cx := triple nx sum product
      have cy := triple ny (show y+x+z=3 by linear_combination sum) (show y*x*z=(a:F) by linear_combination product)
      have cz := triple nz (show z+x+y=3 by linear_combination sum) (show z*x*y=(a:F) by linear_combination product)
      rw [cx]
      by_cases xy : x=y
      · have xz : x≠z := by
          intro h
          have one : x=1 := by apply mul_left_cancel₀ three; linear_combination sum+xy+h
          have unit : (a:F)=1 := by rw [←xy,←h,one] at product; simpa using product.symm
          exact singular ⟨unit,by rw [←lab,one,unit]; norm_num [reading]⟩
        rw [←xy] at cx cy cz ⊢
        simp [cx,cz,xz,Ne.symm xz]
      · by_cases xz : x=z
        · rw [←xz] at cx cy cz ⊢
          simp [cx,cy,xy,Ne.symm xy]
        · by_cases yz : y=z
          · rw [←yz] at cx cy cz ⊢
            simp [cx,cy,xy,Ne.symm xy]
          · simp [cx,cy,cz,xy,xz,yz,Ne.symm xy,Ne.symm xz,Ne.symm yz]
    · have empty := not_nonempty_iff_eq_empty.mp has
      simp [empty]
  · simp [not_nonempty_iff_eq_empty.mp pos]

theorem local_count (a : Fˣ) (regular : (a:F)≠1) (three : (3:F)≠0) (c : F) :
    (∑ x∈inputs (a:F) c, (companions (a:F) x).card)=3*((inputs (a:F) c).card-1) := by
  simpa only [regular,false_and,if_false,Nat.add_zero] using local_count_corrected a three c

theorem sum_units_domain (f : F → ℕ) : (∑ x:Fˣ,f x)=∑ x∈domain,f x := by
  apply sum_bij (fun (x:Fˣ) _ => (x:F))
  · intro x _; simp [domain,x.ne_zero]
  · intro x _ y _ h; exact Units.ext h
  · intro y hy
    exact ⟨Units.mk0 y (mem_erase.mp hy).1,mem_univ _,rfl⟩
  · intros; rfl

theorem excluded_corrected (a : Fˣ) (three : (3:F)≠0) :
    3*(missing (a:F)).card+(if (a:F)=1 then 1 else 0)=pointCount (a:F) := by
  classical
  let f := fun x:F => (companions (a:F) x).card
  have maps : ∀ x∈(domain : Finset F), reading (a:F) x∈(univ : Finset F) := by simp
  have parts : (∑ c, ∑ x∈inputs (a:F) c,f x)=∑ x∈domain,f x := sum_fiberwise_of_maps_to maps f
  have total : (∑ c:F,(inputs (a:F) c).card)=(domain : Finset F).card :=
    (card_eq_sum_card_fiberwise maps).symm
  have excess : (∑ x∈domain,f x)=3*∑ c:F,((inputs (a:F) c).card-1)+
      (if (a:F)=1 then 1 else 0) := by
    calc
      _ = ∑ c:F,(3*((inputs (a:F) c).card-1)+(if (a:F)=1 ∧ c= -1 then 1 else 0)) := by
        rw [←parts]; exact sum_congr rfl fun c _ => local_count_corrected a three c
      _ = _ := by rw [sum_add_distrib,←mul_sum]; by_cases unit : (a:F)=1 <;> simp [unit]
  have per (c : F) : (inputs (a:F) c).card+(if c∈missing (a:F) then 1 else 0)
      = ((inputs (a:F) c).card-1)+1 := by
    simp only [missing,mem_filter,mem_univ,true_and,←card_eq_zero]
    split_ifs <;> omega
  have full := congrArg (fun g:F→ℕ => ∑ c,g c) (funext per)
  dsimp only at full
  simp only [sum_add_distrib,sum_ite_mem,univ_inter,sum_const,Nat.nsmul_eq_mul,mul_one,card_univ] at full
  rw [total] at full
  have size := card_erase_add_one (mem_univ (0:F))
  change (domain : Finset F).card+1=Fintype.card F at size
  rw [point_count]
  change 3*(missing (a:F)).card+(if (a:F)=1 then 1 else 0)=3+∑ x:Fˣ,f x
  rw [sum_units_domain,excess]
  omega

theorem excluded (a : Fˣ) (regular : (a:F)≠1) (three : (3:F)≠0) :
    3*(missing (a:F)).card=pointCount (a:F) := by
  simpa only [if_neg regular,Nat.add_zero] using excluded_corrected a three

/-- A one-point companion fiber forces a root of a fixed cubic. -/
theorem branch_bound (a : Fˣ) (two : (2:F)≠0) : (branches (a:F)).card≤3 := by
  classical
  let P : Polynomial F := Polynomial.X*(Polynomial.X-3)^2-Polynomial.C (4*(a:F))
  have four : (4:F)≠0 := by simpa only [show (4:F)=2*2 by ring] using mul_ne_zero two two
  have nz : P≠0 := by
    intro e
    have h := congrArg (Polynomial.eval (0:F)) e
    simp [P,four,a.ne_zero] at h
  have incl : ((branches (a:F)).image (fun x : Fˣ => (x:F)))⊆P.roots.toFinset := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    have one := (mem_filter.mp hv).2
    obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0<(companions (a:F) v).card)
    have h := (mem_filter.mp hy).2
    have hit : partner (a:F) v (3-(v:F)-y)=0 := by unfold partner at *; linear_combination h
    have e := card_le_one.mp one.le _ (mem_filter.mpr ⟨mem_univ _,hit⟩) _ hy
    have eq : (v:F)-3+2*y=0 := by linear_combination -e
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots nz).mpr
    simp only [Polynomial.IsRoot,P,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_C]
    unfold partner at h
    field_simp [v.ne_zero] at h
    linear_combination ((v:F)*((v:F)-3+2*y))*eq-4*h
  have deg : P.natDegree≤3 := by dsimp [P]; compute_degree
  rw [←card_image_of_injective (branches (a:F)) (show Function.Injective (fun x:Fˣ => (x:F)) from fun _ _ h => Units.ext h)]
  exact (card_le_card incl).trans (P.roots.toFinset_card_le.trans (P.card_roots'.trans deg))

/-- The arithmetic transfer from a Hasse point-count interval. The external
Hasse theorem supplies its usual radius for a smooth elliptic curve. -/
theorem envelope {l : ℕ} [Fact l.Prime] (a : (ZMod l)ˣ) (regular : (a:ZMod l)≠1)
    (two : (2:ZMod l)≠0) (three : (3:ZMod l)≠0) (radius : ℤ)
    (hasse : |(pointCount (a:ZMod l):ℤ)-(l+1)|≤radius) :
    |3*((missing (a:ZMod l)).card:ℤ)-(l+1)|≤radius ∧
    |2*((singles (a:ZMod l)).card:ℤ)-l|≤radius+3 := by
  have ex := excluded a regular three
  have cnt := count a regular three
  have br := branch_bound a two
  rw [ZMod.card_units_eq_totient,Nat.totient_prime Fact.out] at cnt
  have lp : 0<l := (Fact.out : l.Prime).pos
  rw [abs_le] at hasse
  constructor
  · rw [abs_le]; omega
  · rw [abs_le]; omega

end PrimeFactors.PascalReadingValueSet
