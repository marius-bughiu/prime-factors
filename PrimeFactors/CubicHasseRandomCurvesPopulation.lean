import PrimeFactors.CubicHasseRandomCurves
import PrimeFactors.CubicCoefficientSampling

/-! Exact sampling of short Weierstrass models, conditioned on good
reduction at both primes. No analytic distribution assumptions. -/
noncomputable section
namespace PrimeFactors.CubicHasseRandomCurvesPopulation
open Finset CubicHasseRandomCurves CubicCoefficientSampling
open scoped Classical
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

def ss (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  univ.filter fun j=>own ((p-1)/2) (row j 1)=0

def forms (p : ℕ) [Fact p.Prime] (D : Finset (ZMod p)) : Finset (Row (ZMod p)) :=
  (D×ˢ(univ : Finset (ZMod p)ˣ)).image fun z=>row z.1 (z.2:ZMod p)

private theorem four_twenty (large : 3<p) : (4:ZMod p)≠0 ∧ (27:ZMod p)≠0 := by
  have n (i : ℕ) (nz : 0 < i) (lt : i<p) : (i:ZMod p)≠0:=by
    rw [ne_eq,ZMod.natCast_zmod_eq_zero_iff_dvd];exact Nat.not_dvd_of_pos_of_lt nz lt
  have two : (2:ZMod p)≠0:=n 2 (by decide) (by omega)
  have three : (3:ZMod p)≠0:=n 3 (by decide) large
  constructor
  · rw [show (4:ZMod p)=2^2 by norm_num];exact pow_ne_zero _ two
  · rw [show (27:ZMod p)=3^3 by norm_num];exact pow_ne_zero _ three

theorem mem_forms (large : 3<p) (D : Finset (ZMod p)) (r : Row (ZMod p)) :
    r∈forms p D ↔ delta r≠0 ∧ label r∈D := by
  obtain ⟨f,t⟩:=four_twenty large
  constructor
  · rintro elem
    obtain ⟨⟨j,u⟩,hp,rfl⟩:=mem_image.mp elem
    exact ⟨row_good f t j u.ne_zero,(row_label f t j u.ne_zero).symm ▸ (mem_product.mp hp).1⟩
  · rintro ⟨sm,inD⟩
    let e:=coordinates f t
    let g : good (ZMod p):=⟨r,sm⟩
    refine mem_image.mpr ⟨e g,mem_product.mpr ⟨inD,mem_univ _⟩,?_⟩
    exact congrArg Subtype.val (e.symm_apply_apply g)

theorem form_count (large : 3<p) (D : Finset (ZMod p)) : (forms p D).card=D.card*(p-1) := by
  obtain ⟨f,t⟩:=four_twenty large
  have inj : Function.Injective (fun z : ZMod p×(ZMod p)ˣ => row z.1 (z.2:ZMod p)):=by
    intro x y eq
    exact (coordinates f t).symm.injective (Subtype.ext eq)
  rw [forms,card_image_of_injective _ inj,card_product,card_univ,ZMod.card_units]

theorem local_zero (large : 3<p) {r : Row (ZMod p)} (sm : delta r≠0) :
    label r∈ss p ↔ own ((p-1)/2) r=0 := by
  obtain ⟨f,t⟩:=four_twenty large
  let e:=coordinates f t
  let g : good (ZMod p):=⟨r,sm⟩
  have y:=row_zero ((p-1)/2) (e g).1 (e g).2.ne_zero
  have eq : row (e g).1 ((e g).2:ZMod p)=r:=congrArg Subtype.val (e.symm_apply_apply g)
  rw [eq] at y
  simpa only [ss,mem_filter,mem_univ,true_and] using y.symm

def population (co : p.Coprime q) := sample co (forms p univ) (forms q univ)
def separates (co : p.Coprime q) :=
  sample co (forms p (ss p)) (forms q (ss q)ᶜ) ∪
  sample co (forms p (ss p)ᶜ) (forms q (ss q))

theorem mem_population (co : p.Coprime q) (lp : 3<p) (lq : 3<q) (r : Row (ZMod (p*q))) :
    r∈population co ↔ delta (rowCRT co r).1≠0 ∧ delta (rowCRT co r).2≠0 := by
  simp [population,sample,mem_forms lp,mem_forms lq]

theorem mem_separates (co : p.Coprime q) (lp : 3<p) (lq : 3<q) {r : Row (ZMod (p*q))}
    (sm : r∈population co) :
    r∈separates co ↔ (own ((p-1)/2) (rowCRT co r).1=0 ↔ own ((q-1)/2) (rowCRT co r).2≠0) := by
  obtain ⟨sp,sq⟩:=(mem_population co lp lq r).mp sm
  simp [separates,sample,mem_forms lp,mem_forms lq,sp,sq,local_zero lp sp,local_zero lq sq]
  tauto

theorem counts (co : p.Coprime q) (lp : 3<p) (lq : 3<q) :
    (population co).card=(p-1)*(q-1)*(p*q) ∧ (separates co).card=
      (p-1)*(q-1)*((ss p).card*(q-(ss q).card)+(p-(ss p).card)*(ss q).card) := by
  have dis : Disjoint (sample co (forms p (ss p)) (forms q (ss q)ᶜ))
      (sample co (forms p (ss p)ᶜ) (forms q (ss q))) := by
    apply disjoint_left.mpr
    intro x h g
    simp [sample,mem_forms lp,mem_forms lq] at h g
    tauto
  constructor
  · rw [population,sample_card,form_count lp,form_count lq,card_univ,card_univ,ZMod.card,ZMod.card];ring
  · rw [separates,card_union_of_disjoint dis,sample_card,sample_card]
    simp only [form_count lp,form_count lq,card_compl,ZMod.card];ring

/-- Exact probability for one uniform good public coefficient pair. -/
def rate (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : ℝ :=
  (ss p).card/p+(ss q).card/q-2*((ss p).card/p)*((ss q).card/q)

theorem probability (co : p.Coprime q) (lp : 3<p) (lq : 3<q) :
    ((separates co).card:ℝ)/(population co).card=rate p q := by
  obtain ⟨total,hit⟩:=counts co lp lq
  have bound (l : ℕ) [Fact l.Prime] : (ss l).card≤l:=by simpa using card_le_univ (ss l)
  have pz : (p:ℝ)≠0:=by positivity
  have qz : (q:ℝ)≠0:=by positivity
  rw [total,hit];unfold rate
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub (bound _),Nat.cast_sub (by omega : 1≤p),
    Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
  have p1 : (p:ℝ)-1≠0:=by exact_mod_cast (show (p:ℤ)-1≠0 by omega)
  have q1 : (q:ℝ)-1≠0:=by exact_mod_cast (show (q:ℤ)-1≠0 by omega)
  field_simp [pz,qz,p1,q1];ring

end PrimeFactors.CubicHasseRandomCurvesPopulation
