import PrimeFactors.PascalReadingCurve
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Data.ZMod.QuotientRing

/-! A choice among five local Pascal readings may depend on the public product.
The CRT change of variables counts such choices exactly on complete unit classes. -/
namespace PrimeFactors.PascalFiveClassChooser
open Finset PascalReadingCurve

def prime : Fin 5 → ℕ := ![17,19,23,29,31]
abbrev M : ℕ := 6678671

private theorem facts : ∀ i : Fin 5, (prime i).Prime := by decide +kernel
instance (i : Fin 5) : Fact (prime i).Prime := ⟨facts i⟩
instance (i : Fin 5) : NeZero (prime i) := ⟨(facts i).ne_zero⟩

abbrev Local (i : Fin 5) := (ZMod (prime i))ˣ
abbrev Vec := (i : Fin 5) → Local i
abbrev UnitClass := (ZMod M)ˣ
abbrev Cell := UnitClass × UnitClass

private theorem coprime : Pairwise fun i j => (prime i).Coprime (prime j) := by
  unfold Pairwise
  decide +kernel

noncomputable def ringCRT : ZMod M ≃+* ((i : Fin 5) → ZMod (prime i)) :=
  (ZMod.ringEquivCongr (show M=∏ i,prime i by decide +kernel)).trans
    (ZMod.prodEquivPi prime coprime)

noncomputable def crt : UnitClass ≃* Vec :=
  (Units.mapEquiv ringCRT.toMulEquiv).trans MulEquiv.piUnits

/-- The CRT coordinates are ordinary reductions of the canonical unit representative. -/
theorem crt_value (u : UnitClass) (i : Fin 5) :
    (crt u i : ZMod (prime i)) = ((u : ZMod M).val : ZMod (prime i)) := by
  change ringCRT (u : ZMod M) i=_
  calc
    _ = ringCRT (((u : ZMod M).val : ℕ) : ZMod M) i :=
      congrArg (fun z : ZMod M => ringCRT z i) (ZMod.natCast_zmod_val _).symm
    _ = _ := congrFun (map_natCast ringCRT _) i

theorem crt_nat {n : ℕ} (unit : n.Coprime M) (i : Fin 5) :
    (crt (ZMod.unitOfCoprime n unit) i : ZMod (prime i)) = (n : ZMod (prime i)) := by
  change ringCRT (n : ZMod M) i=_
  exact congrFun (map_natCast ringCRT n) i

private noncomputable def relabel {G : Type*} [CommGroup G] (d : G) : G×G ≃ G×G where
  toFun z := (d*z.1*z.2,z.2)
  invFun z := (d⁻¹*z.1*z.2⁻¹,z.2)
  left_inv := fun ⟨p,q⟩ => Prod.ext (by dsimp; group) rfl
  right_inv := fun ⟨a,x⟩ => Prod.ext (by dsimp; group) rfl

noncomputable def two : UnitClass := ZMod.unitOfCoprime 2 (by decide)

/-- The first coordinate is twice the product and the second is the selected
larger-factor class. Uniform pairs are carried bijectively to uniform vectors. -/
noncomputable def chart : Cell ≃ (Vec×Vec) :=
  (relabel two).trans (Equiv.prodCongr crt.toEquiv crt.toEquiv)

theorem chart_apply (p q : UnitClass) : chart (p,q)=(crt (two*p*q),crt q) := rfl

theorem public_coordinate (p q : UnitClass) (i : Fin 5) :
    ((chart (p,q)).1 i : ZMod (prime i)) = 2*(crt p i : ZMod (prime i))*(crt q i : ZMod (prime i)) := by
  rw [chart_apply]
  simp only [map_mul,Pi.mul_apply,Units.val_mul]
  have two_at : (crt two i : ZMod (prime i))=2 := by
    change ringCRT (2 : ZMod M) i=2
    exact congrFun (map_natCast ringCRT 2) i
  rw [two_at]

private theorem local_card (i : Fin 5) : Fintype.card (Local i)=prime i-1 := by
  rw [ZMod.card_units_eq_totient,Nat.totient_prime (facts i)]

theorem card_vec : Fintype.card Vec=5322240 := by
  rw [Fintype.card_pi]
  simp only [local_card]
  decide +kernel

theorem card_cells : Fintype.card Cell=5322240^2 := by
  rw [Fintype.card_congr chart,Fintype.card_prod,card_vec,pow_two]

private theorem complementary : ∀ i : Fin 5,
    (∏ j ∈ univ.erase i, (prime j-1))=5322240/(prime i-1) := by decide +kernel

/-- After fixing a product vector, each individual second coordinate has this
many possible complete second vectors, independently of its value. -/
theorem fiber (i : Fin 5) (v : Local i) :
    (univ.filter (fun x : Vec => x i=v)).card = 5322240/(prime i-1) := by
  classical
  have count := Fintype.card_filter_piFinset_eq_of_mem (fun j => (univ : Finset (Local j))) i (mem_univ v)
  have every : Fintype.piFinset (fun j => (univ : Finset (Local j)))=univ := by ext; simp
  rw [every] at count
  simpa only [card_univ,local_card,complementary i] using count

theorem selected (i : Fin 5) (S : Finset (Local i)) :
    (univ.filter (fun x : Vec => x i∈S)).card=S.card*(5322240/(prime i-1)) := by
  classical
  let pass := univ.filter (fun x : Vec => x i∈S)
  have maps : Set.MapsTo (fun (x : Vec) => x i) pass S := fun _ h => (mem_filter.mp h).2
  change pass.card=_
  rw [card_eq_sum_card_fiberwise maps]
  have each (v : Local i) (inside : v∈S) :
      (pass.filter fun x => x i=v) = univ.filter (fun x : Vec => x i=v) := by
    ext x
    simp only [pass,mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
    rintro rfl
    exact inside
  rw [sum_congr rfl (fun v hv => (congrArg Finset.card (each v hv)).trans (fiber i v))]
  simp

noncomputable def hits (pick : Vec → Fin 5) : Finset Cell := by
  classical exact univ.filter (fun z =>
    let a := (chart z).1
    let i := pick a
    (chart z).2 i∈singles (a i : ZMod (prime i)))

theorem mem_hits (pick : Vec → Fin 5) (p q : UnitClass) :
    (p,q)∈hits pick ↔ let a := crt (two*p*q)
                       let i := pick a
                       crt q i∈singles (a i : ZMod (prime i)) := by
  classical simp [hits,chart_apply]

/-- Count a single reading selected from the full public product vector. The
complementary coordinates of the unknown factor give the displayed multiplier. -/
theorem card_hits (pick : Vec → Fin 5) :
    (hits pick).card = ∑ a : Vec, (singles (a (pick a) : ZMod (prime (pick a)))).card *
      (5322240/(prime (pick a)-1)) := by
  classical
  let score (z : Vec × Vec) : ℕ :=
    if z.2 (pick z.1) ∈ singles (z.1 (pick z.1) : ZMod (prime (pick z.1)))
      then 1 else 0
  have reindex := chart.sum_comp score
  rw [hits,Finset.card_filter]
  change (∑ z : Cell, score (chart z))=_
  rw [reindex,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  simpa only [Finset.card_filter,score] using
    (selected (pick a) (singles (a (pick a) : ZMod (prime (pick a)))))

end PrimeFactors.PascalFiveClassChooser
