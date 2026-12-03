import PrimeFactors.CubicSingleTrace

/-! The ordinary and reciprocal traces of (a,a,a⁻²) distinguish its
repeated root together. A single forward trace has exactly p−3 ordered
off-diagonal collisions at every odd prime p=2 modulo 3. -/
namespace PrimeFactors.CubicSingleRepeated

open Finset
open scoped Classical
variable {K : Type*} [Field K]

def forward (a : K) := 2*a+(a⁻¹)^2
def backward (a : K) := 2*a⁻¹+a^2

private theorem difference {a b : K} (an : a≠0) (bn : b≠0) :
    a^2*b^2*(forward b-forward a)=(b-a)*(2*a^2*b^2-a-b) := by
  unfold forward;field_simp;ring

/-- The diagonal and the collision curve exhaust all forward-trace matches. -/
theorem equal_iff {a b : K} (an : a≠0) (bn : b≠0) :
    forward b=forward a ↔ b=a ∨ 2*a^2*b^2=a+b := by
  have eq:=difference an bn
  rw [←sub_eq_zero,←mul_eq_zero_iff_left (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 2 bn)),eq,mul_eq_zero]
  simp only [sub_eq_zero];constructor
  · rintro (a|a);exact Or.inl a;exact Or.inr (by linear_combination a)
  · rintro (a|a);exact Or.inl a;exact Or.inr (by linear_combination a)

/-- The discrepancy in the reciprocal trace is cubic in the displacement.
The cross-multiplied identity also makes sense in characteristic two. -/
theorem reciprocal_gap {a b : K} (an : a≠0) (bn : b≠0) (h : forward b=forward a) :
    2*a^2*b^2*(backward b-backward a)=(b-a)^3 := by
  have f:=difference an bn
  rw [h,sub_self,mul_zero] at f
  have id : 2*a^2*b^2*(backward b-backward a)-(b-a)^3=(a+b)*((b-a)*(2*a^2*b^2-a-b)) := by
    unfold backward;field_simp;ring
  rw [←f,mul_zero] at id
  exact sub_eq_zero.mp id

theorem reciprocal_iff {a b : K} (an : a≠0) (bn : b≠0) (h : forward b=forward a) :
    backward b=backward a ↔ b=a := by
  constructor
  · intro j
    have e:=reciprocal_gap an bn h
    rw [j,sub_self,mul_zero] at e
    exact sub_eq_zero.mp (pow_eq_zero e.symm)
  · rintro rfl;rfl

/-- With r=b/a the off-diagonal curve has a single cubic equation in a. -/
theorem ratio_iff {a r : K} (an : a≠0) (rn : r≠0) (ne : r≠1) :
    forward (a*r)=forward a ↔ 2*r^2*a^3=r+1 := by
  rw [equal_iff an (mul_ne_zero an rn),or_iff_right (by
    intro eq;exact ne (mul_left_cancel₀ an (eq.trans (mul_one a).symm)))]
  constructor
  · intro h;apply mul_left_cancel₀ an;linear_combination h
  · intro h;linear_combination a*h

/-- All ordered pairs of distinct nonzero repeated roots with the same
forward trace; reverse-trace disagreement is guaranteed by reciprocal_iff. -/
noncomputable def collisions (p : ℕ) [Fact p.Prime] := (univ : Finset ((ZMod p)ˣ×(ZMod p)ˣ)).filter
  (fun t=> t.2≠t.1 ∧ forward (t.2:ZMod p)=forward (t.1:ZMod p))

private theorem ratio_eq {a b : Kˣ} (ne : b≠a) (h : forward (b:K)=forward (a:K)) :
    2*((b/a:Kˣ):K)^2*(a:K)^3=((b/a:Kˣ):K)+1 := by
  have nr : ((b/a:Kˣ):K)≠1:=fun e=>ne (div_eq_one.mp (Units.ext e : b/a=1))
  apply (ratio_iff a.ne_zero (b/a).ne_zero nr).mp
  simpa only [Units.val_div_eq_div_val,mul_div_cancel₀ _ a.ne_zero,mul_comm (a:K)] using h

/-- The ratio is a bijection from the ordered false pairs to the unit
ratios other than ±1. The proof only needs that cubing permutes the units. -/
theorem collision_count {p : ℕ} [Fact p.Prime] (po : 2<p) (mod3 : p%3=2) :
    (collisions p).card=p-3 := by
  have two : (2:ZMod p)≠0:=fun eq=>(Nat.not_dvd_of_pos_of_lt (by decide : 0<2) po)
    ((ZMod.natCast_zmod_eq_zero_iff_dvd 2 p).mp eq)
  have cop : (Nat.card (ZMod p)ˣ).Coprime 3 := by
    rw [Nat.card_units,Nat.card_eq_fintype_card,ZMod.card]
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  let I:=(univ : Finset (ZMod p)ˣ) \ {1,-1}
  let label (t : (ZMod p)ˣ×(ZMod p)ˣ):=t.2/t.1
  have data {t : (ZMod p)ˣ×(ZMod p)ˣ} (h : t∈collisions p) :
      label t≠1 ∧ 2*((label t: (ZMod p)ˣ):ZMod p)^2*(t.1:ZMod p)^3=(label t:ZMod p)+1 := by
    obtain ⟨ne,e⟩:=(mem_filter.mp h).2
    exact ⟨fun id=>ne (div_eq_one.mp id),ratio_eq ne e⟩
  have size : (collisions p).card=I.card := by
    apply card_bij (fun t _=>label t)
    · intro t h
      have ⟨nr,cube⟩:=data h
      apply mem_sdiff.mpr;refine ⟨mem_univ _,?_⟩
      simp only [mem_insert,mem_singleton];rintro (neg|neg)
      · exact nr neg
      · rw [neg] at cube
        simp only [Units.val_neg,Units.val_one,neg_add_cancel] at cube
        exact (mul_ne_zero (mul_ne_zero two (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
          (pow_ne_zero _ t.1.ne_zero)) cube
    · intro a ha b hb eq
      have ca:=(data ha).2
      have cb:=(data hb).2
      rw [eq] at ca
      have same:=mul_left_cancel₀ (mul_ne_zero two (pow_ne_zero _ (label b).ne_zero)) (ca.trans cb.symm)
      have left : a.1=b.1:=cop.pow_left_bijective.injective (Units.ext same)
      have right : a.2=b.2:=by
        change a.2/a.1=b.2/b.1 at eq
        rwa [left,div_left_inj] at eq
      exact Prod.ext left right
    · intro r hr
      have notMem:=(mem_sdiff.mp hr).2
      have nr : r≠1:=fun e=>notMem (by simp [e])
      have nminus : r≠ -1:=fun e=>notMem (by simp [e])
      have top : (r:ZMod p)+1≠0:=by
        intro e;apply nminus;apply Units.ext;change (r:ZMod p)= -1;linear_combination e
      have den:=mul_ne_zero two (pow_ne_zero 2 r.ne_zero)
      obtain ⟨a,ae⟩:=cop.pow_left_bijective.surjective (Units.mk0 (((r:ZMod p)+1)/(2*(r:ZMod p)^2)) (div_ne_zero top den))
      have cube : (a:ZMod p)^3=((r:ZMod p)+1)/(2*(r:ZMod p)^2):=congrArg Units.val ae
      have equation : 2*(r:ZMod p)^2*(a:ZMod p)^3=(r:ZMod p)+1:=by rw [mul_comm];exact (eq_div_iff den).mp cube
      refine ⟨(a,a*r),mem_filter.mpr ⟨mem_univ _,?_,?_⟩,?_⟩
      · intro same;exact nr (mul_left_cancel (same.trans (mul_one a).symm))
      · exact (ratio_iff a.ne_zero r.ne_zero (fun e=>nr (Units.ext e))).mpr equation
      · simp [label]
  have ne : (1:(ZMod p)ˣ)≠ -1:=by
    intro h;have eq:=congrArg Units.val h;change (1:ZMod p)= -1 at eq
    exact two (by linear_combination eq)
  rw [size,show I.card=_ from card_sdiff (subset_univ _),card_pair ne,card_univ,
    Fintype.card_units,ZMod.card]
  omega

end PrimeFactors.CubicSingleRepeated
