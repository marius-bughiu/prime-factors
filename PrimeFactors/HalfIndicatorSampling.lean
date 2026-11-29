import PrimeFactors.HalfIndicatorKernel
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Nat.Periodic

/-! # Sampling two-column half indicators and compressing their readings

The derivative criterion applies to any binary profile on an additive
group. Its subgroup K specifies the shifts that are allowed to remain
indistinguishable at fixed sum. The cubic sketch preserves unordered
two-label data over a field of characteristic two. -/

namespace PrimeFactors.HalfIndicatorSampling

open Finset
abbrev Bit := ZMod 2

private theorem four_bits (a b c e : Bit) : a+e=b+c ↔ a+b=c+e := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;> decide

/-- At fixed public sum, two pair readings agree exactly when a translated
first derivative agrees at every sampled position. Taking K={0,M} in the
cyclic group of order 2M identifies the permitted antipodal shifts. -/
theorem derivative_criterion {G : Type*} [AddCommGroup G] (K : AddSubgroup G)
    (f : G → Bit) (J : Set G) :
    (∀ a b c e : G, a+b=c+e →
      (∀ j∈J, f (a+j)+f (b+j)=f (c+j)+f (e+j)) → c-a∈K ∨ e-a∈K) ↔
    (∀ u : G, u∉K → ∀ x y : G,
      (∀ j∈J, f (x+j)+f (x+u+j)=f (y+j)+f (y+u+j)) → y-x∈K) := by
  constructor
  · intro separation u nonzero x y equal
    have words (j : G) (hj : j∈J) :=
      (four_bits (f (x+j)) (f (x+u+j)) (f (y+j)) (f (y+u+j))).mpr (equal j hj)
    have cases := separation x (y+u) (x+u) y (by abel) words
    exact cases.resolve_left (by simpa using nonzero)
  · intro separation a b c e summed words
    by_cases first : c-a∈K
    · exact Or.inl first
    · right
      apply separation (c-a) first a e
      intro j hj
      have eq := (four_bits (f (a+j)) (f (c+j)) (f (e+j)) (f (b+j))).mp (words j hj)
      rwa [show a+(c-a)=c by abel,show e+(c-a)=b by rw [←add_sub_cancel_left a b, summed]; abel]

/-- Summing a binary first derivative along the fundamental interval leaves
just the two boundary values. An antipodal profile therefore gives one. -/
theorem derivative_parity (f : ℕ → Bit) (m : ℕ) :
    ∑ i∈range m,(f i+f (i+1))=f 0+f m := by
  induction m with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ m ih =>
    rw [sum_range_succ,ih]
    rw [show f 0+f m+(f m+f (m+1))=f 0+(f m+f m)+f (m+1) by abel,
      CharTwo.add_self_eq_zero,add_zero]

noncomputable def sign (b : Bit) : ℤ := if b=0 then 1 else -1

private theorem sign_flip (b : Bit) : sign (b+1) = -sign b := by
  fin_cases b <;> decide

/-- An unbalanced derivative cannot have |G|=2^t distinct t-bit samples:
a complete binary cube is balanced in every coordinate. This is stronger
than the usual counting bound for fixed samplers. -/
theorem strict_sample_count {G : Type*} [Fintype G] [AddCommGroup G] {t : ℕ}
    (j : Fin t → G) (first : Fin t) (D : G → Bit)
    (unbalanced : ∑ x,sign (D x) ≠ 0)
    (inj : Function.Injective (fun x : G => fun i : Fin t => D (x+j i))) :
    Fintype.card G<2^t := by
  let word (x : G) (i : Fin t) := D (x+j i)
  have card : Fintype.card (Fin t → Bit)=2^t := by simp [Fintype.card_fun,ZMod.card]
  have bound := Fintype.card_le_of_injective word inj
  rw [card] at bound
  apply lt_of_le_of_ne bound
  intro exactSize
  let e := Equiv.ofBijective word
    ((Fintype.bijective_iff_injective_and_card word).mpr ⟨inj,exactSize.trans card.symm⟩)
  let flip := Equiv.addRight (fun _ : Fin t => (1:Bit))
  have cancel := Equiv.sum_comp flip (fun w : Fin t → Bit => sign (w first))
  change (∑ w : Fin t → Bit,sign (w first+1))=∑ w : Fin t → Bit,sign (w first) at cancel
  simp_rw [sign_flip,Finset.sum_neg_distrib] at cancel
  have zero : ∑ w : Fin t → Bit,sign (w first)=0 := by omega
  have total := e.sum_comp (fun w => sign (w first))
  change (∑ x : G,sign (D (x+j first)))=_ at total
  have translate : (∑ x : G,sign (D (x+j first)))=∑ x : G,sign (D x) :=
    Equiv.sum_comp (Equiv.addRight (j first)) (fun x : G => sign (D x))
  exact unbalanced (translate.symm.trans (total.trans zero))

private theorem unbalanced_of_odd {A : Type*} [Fintype A] (D : A → Bit)
    (four : 4∣Fintype.card A) (odd : ∑ x,D x=1) : ∑ x,sign (D x)≠0 := by
  let weight (b : Bit) : ℕ := if b=0 then 0 else 1
  have wt (b : Bit) : (weight b:Bit)=b := by fin_cases b <;> decide
  have sg (b : Bit) : sign b=(1:ℤ)-2*(weight b:ℤ) := by fin_cases b <;> decide
  let w := ∑ x,weight (D x)
  have cast : (w:Bit)=1 := by simpa only [w,Nat.cast_sum,wt] using odd
  have mod := (ZMod.natCast_eq_natCast_iff w 1 2).mp cast
  change w%2=1 at mod
  have total : ∑ x,sign (D x)=(Fintype.card A:ℤ)-2*(w:ℤ) := by
    simp only [sg,sum_sub_distrib,←mul_sum]
    simp [w]
  obtain ⟨k,h⟩ := four
  omega

/-- At any period divisible by four, separating all translates of the
first derivative of a flipping half profile strictly exceeds the ordinary
binary counting bound in the case of a full cube. -/
theorem half_sample_count {m t : ℕ} [NeZero m] (four : 4∣m) (f : ℕ → Bit)
    (anti : f m=f 0+1) (j : Fin t → Fin m) (first : Fin t)
    (inj : Function.Injective (fun (x : Fin m) (i : Fin t) =>
      f (x+j i).val+f ((x+j i).val+1))) : m<2^t := by
  let D (x : Fin m) := f x.val+f (x.val+1)
  have odd : ∑ x,D x=1 := by
    rw [show (∑ x,D x)=∑ i∈range m,(f i+f (i+1)) from Fin.sum_univ_eq_sum_range (fun i => f i+f (i+1)) m,
      derivative_parity,anti,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
  simpa only [Fintype.card_fin] using strict_sample_count j first D
    (unbalanced_of_odd D (by simpa only [Fintype.card_fin] using four) odd) inj

/-- A two-label code over any characteristic-two field. Two sums of field
elements encode either a repeated label or one specific unordered pair.
A separate orientation bit distinguishes the two constant signatures. -/
theorem cubic_pairs {F : Type*} [Field F] [CharP F 2] (a b c e : F) :
    (a+b=c+e ∧ a^3+b^3=c^3+e^3) ↔
      ((a=b ∧ c=e) ∨ (a=c ∧ b=e) ∨ (a=e ∧ b=c)) := by
  have cube (x y : F) : (x+y)^3=x^3+y^3+(x+y)*(x*y) := by
    rw [pow_succ,CharTwo.add_sq]
    ring
  constructor
  · rintro ⟨sum,cubes⟩
    by_cases z : a+b=0
    · left
      exact ⟨sub_eq_zero.mp (by rwa [CharTwo.sub_eq_add]),
        sub_eq_zero.mp (by rw [CharTwo.sub_eq_add,←sum,z])⟩
    · have eq : (a+b)*(a*b)=(a+b)*(c*e) := by
        apply add_left_cancel (a:=a^3+b^3)
        conv_rhs => rw [cubes,sum,←cube]
        rw [←cube,sum]
      have prod := mul_left_cancel₀ z eq
      have root : (a-c)*(a-e)=0 := by
        calc
          _ = a^2-a*(c+e)+c*e := by ring
          _ = 0 := by rw [←sum,←prod]; ring
      rcases mul_eq_zero.mp root with l|r
      · have ac := sub_eq_zero.mp l
        exact Or.inr (Or.inl ⟨ac,add_left_cancel (ac ▸ sum)⟩)
      · have ae := sub_eq_zero.mp r
        exact Or.inr (Or.inr ⟨ae,add_left_cancel (a:=e) (by simpa only [ae,add_comm c e] using sum)⟩)
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · simp [CharTwo.add_self_eq_zero]
    · exact ⟨rfl,rfl⟩
    · exact ⟨add_comm ..,add_comm ..⟩

/-- Every linear sketch of normalized labels factors linearly through any
injective raw reading map. The existence of the linear combination says
nothing about the cost of acquiring those readings. -/
theorem sketch_from_readings {V W T : Type*} [AddCommGroup V] [Module Bit V]
    [AddCommGroup W] [Module Bit W] [AddCommGroup T] [Module Bit T]
    (read : V →ₗ[Bit] W) (inj : Function.Injective read) (sketch : V →ₗ[Bit] T) :
    ∃ combine : W →ₗ[Bit] T, combine.comp read=sketch := by
  obtain ⟨recover,h⟩ := read.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  exact ⟨sketch.comp recover,by rw [LinearMap.comp_assoc,h,LinearMap.comp_id]⟩

/-- The raw affine readings at M+1 consecutive power positions. -/
noncomputable def raw (d : ℕ) (f : ℕ → Bit) :
    (Bit × (Fin (2^d) → Bit)) →ₗ[Bit] (Fin (2^d+1) → Bit) where
  toFun z j := z.1+∑ i : Fin (2^d),z.2 i*f (j.val+i.val)
  map_add' a b := by
    ext j
    change a.1+b.1+∑ i : Fin (2^d),(a.2 i+b.2 i)*f (j.val+i.val)=
      (a.1+∑ i : Fin (2^d),a.2 i*f (j.val+i.val))+(b.1+∑ i : Fin (2^d),b.2 i*f (j.val+i.val))
    simp only [add_mul,sum_add_distrib]
    abel
  map_smul' t a := by
    ext j
    change t*a.1+∑ i : Fin (2^d),(t*a.2 i)*f (j.val+i.val)=
      t*(a.1+∑ i : Fin (2^d),a.2 i*f (j.val+i.val))
    simp only [mul_add,mul_sum,mul_assoc]

/-- The actual M+1 raw coordinates admit linear recovery of the whole
normalized coefficient vector and its orientation. -/
theorem raw_injective (d : ℕ) (f : ℕ → Bit) (anti : ∀ x, f (x+2^d)=f x+1) :
    Function.Injective (raw d f) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  rintro ⟨s,v⟩ z
  let m := 2^d
  let coef (i : ℕ) := v (i : Fin (2^d))
  let row (x : ℕ) := s+HalfIndicatorKernel.observe m f coef x
  have eq (j : Fin (m+1)) : row j.val=raw d f (s,v) j := by
    change s+∑ i∈range (2^d),coef i*f (j.val+i)=s+∑ i : Fin (2^d),v i*f (j.val+i.val)
    rw [←Fin.sum_univ_eq_sum_range (fun i => coef i*f (j.val+i))]
    simp [coef]
  have zeros (x : ℕ) (upper : x≤m) : row x=0 := by
    rw [eq ⟨x,by omega⟩,z]; rfl
  have next (x : ℕ) : row (x+m)=row x+∑ i∈range m,coef i := by
    dsimp only [row]
    rw [HalfIndicatorKernel.antipodal_reading _ _ _ _ anti]
    abel
  have get := next 0
  simp only [zero_add,zeros 0 (Nat.zero_le _),zeros m le_rfl] at get
  have period : Function.Periodic row m := fun x => by rw [next,←get,add_zero]
  have all (x : ℕ) : row x=0 := (period.map_mod_nat x).symm.trans
    (zeros _ (Nat.le_of_lt (Nat.mod_lt _ (by dsimp [m]; positivity))))
  obtain ⟨sz,vz⟩ := HalfIndicatorKernel.independent d f coef s anti all
  apply Prod.ext sz
  funext i
  simpa [coef] using vz i.val i.isLt

/-- Extending M readings of even-weight inputs by duplicating row zero
provides the M+1st row without an additional reading. -/
noncomputable def repeat_first (d : ℕ) :
    (Fin (2^d) → Bit) →ₗ[Bit] (Fin (2^d+1) → Bit) where
  toFun v j := v (j.val : Fin (2^d))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Every linear sketch of the normalized input has an implementation
as a linear combination of only M raw entries on even-weight inputs. -/
theorem even_weight_sketch {T : Type*} [AddCommGroup T] [Module Bit T]
    (d : ℕ) (f : ℕ → Bit) (anti : ∀ x, f (x+2^d)=f x+1)
    (sketch : (Bit × (Fin (2^d) → Bit)) →ₗ[Bit] T) :
    ∃ combine : (Fin (2^d) → Bit) →ₗ[Bit] T, ∀ s v, (∑ i,v i)=0 →
      combine (fun j => raw d f (s,v) j.castSucc)=sketch (s,v) := by
  obtain ⟨combine,correct⟩ := sketch_from_readings (raw d f) (raw_injective d f anti) sketch
  refine ⟨combine.comp (repeat_first d),fun s v even => ?_⟩
  have agree : repeat_first d (fun j => raw d f (s,v) j.castSucc)=raw d f (s,v) := by
    funext j
    by_cases low : j.val<2^d
    · change s+∑ i : Fin (2^d),v i*f (j.val%(2^d)+i.val)=s+∑ i : Fin (2^d),v i*f (j.val+i.val)
      rw [Nat.mod_eq_of_lt low]
    · have endpoint : j.val=2^d := by omega
      change s+∑ i : Fin (2^d),v i*f (j.val%(2^d)+i.val)=s+∑ i : Fin (2^d),v i*f (j.val+i.val)
      rw [endpoint,Nat.mod_self,add_right_inj]
      simp only [zero_add]
      simp_rw [Nat.add_comm (2^d) _,anti,mul_add,mul_one,sum_add_distrib,even,add_zero]
  change combine (repeat_first d _)=_
  rw [agree]
  exact LinearMap.congr_fun correct (s,v)

/-- A linear combination of the M raw pair readings returns the
orientation and the two field sums used in cubic_pairs. Giving each of M
labels a distinct element of a field of 2^d elements uses 2d+1 output
bits. -/
theorem cubic_sketch {F : Type*} [Field F] [CharP F 2] [Module Bit F]
    (d : ℕ) (f : ℕ → Bit) (anti : ∀ x, f (x+2^d)=f x+1) (label : Fin (2^d) → F) :
    ∃ combine : (Fin (2^d) → Bit) →ₗ[Bit] (Bit × F × F),
      ∀ s v, (∑ i,v i)=0 → combine (fun j => raw d f (s,v) j.castSucc)=
        (s,∑ i,v i • label i,∑ i,v i • (label i)^3) := by
  let sumL (g : Fin (2^d) → F) : (Fin (2^d) → Bit) →ₗ[Bit] F :=
    { toFun := fun v => ∑ i,v i • g i
      map_add' := fun a b => by simp only [Pi.add_apply,add_smul,sum_add_distrib]
      map_smul' := fun r a => by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,smul_sum,RingHom.id_apply] }
  let sketch := (LinearMap.fst Bit Bit (Fin (2^d) → Bit)).prod
    (((sumL label).prod (sumL (fun i => label i ^ 3))).comp (LinearMap.snd Bit Bit (Fin (2^d) → Bit)))
  exact even_weight_sketch d f anti sketch

/-- A finite list of nonzero integer comparisons can all be preserved by
one scalar with nonnegative integer weights. The total weight is bounded
by the number of comparisons. This is a precision bound independent of
the number of coordinates, with the input coordinates supplied. -/
theorem integer_weights {I : Type*} (n : ℕ) (rows : Finset I) (a : I → ℕ → ℤ)
    (different : ∀ r∈rows, ∃ j<n, a r j≠0) :
    ∃ w : ℕ → ℕ, (∑ j∈range n,w j)≤rows.card ∧
      ∀ r∈rows, ∑ j∈range n,(w j:ℤ)*a r j≠0 := by
  classical
  induction n generalizing rows with
  | zero =>
    refine ⟨fun _ => 0,by simp,fun r hr => ?_⟩
    obtain ⟨_,no,_⟩ := different r hr
    omega
  | succ n ih =>
    let early := rows.filter (fun r => a r n=0)
    let late := rows \ early
    have sub : early ⊆ rows := filter_subset _ _
    obtain ⟨w,budget,good⟩ := ih early (by
      intro r hr
      obtain ⟨j,small,h⟩ := different r (sub hr)
      have old := (mem_filter.mp hr).2
      have below : j<n := by
        by_contra! e
        have eq : j=n := by omega
        exact h (eq ▸ old)
      exact ⟨j,below,h⟩)
    let base (r : I) := ∑ j∈range n,(w j:ℤ)*a r j
    let root (r : I) := if h : ∃ k : ℕ, base r+(k:ℤ)*a r n=0 then h.choose else 0
    have room : (late.image root).card<(range (late.card+1)).card := by
      rw [card_range]
      exact Nat.lt_succ_of_le card_image_le
    obtain ⟨k,fit,free⟩ := exists_mem_not_mem_of_card_lt_card room
    let v (j : ℕ) := if j=n then k else w j
    have low {j : ℕ} (small : j<n) : v j=w j := if_neg (Nat.ne_of_lt small)
    have last : v n=k := if_pos rfl
    have size := card_sdiff_add_card_eq_card sub
    have fitK := mem_range.mp fit
    refine ⟨v,?_,?_⟩
    · rw [sum_range_succ,last,sum_congr rfl (fun j hj => low (mem_range.mp hj))]
      change late.card+early.card=rows.card at size
      omega
    · intro r hr fail
      rw [sum_range_succ,last,sum_congr rfl (fun j hj =>
        show (v j:ℤ)*a r j=(w j:ℤ)*a r j by rw [low (mem_range.mp hj)])] at fail
      by_cases endZero : a r n=0
      · exact good r (mem_filter.mpr ⟨hr,endZero⟩) (by simpa [endZero] using fail)
      · have witness : ∃ b : ℕ,base r+(b:ℤ)*a r n=0 := ⟨k,fail⟩
        have only : root r=k := by
          have f := witness.choose_spec
          dsimp only [root]
          rw [dif_pos witness]
          exact_mod_cast mul_right_cancel₀ endZero (add_left_cancel (f.trans fail.symm))
        have hl : r∈late := mem_sdiff.mpr ⟨hr,fun h => endZero (mem_filter.mp h).2⟩
        exact free (mem_image.mpr ⟨r,hl,only⟩)

end PrimeFactors.HalfIndicatorSampling
