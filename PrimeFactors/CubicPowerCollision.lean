import PrimeFactors.CubicPowerImageFibers

/-! Ordered collisions between genuinely distinct coefficient inputs. -/
namespace PrimeFactors.CubicPowerCollision

open Finset CubicIrreducibleFamily CubicPowerImage CubicPowerImageFibers CubicPowerImageTorus
open CubicIrreducibleFamilyCount CubicPowerPermutation
open scoped Classical

variable {A B : Type*} [Fintype A] [Fintype B]

noncomputable def bin (f : A → B) (r : B) : Finset A := univ.filter (fun x => f x = r)

noncomputable def different (f : A → B) : Finset (A × A) :=
  univ.offDiag.filter (fun z => f z.1 = f z.2)

omit [Fintype B] in
theorem mem_different {f : A → B} {x y : A} : (x,y) ∈ different f ↔ x ≠ y ∧ f x = f y := by
  simp [different]

theorem factorial_moment (f : A → B) :
    (different f).card = ∑ r : B, (bin f r).card * ((bin f r).card - 1) := by
  have eq : different f = univ.biUnion (fun r => (bin f r).offDiag) := by
    ext ⟨x,y⟩
    simp only [mem_different,mem_biUnion,mem_univ,true_and,mem_offDiag,bin,mem_filter]
    constructor
    · rintro ⟨ne,same⟩
      exact ⟨f y,same,rfl,ne⟩
    · rintro ⟨r,hx,hy,ne⟩
      exact ⟨ne,hx.trans hy.symm⟩
  have dis : (↑(univ : Finset B) : Set B).PairwiseDisjoint (fun r => (bin f r).offDiag) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro z hi hj
    exact ne (((mem_filter.mp (mem_offDiag.mp hi).1).2).symm.trans (mem_filter.mp (mem_offDiag.mp hj).1).2)
  rw [eq,card_biUnion dis]
  simp only [offDiag_card,Nat.mul_sub,Nat.mul_one]

theorem total (f : A → B) : ∑ r : B, (bin f r).card = Fintype.card A := by
  simpa only [bin,card_univ] using
    (card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=f) (fun _ _ => mem_univ _)).symm

theorem upper (f : A → B) {m : ℕ} (cap : ∀ r, (bin f r).card ≤ m) :
    (different f).card ≤ Fintype.card A * (m-1) := by
  rw [factorial_moment,←total f,sum_mul]
  exact sum_le_sum fun r _ => Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (cap r) 1)

omit [Fintype B] in
theorem inj_zero (f : A → B) (inj : Function.Injective f) : (different f).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_not_mem.mpr
  rintro ⟨x,y⟩ mem
  exact (mem_different.mp mem).1 (inj (mem_different.mp mem).2)

variable {p q : ℕ} [Fact p.Prime]

private theorem bin_eq (r : Row p) : bin (powerRow q) r = fiber q r := by
  ext s
  simp only [bin,fiber,mem_filter,mem_univ,true_and]

private theorem zero_fiber {r : Row p} (no : r∉imageRows p q) : (fiber q r).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_not_mem.mpr
  intro s h
  exact no (mem_image.mpr ⟨_,mem_univ s,(mem_filter.mp h).2⟩)

private theorem ordinary_levels (qp : q.Prime) (large : 3<q) (qm : q∣M p) (co : q.Coprime (p^2-1))
    (r : Row p) (no : r∉subsetRows p (M p/q)) :
    (fiber q r).card=0 ∨ (fiber q r).card=1 ∨ (fiber q r).card=(q+2)/3 := by
  by_cases ir : r∈family p
  · exact Or.inl (zero_fiber (fun h => no ((irreducible_iff qp qm ir).mp h)))
  · by_cases tr : Triple r
    · exact Or.inr (Or.inr (triple_fiber qp large qm co tr).1)
    · exact Or.inr (Or.inl (ordinary_fiber co ir tr))

theorem local_cap (qp : q.Prime) (large : 3<q) (qm : q∣M p) (co : q.Coprime (p^2-1))
    (r : Row p) : (fiber q r).card ≤ q := by
  by_cases h : r∈subsetRows p (M p/q)
  · exact (irreducible_fiber qp qm h).le
  · rcases ordinary_levels qp large qm co r h with e|e|e <;> omega

/-- The second factorial moment counts each ordered pair of distinct rows once.
The scalar contributions are accounted for through the total image deficit. -/
theorem local_exact (qp : q.Prime) (large : 3<q) (qm : q∣M p) (co : q.Coprime (p^2-1)) :
    (different (powerRow (p:=p) q)).card =
      ((M p/q-baseSize p)/3) * ((q-(q+2)/3)*(q-1)) + ((M p-M p/q)/3)*((q+2)/3) := by
  let f := powerRow (p:=p) q
  let k := (q+2)/3
  let I := subsetRows p (M p/q)
  let n := fun r : Row p => (fiber q r).card
  let extra := fun r : Row p => n r - 1
  have kp : 0<k := by dsimp [k];omega
  have kq : k≤q := by dsimp [k];omega
  have term (r : Row p) : n r*(n r-1) = (if r∈I then (q-k)*(q-1) else 0) + extra r*k := by
    by_cases h : r∈I
    · rw [if_pos h]
      have hq : n r=q := irreducible_fiber qp qm h
      dsimp only [extra];rw [hq]
      rw [←Nat.sub_add_cancel kq] at hq
      have add := Nat.sub_add_cancel kq
      nlinarith only [congrArg (·*(q-1)) add]
    · rw [if_neg h,zero_add]
      rcases ordinary_levels qp large qm co r h with e|e|e <;> change n r=_ at e <;>
        dsimp only [extra] <;> rw [e] <;> simp [k,Nat.mul_comm]
  have deficit : (∑r,extra r) = p^2-(imageRows p q).card := by
    have totals := total f
    dsimp only [f] at totals
    simp_rw [bin_eq] at totals
    change (∑ r, n r) = _ at totals
    simp only [Fintype.card_prod,ZMod.card,←sq] at totals
    have each (r : Row p) : n r = extra r + (if r∈imageRows p q then 1 else 0) := by
      by_cases h : r∈imageRows p q
      · obtain ⟨s,_,eq⟩:=mem_image.mp h
        have pos : 0<n r:=card_pos.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,eq⟩⟩
        rw [if_pos h];change n r=n r-1+1;omega
      · rw [if_neg h];change n r = n r-1+0
        have z : n r=0:=zero_fiber h
        simp [z]
    rw [sum_congr rfl (fun r _=>each r)] at totals
    rw [sum_add_distrib] at totals
    simp only [sum_ite_mem,univ_inter,sum_const,Nat.nsmul_eq_mul,mul_one] at totals
    omega
  have hn := subset_count (Nat.div_pos (Nat.le_of_dvd (by unfold M;omega) qm) qp.pos)
    (Nat.div_dvd_of_dvd qm) (base_div_quotient qp large qm)
  have size : I.card=(M p/q-baseSize p)/3:=by dsimp only [I];omega
  rw [factorial_moment]
  simp_rw [bin_eq]
  change (∑r,n r*(n r-1))=_
  rw [sum_congr rfl (fun r _=>term r),sum_add_distrib,←sum_mul]
  simp only [sum_ite_mem,univ_inter,sum_const,Nat.nsmul_eq_mul]
  rw [size,deficit,loss qp large qm co]
omit [Fact p.Prime] in
/-- A prime above 3 dividing the norm-one group order is 1 modulo 3. -/
theorem exponent_mod_three (qp : q.Prime) (large : 3<q) (qm : q∣M p) : 3∣q-1 := by
  letI : Fact q.Prime:=⟨qp⟩
  let x : ZMod q:=p
  have root : x^2+x+1=0:=by
    have :=(ZMod.natCast_zmod_eq_zero_iff_dvd (M p) q).mpr qm
    simpa [M,x] using this
  have nonzero : x≠0:=by intro eq;simp [eq] at root
  have cube : x^3=1:=by linear_combination (x-1)*root
  have nontriv : x≠1:=by
    intro eq
    have zero : ((3:ℕ):ZMod q)=0:=by rw [eq] at root;norm_num at root ⊢;linear_combination root
    have div:=(ZMod.natCast_zmod_eq_zero_iff_dvd 3 q).mp zero
    have :=Nat.le_of_dvd (by decide : 0<3) div
    omega
  rw [←orderOf_eq_prime (p:=3) cube nontriv]
  exact ZMod.orderOf_dvd_card_sub_one nonzero

/-- A division-free closed form for the ordered local collision count. -/
theorem local_polynomial (qp : q.Prime) (large : 3<q) (qm : q∣M p) (co : q.Coprime (p^2-1)) :
    9*(different (powerRow (p:=p) q)).card + 2*baseSize p*(q-1)^2 = 3*M p*(q-1) := by
  let g:=baseSize p
  let d:=M p/q
  let A:=(d-g)/3
  obtain ⟨u,hu⟩:=exponent_mod_three qp large qm
  have qu : q=3*u+1:=by omega
  have ku : (q+2)/3=u+1:=by omega
  have su : q-(q+2)/3=2*u:=by omega
  have md : M p=q*d:=(Nat.mul_div_cancel' qm).symm
  have de : d=3*A+g:=by
    have dp : 0<d:=Nat.div_pos (Nat.le_of_dvd (by unfold M;omega) qm) qp.pos
    have bd:=base_div_quotient qp large qm
    have dg : g≤d:=Nat.le_of_dvd dp bd
    have h:=subset_count dp (Nat.div_dvd_of_dvd qm) bd
    change 3*_ = d-g at h
    dsimp only [A];omega
  have du : (M p-d)/3=u*d:=by
    have eq : M p=3*(u*d)+d:=by rw [md,qu];ring
    omega
  rw [local_exact qp large qm co]
  change 9*(A*((q-(q+2)/3)*(q-1))+(M p-d)/3*((q+2)/3))+2*g*(q-1)^2=3*M p*(q-1)
  rw [su,ku,hu,du,md,qu,de]
  ring

/-- In characteristic at least three, the closed form is smaller than
half the bound obtained by using only the maximum fiber. -/
theorem local_half (largeP : 3≤p) (qp : q.Prime) (large : 3<q) (qm : q∣M p)
    (co : q.Coprime (p^2-1)) :
    2*(different (powerRow (p:=p) q)).card ≤ p^2*(q-1) := by
  have h:=local_polynomial qp large qm co
  have cap : 2*M p≤3*p^2 := by unfold M;nlinarith [Nat.zero_le ((p-3)^2)]
  have scale:=Nat.mul_le_mul_right (q-1) cap
  nlinarith only [h,scale,Nat.zero_le (2*baseSize p*(q-1)^2)]

end PrimeFactors.CubicPowerCollision
