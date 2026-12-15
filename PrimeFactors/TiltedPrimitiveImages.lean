import PrimeFactors.TiltedResidues

/-! Primitive row coordinates eliminate the fixed points at a failed prime.
The full involution may have fixed points. We count its image on the
invariant subset of nonfixed digits, which contains all admissible digits. -/
namespace PrimeFactors.TiltedPrimitiveImages
open Finset TraceFoldedRight

/-- Write m=d*w, a=d*u and t=d*v. Primitivity is in the lattice basis
(1,s),(0,12m), hence refers to a and z, not to the two weights. -/
theorem primitive {d w r : ℕ} {u v s z : ℤ} (sq : Squarefree (d*w))
    (twelve : d.Coprime 12) (bad : r ∈ d.primeFactors)
    (line : (d:ℤ)*v = s*(d*u)+12*d*w*z) (prim : IsCoprime ((d:ℤ)*u) z) :
    ¬ (r:ℤ) ∣ v-s*u := by
  have rd := Nat.dvd_of_mem_primeFactors bad
  have cop : r.Coprime (12*w) :=
    (twelve.mul_right (Nat.coprime_of_squarefree_mul sq)).coprime_dvd_left rd
  have dn : (d:ℤ) ≠ 0 := by exact_mod_cast (Nat.mem_primeFactors.mp bad).2.2
  have eq : v-s*u = 12*(w:ℤ)*z := by
    apply mul_left_cancel₀ dn
    linear_combination line
  intro div
  rw [eq] at div
  have rz : (r:ℤ) ∣ z := by
    apply cop.isCoprime.dvd_of_dvd_mul_left
    simpa using div
  have ra := dvd_mul_of_dvd_left (show (r:ℤ) ∣ d by exact_mod_cast rd) u
  obtain ⟨x,y,h⟩ := prim
  have one : (r:ℤ) ∣ 1 := h ▸ dvd_add (dvd_mul_of_dvd_right ra x) (dvd_mul_of_dvd_right rz y)
  exact (Nat.prime_of_mem_primeFactors bad).not_dvd_one (by exact_mod_cast one)

/-- A primitive row cannot have a fixed digit after its content is removed. -/
theorem nonfixed {d w r : ℕ} {u v s z N j : ℤ} (sq : Squarefree (d*w))
    (twelve : d.Coprime 12) (bad : r ∈ d.primeFactors)
    (line : (d:ℤ)*v = s*(d*u)+12*d*w*z) (prim : IsCoprime ((d:ℤ)*u) z)
    (unit : IsCoprime (d:ℤ) N) (slope : (d:ℤ) ∣ s*N-j^2) :
    (u : ZMod r) * (j:ZMod r)^2 ≠ (↑(v*N) : ZMod r) := by
  have rd : (r:ℤ) ∣ d := by exact_mod_cast Nat.dvd_of_mem_primeFactors bad
  intro eq
  have div : (r:ℤ) ∣ v*N-u*j^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub,Int.cast_mul u,Int.cast_pow,eq,sub_self]
  apply primitive sq twelve bad line prim
  apply (unit.of_isCoprime_of_dvd_left rd).dvd_of_dvd_mul_right
  convert div.sub (dvd_mul_of_dvd_right (rd.trans slope) u) using 1
  ring

/-- Include all nonfixed digits even if the global direction selector
would not choose the same pair of weights at all of them. Here V includes N. -/
noncomputable def digits (r : ℕ) [NeZero r] (u V : ZMod r) :=
  univ.filter fun j : (ZMod r)ˣ => u * (j : ZMod r)^2 ≠ V

noncomputable def values (r : ℕ) [NeZero r] (u V : ZMod r) :=
  (digits r u V).image fun j : (ZMod r)ˣ => u * (j : ZMod r) + V * (↑j⁻¹ : ZMod r)

/-- On the nonfixed domain, orbits have size two whenever both coefficients
are units. If either coefficient is zero, retain the full unit bound. -/
theorem local_count {r : ℕ} [Fact r.Prime] (u v : ZMod r) :
    (values r u v).card ≤ if u*v=0 then r-1 else (r-1)/2 := by
  classical
  let S := digits r u v
  have size : S.card ≤ r-1 := by
    have h : (univ : Finset (ZMod r)ˣ).card = r-1 := by
      rw [card_univ,ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out (p:=r.Prime))]
    exact (card_le_card (subset_univ S)).trans_eq h
  split
  · exact card_image_le.trans size
  next nz =>
    let U := Units.mk0 u (left_ne_zero_of_mul nz)
    let V := Units.mk0 v (right_ne_zero_of_mul nz)
    let b := V / U
    let mate (j : (ZMod r)ˣ) := b / j
    letI : LinearOrder (ZMod r)ˣ :=
      LinearOrder.lift' (fun j => (j : ZMod r).val) fun _ _ h => Units.ext (ZMod.val_injective r h)
    have mem (j) : j ∈ S ↔ j ≠ mate j := by
      simp only [S,digits,mem_filter,mem_univ,true_and,ne_eq]
      apply not_congr
      change _ ↔ j = (V / U) / j
      rw [div_eq_mul_inv,div_eq_mul_inv,eq_mul_inv_iff_mul_eq,eq_mul_inv_iff_mul_eq,
        pow_two,mul_comm u]
      exact ⟨fun h => Units.ext h,fun h => congrArg Units.val h⟩
    have inv (j) (_ : j ∈ S) : mate (mate j)=j := div_div_cancel b j
    have stable (j) (hj : j ∈ S) : mate j ∈ S := by
      rw [mem,inv j hj]
      exact ((mem j).mp hj).symm
    let key (j : (ZMod r)ˣ) := u * (j : ZMod r) + v * (↑j⁻¹ : ZMod r)
    have same (j) (_ : j ∈ S) : key (mate j)=key j := by
      have h : U * mate j = V * j⁻¹ := by
        rw [show mate j = V / U * j⁻¹ from div_eq_mul_inv .., ←mul_assoc, mul_div_cancel]
      have g : V * (mate j)⁻¹ = U * j := by
        rw [show mate j = V / U / j from rfl, inv_div, ←mul_div_assoc, mul_div_div_cancel, mul_comm]
      change ((↑(U * mate j) : ZMod r) + ↑(V * (mate j)⁻¹)) = ↑(U * j) + ↑(V * j⁻¹)
      rw [h,g,add_comm]
    have cnt := orbit_count S mate stable inv
    have cnt' : 2*(representatives S mate).card = S.card := by
      refine cnt.trans ?_
      rw [Nat.add_eq_left,card_eq_zero]
      ext j
      simp [mem]
    have bound : (values r u v).card ≤ (representatives S mate).card := by
      change (S.image key).card ≤ _
      rw [← image_keys S mate key stable inv same]
      exact card_image_le
    omega

/-- Normalized labels of admissible lanes belong to the restricted image.
The slope and the primitive second coordinate may vary from lane to lane. -/
theorem local_value {r : ℕ} [Fact r.Prime] {d w : ℕ} {u v s z N j C : ℤ}
    (sq : Squarefree (d*w)) (twelve : d.Coprime 12) (bad : r ∈ d.primeFactors)
    (line : (d:ℤ)*v = s*(d*u)+12*d*w*z) (prim : IsCoprime ((d:ℤ)*u) z)
    (unit : IsCoprime (d:ℤ) N) (slope : (d:ℤ) ∣ s*N-j^2)
    (digit : (j:ZMod r) ≠ 0) (div : (d:ℤ) ∣ C)
    (lane : (d:ℤ)*r ∣ C*j-d*(u*j^2+v*N)) :
    ((C/d : ℤ) : ZMod r) ∈ values r u (v*N:ℤ) := by
  let J := Units.mk0 _ digit
  have good : J ∈ digits r u (v*N:ℤ) :=
    mem_filter.mpr ⟨mem_univ _,nonfixed sq twelve bad line prim unit slope⟩
  refine mem_image.mpr ⟨J,good,?_⟩
  have dn : (d:ℤ) ≠ 0 := by exact_mod_cast (Nat.mem_primeFactors.mp bad).2.2
  have clear : (r:ℤ) ∣ C/d*j-(u*j^2+v*N) := by
    apply (mul_dvd_mul_iff_left dn).mp
    rw [mul_sub, ←mul_assoc, Int.mul_ediv_cancel' div]
    exact lane
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr clear
  rw [Int.cast_sub,Int.cast_mul (C/d),Int.cast_add,Int.cast_mul u,Int.cast_pow] at e
  apply mul_right_cancel₀ digit
  change (_ + (↑(v*N):ZMod r) * (↑J⁻¹ : ZMod r)) * (J:ZMod r) = _
  rw [add_mul, mul_assoc (↑(v*N):ZMod r), Units.inv_mul, mul_one]
  change ((u:ZMod r) * j) * j + (↑(v*N):ZMod r) = _
  linear_combination -e

/-- At every odd prime the two polynomial weights are now both (r-1)/2.
When u or v is zero modulo r, the full r-1 bound is still needed. -/
def cap (u v : ℤ) (r : ℕ) := if (r:ℤ) ∣ u*v then r-1 else (r-1)/2

/-- Count distinct labels for fixed reduced weights and a fixed class
modulo B. The application takes B = 24*w². As in TiltedResidues.records,
the CRT code stores the normalized label at every prime in the content. -/
theorem records {d w : ℕ} (sq : Squarefree (d*w)) (twelve : d.Coprime 12)
    {B C₀ u v N : ℤ} (unit : IsCoprime (d:ℤ) N) (cop : IsCoprime B (d:ℤ))
    (R : Finset ℤ) (bounds : ∀ C ∈ R, 0 ≤ C ∧ C < B*d^2)
    (common : ∀ C ∈ R, (d:ℤ) ∣ C ∧ B ∣ C-C₀)
    (admit : ∀ C ∈ R, ∀ r ∈ d.primeFactors, ∃ j s z : ℤ,
      (d:ℤ)*v = s*(d*u)+12*d*w*z ∧ IsCoprime ((d:ℤ)*u) z ∧ (d:ℤ) ∣ s*N-j^2 ∧
      (j : ZMod r) ≠ 0 ∧ (d:ℤ)*r ∣ C*j-d*(u*j^2+v*N)) :
    R.card ≤ ∏ r ∈ d.primeFactors, cap u v r := by
  classical
  have sf : Squarefree d := fun x hx => sq x (hx.trans (dvd_mul_right _ _))
  letI fact (i : ↥d.primeFactors) : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
  let Y (i : ↥d.primeFactors) := values i.val u (v*N:ℤ)
  have mem (C : ↥R) (i : ↥d.primeFactors) : ((C.val/d:ℤ) : ZMod i.val) ∈ Y i := by
    obtain ⟨j,s,z,line,prim,slope,hj,h⟩ := admit C.val C.property i.val i.property
    exact local_value sq twelve i.property line prim unit slope hj (common _ C.property).1 h
  let code (C : ↥R) (i : ↥d.primeFactors) : ↥(Y i) := ⟨_,mem C i⟩
  have inj : Function.Injective code := by
    intro x y he
    have div : (d : ℤ) ∣ y.val/d-x.val/d := by
      nth_rw 1 [←Nat.prod_primeFactors_of_squarefree sf]
      rw [Nat.cast_prod]
      apply prod_dvd_of_coprime
      · intro l hl k hk ne
        exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hl)
          (Nat.prime_of_mem_primeFactors hk)).mpr ne).isCoprime
      · intro r hr
        have h : ((x.val/d:ℤ) : ZMod r) = ((y.val/d:ℤ) : ZMod r) :=
          congrArg Subtype.val (congrFun he ⟨r,hr⟩)
        exact Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp h)
    have hx := common x x.property
    have hy := common y y.property
    have eq : x.val ≡ y.val [ZMOD B*d^2] := by
      apply Int.modEq_iff_dvd.mpr
      apply cop.pow_right.mul_dvd
      · convert hy.2.sub hx.2 using 1; ring
      · have dbl := mul_dvd_mul_left (d:ℤ) div
        rwa [←pow_two, mul_sub, Int.mul_ediv_cancel' hy.1, Int.mul_ediv_cancel' hx.1] at dbl
    apply Subtype.ext
    unfold Int.ModEq at eq
    rwa [Int.emod_eq_of_lt (bounds _ x.property).1 (bounds _ x.property).2,
         Int.emod_eq_of_lt (bounds _ y.property).1 (bounds _ y.property).2] at eq
  have cnt := Fintype.card_le_of_injective code inj
  rw [Fintype.card_coe,Fintype.card_pi] at cnt
  apply cnt.trans
  rw [←prod_attach d.primeFactors]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro i _
  rw [Fintype.card_coe]
  have rd : (i.val:ℤ) ∣ d := by exact_mod_cast Nat.dvd_of_mem_primeFactors i.property
  have iff' : (i.val:ℤ) ∣ u*v*N ↔ (i.val:ℤ) ∣ u*v :=
    ⟨(unit.of_isCoprime_of_dvd_left rd).dvd_of_dvd_mul_right,
      fun h => dvd_mul_of_dvd_left h N⟩
  have h := local_count (r:=i.val) (u:ZMod i.val) (↑(v*N):ZMod i.val)
  simpa only [cap, ←Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd,←mul_assoc,iff'] using h

end PrimeFactors.TiltedPrimitiveImages
