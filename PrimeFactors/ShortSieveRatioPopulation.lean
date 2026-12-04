import PrimeFactors.DegenerateCosetWindow
import PrimeFactors.OddGridFlatCounts

/-! # Disjoint primitive signed directions force many degenerate optimal rows

The finite result counts unit lanes modulo 7T. It applies to any supplied
finite menu of small primitive directions with a unit root modulo T.
It makes no character-sum or asymptotic assumption. -/
namespace PrimeFactors.ShortSieveRatioPopulation
open Finset QuadraticCollisionRows

def SmallPair (D E : ℤ) (w : ℤ × ℤ) : Prop :=
  0<w.1 ∧ w.1≤D ∧ w.2≠0 ∧ |w.2|≤E ∧ IsCoprime w.1 w.2

private theorem scale {d e a t : ℤ} (dp : 0<d) (primitive : IsCoprime d e)
    (collinear : d*t=a*e) : ∃ k : ℤ, a=d*k ∧ t=e*k := by
  obtain ⟨k,hk⟩ := primitive.dvd_of_dvd_mul_right (show d∣a*e from ⟨t,collinear.symm⟩)
  refine ⟨k,hk,?_⟩
  apply mul_left_cancel₀ dp.ne' (a:=d)
  rw [collinear,hk]; ring

/-- Equality of residues in the narrow rectangle implies equality of the
signed primitive pairs already at modulus T, prior to lifting to seven. -/
theorem disjoint_ratios {T N j D E : ℤ} {w v : ℤ × ℤ}
    (unit : IsCoprime T N) (area : 2*D*E<T)
    (wp : SmallPair D E w) (vp : SmallPair D E v)
    (wm : T∣w.1*j^2-w.2*N) (vm : T∣v.1*j^2-v.2*N) : w=v := by
  obtain ⟨wd,wb,_,we,wc⟩ := wp
  obtain ⟨vd,vb,_,ve,vc⟩ := vp
  have div := DegenerateCosetWindow.determinant (r:=1) unit wm
    (show 1*T∣v.2*N-v.1*j^2 by simpa [sub_eq_neg_add,add_comm] using dvd_neg.mpr vm)
  have size := abs_sub (w.1*v.2) (v.1*w.2)
  rw [abs_mul,abs_mul,abs_of_pos wd,abs_of_pos vd] at size
  have bound : |w.1*v.2-v.1*w.2|<T := by
    linarith only [size,area,mul_le_mul wb ve (abs_nonneg _) (vd.le.trans vb),
      mul_le_mul vb we (abs_nonneg _) (wd.le.trans wb)]
  have eq : w.1*v.2=v.1*w.2 := by
    by_contra ne
    exact (not_lt_of_ge (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr ne)) ((dvd_abs ..).mpr div))) bound
  obtain ⟨k,hk,he⟩ := scale wd wc eq
  obtain ⟨l,hl,_⟩ := scale vd vc eq.symm
  have dw : w.1∣v.1 := ⟨k,hk⟩
  have dv : v.1∣w.1 := ⟨l,hl⟩
  have same := le_antisymm (Int.le_of_dvd vd dw) (Int.le_of_dvd wd dv)
  exact Prod.ext same (mul_left_cancel₀ wd.ne' (by rw [←same] at eq; exact eq.symm))

/-- The row's leading coefficient is positive, in budget, and feasible.
Every competing encoded row with no greater projected error coincides with it. -/
def Unique (N T K j d e : ℤ) : Prop :=
  0<7*d ∧ 7*d≤K ∧ (∃ b c, Encodes N (7*T) j (7*d) b c (7*e)) ∧
  ∀ a b c t : ℤ, 0<a → a≤K → Encodes N (7*T) j a b c t →
    |t|≤7*|e| → a=7*d ∧ t=7*e

theorem force {N T K D E j : ℤ} {w : ℤ × ℤ} (unit : IsCoprime T N)
    (lane : IsCoprime (7*T) j) (wp : SmallPair D E w) (cap : 7*D≤K)
    (narrow : (K+7*D)*E<T) (matchT : T∣w.1*j^2-w.2*N)
    (miss : IsCoprime 7 (w.1*j^2-w.2*N)) : Unique N T K j w.1 w.2 := by
  obtain ⟨wd,wb,en,we,wc⟩ := wp
  refine ⟨by linarith,by linarith,DegenerateCosetWindow.scaled_row lane matchT,?_⟩
  intro a b c t ap ac enc low
  have row := (slopes lane).mp ⟨b,c,enc⟩
  have div := DegenerateCosetWindow.determinant unit matchT row
  have bound := abs_sub (w.1*t) (a*w.2)
  rw [abs_mul,abs_mul,abs_of_pos wd,abs_of_pos ap] at bound
  have first := mul_le_mul wb low (abs_nonneg _) (wd.le.trans wb)
  have second := mul_le_mul ac we (abs_nonneg _) (ap.le.trans ac)
  have ecap := mul_le_mul_of_nonneg_left we (show 0≤7*D by linarith)
  have eq : w.1*t=a*w.2 := by
    by_contra ne
    have large := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr ne)) ((dvd_abs ..).mpr div)
    nlinarith only [bound,first,second,ecap,large,narrow]
  obtain ⟨k,ak,tk⟩ := scale wd wc eq
  have pos : 0<k := pos_of_mul_pos_right (ak ▸ ap) wd.le
  obtain ⟨z,hz⟩ := row
  have kd : (7:ℤ)∣k := miss.dvd_of_dvd_mul_right (show 7∣k*(w.1*j^2-w.2*N) from
    ⟨-T*z,by rw [ak,tk] at hz; linear_combination -hz⟩)
  have lower := Int.le_of_dvd pos kd
  rw [tk,abs_mul,abs_of_pos pos] at low
  have upper : k≤7 := le_of_mul_le_mul_left (by simpa [mul_comm] using low) (abs_pos.mpr en)
  have k7 : k=7 := by omega
  rw [ak,tk,k7]; constructor <;> ring

/-- Unit companion roots for the congruence without choosing a square root. -/
noncomputable def roots (N T : ℕ) [NeZero T] (w : ℤ × ℤ) : Finset ℕ :=
  (range T).filter fun j => j.Coprime T ∧ (w.1:ZMod T)*(j:ZMod T)^2=(w.2:ZMod T)*N

/-- A single unit solution yields the full square-root multiplicity at every
odd companion, including nonsquarefree companions. -/
theorem root_count {N T : ℕ} [NeZero T] {w : ℤ × ℤ} (odd : Odd T)
    (u : (ZMod T)ˣ) (matchT : (w.1:ZMod T)*(u:ZMod T)^2=(w.2:ZMod T)*N) :
    2^T.primeFactors.card≤(roots N T w).card := by
  classical
  let f (z : {x : (ZMod T)ˣ // x^2=u^2}) : ↥(roots N T w) :=
    ⟨(z.val:ZMod T).val,by
      have eq := congrArg (fun v : (ZMod T)ˣ => (v:ZMod T)) z.property
      simp only [Units.val_pow_eq_pow_val] at eq
      exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),ZMod.val_coe_unit_coprime z.val,
        by simpa only [ZMod.natCast_zmod_val,eq] using matchT⟩⟩
  have inj : Function.Injective f := by
    intro x y he
    have eq := congrArg (fun j : ↥(roots N T w) => (j.val:ZMod T)) he
    apply Subtype.ext
    apply Units.ext
    simpa [f] using eq
  have count := Nat.card_le_card_of_injective f inj
  rw [OddGridFlatCounts.square_fiber odd u] at count
  simpa [Nat.card_eq_fintype_card] using count

private noncomputable def localRoots (n d e : ZMod 7) : Finset ℕ :=
  (range 7).filter fun k => k.Coprime 7 ∧ d*(k:ZMod 7)^2≠e*n

set_option maxHeartbeats 800000 in
private theorem four_local (n d e : ZMod 7) (nu : n≠0) (primitive : d≠0 ∨ e≠0) :
    4≤(localRoots n d e).card := by
  have all : ∀ n d e : ZMod 7, n≠0 → (d≠0 ∨ e≠0) → 4≤(localRoots n d e).card := by decide +kernel
  exact all n d e nu primitive

/-- The arithmetic conditions on an actual lane; enumeration is only a
definition of the finite population. -/
noncomputable def lanes (N T : ℕ) (w : ℤ × ℤ) : Finset ℕ :=
  (range (7*T)).filter fun j => j.Coprime (7*T) ∧
    (T:ℤ)∣w.1*(j:ℤ)^2-w.2*N ∧ ¬(7:ℤ)∣w.1*(j:ℤ)^2-w.2*N

theorem lift_count {N T : ℕ} [NeZero T] {w : ℤ × ℤ} (cop : Nat.Coprime 7 T)
    (nu : N.Coprime 7) (prim : IsCoprime w.1 w.2) :
    4*(roots N T w).card≤(lanes N T w).card := by
  let localSet := localRoots N w.1 w.2
  have np : (N:ZMod 7)≠0 := by
    intro zero
    exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mp nu.symm
      ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp zero)
  have reduced : (w.1:ZMod 7)≠0 ∨ (w.2:ZMod 7)≠0 := by
    by_contra! h
    obtain ⟨x,y,bez⟩ := prim
    have eq := congrArg (fun z : ℤ => (z:ZMod 7)) bez
    push_cast at eq
    simp [h.1,h.2] at eq
    exact (by decide : (0:ZMod 7)≠1) eq
  have four : 4≤localSet.card := four_local _ _ _ np reduced
  let both := localSet ×ˢ (roots N T w)
  let crt (z : ℕ × ℕ) : ℕ := (Nat.chineseRemainder cop z.1 z.2).val
  have count : both.card≤(lanes N T w).card := by
    apply card_le_card_of_injOn crt
    · rintro ⟨k,i⟩ member
      obtain ⟨hk,hi⟩ := mem_product.mp member
      obtain ⟨_,ku,miss⟩ := mem_filter.mp hk
      obtain ⟨_,iu,matchT⟩ := mem_filter.mp hi
      let j := Nat.chineseRemainder cop k i
      have at7 : (j.val:ZMod 7)=(k:ZMod 7) := (ZMod.natCast_eq_natCast_iff ..).mpr j.prop.1
      have atT : (j.val:ZMod T)=(i:ZMod T) := (ZMod.natCast_eq_natCast_iff ..).mpr j.prop.2
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.chineseRemainder_lt_mul _ _ _ (by decide) (NeZero.ne T)),
        Nat.coprime_mul_iff_right.mpr ⟨j.prop.1.gcd_eq.trans ku,j.prop.2.gcd_eq.trans iu⟩,?_,?_⟩
      · change (T:ℤ)∣w.1*(j.val:ℤ)^2-w.2*N
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
        simpa [sub_eq_zero,atT] using matchT
      · change ¬(7:ℤ)∣w.1*(j.val:ℤ)^2-w.2*N
        intro div
        have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr div
        apply miss
        simpa [sub_eq_zero,at7] using eq
    · intro a ha b hb eq
      obtain ⟨la,ra⟩ := mem_product.mp ha
      obtain ⟨lb,rb⟩ := mem_product.mp hb
      have same : (Nat.chineseRemainder cop a.1 a.2).val=(Nat.chineseRemainder cop b.1 b.2).val := eq
      apply Prod.ext
      · exact (((Nat.chineseRemainder cop a.1 a.2).prop.1.symm.trans (congrArg (·%7) same)).trans
          (Nat.chineseRemainder cop b.1 b.2).prop.1).eq_of_lt_of_lt
          (mem_range.mp (mem_filter.mp la).1) (mem_range.mp (mem_filter.mp lb).1)
      · exact (((Nat.chineseRemainder cop a.1 a.2).prop.2.symm.trans (congrArg (·%T) same)).trans
          (Nat.chineseRemainder cop b.1 b.2).prop.2).eq_of_lt_of_lt
          (mem_range.mp (mem_filter.mp ra).1) (mem_range.mp (mem_filter.mp rb).1)
  exact (Nat.mul_le_mul_right _ four).trans (by simpa only [both,card_product] using count)

/-- Population of actual unit lanes whose unique best projected row has
leading coefficient divisible by seven. The factors of N are never inputs. -/
noncomputable def bad (N T K : ℕ) : Finset ℕ := by
  classical
  exact (range (7*T)).filter fun j =>
    j.Coprime (7*T) ∧ ∃ d e : ℤ, Unique N T K j d e

/-- Each matching primitive direction in the rectangle contributes at least
four disjoint lifts of each of the 2^ω(T) companion roots. -/
theorem population {N T K : ℕ} [NeZero T] {D E : ℤ} (menu : Finset (ℤ × ℤ))
    (odd : Odd T) (cop : Nat.Coprime 7 T) (nu : N.Coprime (7*T))
    (cap : 7*D≤(K:ℤ)) (narrow : ((K:ℤ)+7*D)*E<T) (area : 2*D*E<T)
    (small : ∀ w∈menu, SmallPair D E w)
    (rooted : ∀ w∈menu, ∃ u : (ZMod T)ˣ, (w.1:ZMod T)*(u:ZMod T)^2=(w.2:ZMod T)*N) :
    menu.card*(4*2^T.primeFactors.card)≤(bad N T K).card := by
  classical
  have unit : IsCoprime (T:ℤ) (N:ℤ) := (nu.of_dvd_right (dvd_mul_left ..)).symm.isCoprime
  have sep : menu.toSet.PairwiseDisjoint (lanes N T) := by
    intro w hw v hv different
    apply disjoint_left.mpr
    intro j inW inV
    exact different (disjoint_ratios unit area (small w hw) (small v hv)
      (mem_filter.mp inW).2.2.1 (mem_filter.mp inV).2.2.1)
  have incl : menu.biUnion (lanes N T) ⊆ bad N T K := by
    intro j member
    obtain ⟨w,hw,hj⟩ := mem_biUnion.mp member
    obtain ⟨rangeJ,ju,matchT,miss⟩ := mem_filter.mp hj
    have lu : IsCoprime (7*(T:ℤ)) (j:ℤ) := by exact_mod_cast ju.symm.isCoprime
    have mu : IsCoprime 7 (w.1*(j:ℤ)^2-w.2*N) :=
      ((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)).irreducible.isCoprime_or_dvd _).resolve_right miss
    exact mem_filter.mpr ⟨rangeJ,ju,w.1,w.2,force unit lu (small w hw) cap narrow matchT mu⟩
  have each (w : ℤ × ℤ) (hw : w∈menu) : 4*2^T.primeFactors.card ≤ (lanes N T w).card := by
    obtain ⟨u,hit⟩ := rooted w hw
    exact (Nat.mul_le_mul_left 4 (root_count odd u hit)).trans
      (lift_count cop (nu.of_dvd_right (dvd_mul_right ..)) (small w hw).2.2.2.2)
  calc
    _ = ∑ _w ∈ menu, (4*2^T.primeFactors.card) := by simp
    _ ≤ ∑ w ∈ menu, (lanes N T w).card := sum_le_sum each
    _ = (menu.biUnion (lanes N T)).card := (card_biUnion sep).symm
    _ ≤ _ := card_le_card incl

end PrimeFactors.ShortSieveRatioPopulation
