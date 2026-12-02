import PrimeFactors.OddPrefixTinyDoubles
import PrimeFactors.OddPrefixIsolatedWrap
import PrimeFactors.OddPrefixQuarterCollision

/-! # Early observations on a dilated grid of candidate endings

Probing j times a public unit s compares the rows with endings multiplied
by s. A small unmatched slope after this change can be large in the original
coordinates. The cutoff counts the original observation sites. -/

namespace PrimeFactors.OddPrefixDilatedWrap
open OddPrefixFirstWrap OddPrefixShiftKernel
open private PrimeFactors.OddPrefixIsolatedWrap.rest_data from PrimeFactors.OddPrefixIsolatedWrap
open private PrimeFactors.OddPrefixFirstWrap.highest_mem
  PrimeFactors.OddPrefixFirstWrap.member_le PrimeFactors.OddPrefixFirstWrap.has
  PrimeFactors.OddPrefixFirstWrap.has_eq from PrimeFactors.OddPrefixFirstWrap

abbrev unit {d : ℕ} (s : ℕ) (cop : s.Coprime d) := ZMod.unitOfCoprime s cop

private theorem scale_column {d s : ℕ} (cop : s.Coprime d) (a : U d) (j : ℕ) :
    column (unit s cop*a) (j:ZMod d)=column a ((s*j:ℕ):ZMod d) := by
  unfold column
  rw [Units.val_mul,ZMod.coe_unitOfCoprime,Nat.cast_mul]
  congr 2
  ring

theorem at_multiple {d s : ℕ} (cop : s.Coprime d) (a b c e : U d) (j : ℕ) :
    Agrees (unit s cop*a) (unit s cop*b) (unit s cop*c) (unit s cop*e) j ↔
      Agrees a b c e (s*j) := by
  simp only [Agrees,scale_column]

/-- Exact cutoff characterization on the multiples of any public s, in the
square-root range of the transformed unmatched slopes. -/
theorem progression {d s H : ℕ} [Fact d.Prime] (odd : Odd d) (size : 2<d)
    (cop : s.Coprime d) (hp : 0<H) (enough : 2≤d/H) (a b c e : U d)
    (box : (highest (slopes (unit s cop*a) (unit s cop*b) (unit s cop*c) (unit s cop*e)))^2≤d) :
    (∀j : ℕ, 0<j → j≤d/H → Agrees a b c e (s*j)) ↔
      Agrees a b c e s ∧ Agrees a b c e (2*s) ∧
      highest (slopes (unit s cop*a) (unit s cop*b) (unit s cop*c) (unit s cop*e))≤H := by
  simpa only [at_multiple,Nat.mul_one,Nat.mul_comm s 2] using
    (reciprocal_iff odd size hp enough box)

private theorem mag_eq {d : ℕ} [Fact d.Prime] {a b : U d}
    (eq : magnitude d a.val.val=magnitude d b.val.val) : a=b ∨ a= -b := by
  haveI : NeZero a.val:=⟨a.ne_zero⟩
  haveI : NeZero b.val:=⟨b.ne_zero⟩
  have na:=ZMod.val_neg_of_ne_zero a.val
  have nb:=ZMod.val_neg_of_ne_zero b.val
  have aa:=a.val.val_lt
  have bb:=b.val.val_lt
  unfold magnitude at eq
  by_cases al : a.val.val≤d-a.val.val <;> by_cases bl : b.val.val≤d-b.val.val
  · rw [min_eq_left al,min_eq_left bl] at eq
    exact Or.inl (Units.ext (ZMod.val_injective d eq))
  · rw [min_eq_left al,min_eq_right (by omega)] at eq
    exact Or.inr (Units.ext (ZMod.val_injective d (show a.val.val=(-b.val).val by omega)))
  · rw [min_eq_right (by omega),min_eq_left bl] at eq
    exact Or.inr (Units.ext (ZMod.val_injective d (show a.val.val=(-b.val).val by omega)))
  · rw [min_eq_right (by omega),min_eq_right (by omega)] at eq
    exact Or.inl (Units.ext (ZMod.val_injective d (by omega)))

private theorem common {d : ℕ} [Fact d.Prime] {a b c e : U d} (pr : a*b=c*e)
    (over : a=c ∨ a= -c) : (a=c ∧ b=e) ∨ (a= -c ∧ b= -e) := by
  rcases over with rfl|rfl
  · exact Or.inl ⟨rfl,mul_left_cancel pr⟩
  · exact Or.inr ⟨rfl,mul_left_cancel (a:=c) (by simpa using congrArg Neg.neg pr)⟩

private theorem symmetric {d : ℕ} [Fact d.Prime] {a b c e : U d} :
    Equivalent c e a b → Equivalent a b c e := by
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [Equivalent]

private theorem different_entries {d : ℕ} [Fact d.Prime] {a b c e u : U d}
    (odd : Odd d) (pr : a*b=c*e)
    (read : ∀j : ℕ,0<j → j≤ThirdGridFlatProfiles.cutoff d → Agrees a b c e j)
    (diff : ¬Equivalent a b c e) :
    (entries d (u*a).val.val (u*b).val.val (u*c).val.val (u*e).val.val).Nodup := by
  let m (x : U d):=magnitude d (u*x).val.val
  have undo {x y : U d} (eq : m x=m y) : x=y ∨ x= -y := by
    obtain h|h:=mag_eq eq
    · exact Or.inl (mul_left_cancel h)
    · exact Or.inr (mul_left_cancel (a:=u) (by simpa using h))
  have lhs : m a≠m b := fun h=>diff (ThirdGridFlatProfiles.prime_of_flat odd a b c e pr (undo h) read)
  have rhs : m c≠m e := fun h=>diff (symmetric (ThirdGridFlatProfiles.prime_of_flat odd c e a b pr.symm
    (undo h) (fun j jp top=>(read j jp top).symm)))
  have ac : m a≠m c := by
    intro h
    obtain same|neg:=common pr (undo h)
    exacts [diff (Or.inl same),diff (Or.inr (Or.inr (Or.inl neg)))]
  have ae : m a≠m e := by
    intro h
    obtain same|neg:=common (pr.trans (mul_comm c e)) (undo h)
    exacts [diff (Or.inr (Or.inl same)),diff (Or.inr (Or.inr (Or.inr neg)))]
  have bc : m b≠m c := by
    intro h
    obtain same|neg:=common ((mul_comm b a).trans pr) (undo h)
    exacts [diff (Or.inr (Or.inl same.symm)),diff (Or.inr (Or.inr (Or.inr neg.symm)))]
  have be : m b≠m e := by
    intro h
    obtain same|neg:=common (((mul_comm b a).trans pr).trans (mul_comm c e)) (undo h)
    exacts [diff (Or.inl same.symm),diff (Or.inr (Or.inr (Or.inl neg.symm)))]
  change [m a,m b,m c,m e].Nodup
  simp [lhs,rhs,ac,ae,bc,be]

private theorem no_cancels {xs : List ℕ} (clear : xs.Nodup) : support xs=xs := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    rw [List.nodup_cons] at clear
    simp [support,ih clear.2,PrimeFactors.OddPrefixFirstWrap.has_eq,clear.1]

/-- In a surviving inequivalent comparison with a common product, every
transformed coordinate occurs among the unmatched slopes. -/
theorem remaining {d : ℕ} [Fact d.Prime] (odd : Odd d) {u a b c e : U d} (pr : a*b=c*e)
    (read : ∀j : ℕ,0<j → j≤ThirdGridFlatProfiles.cutoff d → Agrees a b c e j)
    (diff : ¬Equivalent a b c e) :
    slopes (u*a) (u*b) (u*c) (u*e)=entries d (u*a).val.val (u*b).val.val (u*c).val.val (u*e).val.val :=
  no_cancels (different_entries odd pr read diff)

private theorem within_cut {d M k H : ℕ} (mp : 0<M) (hp : 0<H) (early : H*k<M) (space : H*M≤d) :
    (k*d-1)/M+1≤d/H := by
  let t:=(k*d-1)/M
  have lower : t*M≤k*d := (Nat.div_mul_le_self (k*d-1) M).trans (Nat.sub_le ..)
  have shifted : (t+1)*M≤k*d+M := by rw [Nat.add_mul,one_mul]; omega
  have mult:=Nat.mul_le_mul_right d (Nat.succ_le_of_lt early)
  have bound : ((t+1)*H)*M≤d*M := calc
    _ = H*((t+1)*M) := by ring
    _ ≤ H*(k*d+M) := Nat.mul_le_mul_left H shifted
    _ = (H*k)*d+H*M := by ring
    _ ≤ (H*k)*d+d := Nat.add_le_add_left space _
    _ = (H*k+1)*d := by ring
    _ ≤ _ := mult.trans_eq (Nat.mul_comm ..)
  exact (Nat.le_div_iff_mul_le hp).mpr (Nat.le_of_mul_le_mul_right bound mp)

/-- In the linear range an entire early prefix cannot agree unless every
unmatched magnitude is at most the reciprocal cutoff parameter. -/
theorem linear_cap {d H : ℕ} [prime : Fact d.Prime] (odd : Odd d) (size : 3<d)
    (hp : 3≤H) (enough : 2≤d/H) (a b c e : U d)
    (width : 120*H*highest (slopes a b c e)≤d)
    (read : ∀j : ℕ,0<j → j≤d/H → Agrees a b c e j) : highest (slopes a b c e)≤H := by
  let xs:=slopes a b c e
  let M:=highest xs
  apply Nat.le_of_not_gt
  intro bigger
  have mp : 0<M:=by change H<M at bigger; omega
  have ne : xs≠[] := by intro nil; change 0<highest xs at mp; simp [nil,highest] at mp
  have hm:=PrimeFactors.OddPrefixFirstWrap.highest_mem ne
  obtain ⟨len,props⟩:=PrimeFactors.OddPrefixIsolatedWrap.rest_data odd a b c e ne
  obtain ⟨k,kp,before,isolated⟩:=OddPrefixIsolatedMultipleCount.early_strict
    (by omega : 0<H) bigger width (xs.erase M) len props
  have limit : 3*k≤M := (Nat.mul_le_mul_right k hp).trans before.le
  obtain ⟨pos,_,diff⟩:=OddPrefixIsolatedWrap.adjacent odd size (read 1 (by decide) (by omega))
    (read 2 (by decide) enough) hm kp limit isolated
  have space : H*M≤d := (Nat.mul_le_mul_right M (by omega : H≤120*H)).trans width
  have onGrid:=within_cut mp (by omega : 0<H) before space
  exact diff.elim (fun h=>h (read _ pos ((Nat.le_succ _).trans onGrid)))
    (fun h=>h (read _ (Nat.succ_pos _) onGrid))

/-- The ceiling third also identifies rows with small unmatched *doubled*
endings. This includes original coordinates close to the middle of the grid. -/
theorem doubled {d : ℕ} [prime : Fact d.Prime] (odd : Odd d) (big : 72<d) (a b c e : U d)
    (prod : a*b=c*e)
    (box : let u:=unit 2 odd.coprime_two_left
           let M:=highest (slopes (u*a) (u*b) (u*c) (u*e))
           M^2≤d ∨ 720*M≤d)
    (read : ∀j : ℕ,0<j → j≤ThirdGridFlatProfiles.cutoff d → Agrees a b c e j) : Equivalent a b c e := by
  let u:=unit 2 odd.coprime_two_left
  let xs:=slopes (u*a) (u*b) (u*c) (u*e)
  have scaled (j : ℕ) (jp : 0<j) (jcap : j≤d/6) : Agrees (u*a) (u*b) (u*c) (u*e) j :=
    (at_multiple odd.coprime_two_left a b c e j).mpr (read (2*j) (by omega) (by dsimp [ThirdGridFlatProfiles.cutoff]; omega))
  have cap : highest xs≤6 := by
    rcases box with box|box
    · exact ((reciprocal_iff odd (by omega) (by decide : 0<6) (by omega : 2≤d/6) box).mp scaled).2.2
    · exact linear_cap odd (by omega) (by decide : 3≤6) (by omega : 2≤d/6) _ _ _ _ box scaled
  apply Classical.byContradiction
  intro ne
  have all:=remaining (u:=u) odd prod read ne
  have small {x : U d} (mem : x∈[a,b,c,e]) : OddPrefixTinyDoubles.Tiny x := by
    have entry : magnitude d (u*x).val.val∈xs := by
      change _∈slopes (u*a) (u*b) (u*c) (u*e)
      rw [all]; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl <;> simp [entries]
    have bound:=(PrimeFactors.OddPrefixFirstWrap.member_le entry).trans cap
    simpa only [OddPrefixTinyDoubles.Tiny,Units.val_mul,u,unit,ZMod.coe_unitOfCoprime,Nat.cast_ofNat] using bound
  exact ne (OddPrefixTinyDoubles.identify odd big prod (small (by simp)) (small (by simp))
    (small (by simp)) (small (by simp)) (read 1 (by decide) (by dsimp [ThirdGridFlatProfiles.cutoff]; omega))
    (read 2 (by decide) (by dsimp [ThirdGridFlatProfiles.cutoff]; omega)))

/-- An example where the first original wrap test is inconclusive, and
the first distinguishing doubled site is 22. -/
theorem control : Nat.Prime 101 ∧ (51*5)%101=(1*53)%101 ∧
    choose 101 51 5 1 53=none ∧ choose 101 1 10 2 5=some 11 ∧
    (∀ j : Fin 22, raw 101 51 5 j.val=raw 101 1 53 j.val) ∧
    raw 101 51 5 22≠raw 101 1 53 22 := by decide +kernel

/-- The selected products give the same *actual* signed-prefix parity at
all 21 preceding sites. Both have remainder 53 modulo twice the width. -/
theorem signed_controls :
    1621*1667=2702207 ∧ 607*659=400013 ∧ 2702207%202=53 ∧ 400013%202=53 ∧
    (∀j : Fin 22, OddPrefixQuarterCollision.measured 101 2702207 j.val=
      OddPrefixQuarterCollision.measured 101 400013 j.val) ∧
    OddPrefixQuarterCollision.measured 101 2702207 22=1 ∧ OddPrefixQuarterCollision.measured 101 400013 22=0 := by
  let f (p q j : ℕ) : ZMod 2:=((j*(p*q)/101:ℕ):ZMod 2)-((j*p/101:ℕ):ZMod 2)-
    ((j*q/101:ℕ):ZMod 2)+((j/101:ℕ):ZMod 2)
  have l (j : ℕ) : OddPrefixQuarterCollision.measured 101 2702207 j=f 1621 1667 j :=
    FiniteRationalPrefixAmbiguity.raw_four_floors (p:=1621) (q:=1667) (by norm_num) (by norm_num) (by decide) j 101
  have r (j : ℕ) : OddPrefixQuarterCollision.measured 101 400013 j=f 607 659 j :=
    FiniteRationalPrefixAmbiguity.raw_four_floors (p:=607) (q:=659) (by norm_num) (by norm_num) (by decide) j 101
  have initial : ∀j : Fin 22,f 1621 1667 j.val=f 607 659 j.val := by decide +kernel
  exact ⟨by decide,by decide,by decide,by decide,fun j=>(l _).trans ((initial j).trans (r _).symm),
    (l _).trans (by decide +kernel),(r _).trans (by decide +kernel)⟩

end PrimeFactors.OddPrefixDilatedWrap
