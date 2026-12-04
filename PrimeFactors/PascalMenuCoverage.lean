import PrimeFactors.ChebyshevPrimeSample
import PrimeFactors.CircleMarkRationalFrequency
import PrimeFactors.PascalTwoSidedMenu

/-! Exact fixed-prime coverage and sequential work for the two-sided Pascal menu. -/
namespace PrimeFactors.PascalMenuCoverage

open Finset PascalTwoSidedMenu CircleMarkRationalFrequency
open scoped Classical
open private in_rect point clear_point normalize fraction_eq square_injective from PrimeFactors.CircleMarkRationalFrequency

/-- Each magnitude represents the pair of nonzero residues ±t. -/
noncomputable def magnitudes (p B D : ℕ) : Finset ℕ :=
  (Icc 1 (p/2)).filter fun t => ∃ a∈Icc 1 B, near p (a*t)≤D

private theorem magnitude_spec {p B D t : ℕ} : t∈magnitudes p B D ↔
    t∈Icc 1 (p/2) ∧ ∃ a∈Icc 1 B, near p (a*t)≤D := by simp only [magnitudes,mem_filter]

private def mag {p : ℕ} (x : ZMod p) := min x.val (p-x.val)

private theorem mag_cast (p n : ℕ) : mag (n:ZMod p)=near p n := by
  simp only [mag,near,ZMod.val_natCast]

private theorem mag_neg {p : ℕ} [NeZero p] (x : ZMod p) : mag (-x)=mag x := by
  by_cases zero : x=0
  · simp [zero]
  · letI : NeZero x := ⟨zero⟩
    rw [mag,ZMod.val_neg_of_ne_zero]
    have := ZMod.val_lt x
    change min (p-x.val) (p-(p-x.val))=min x.val (p-x.val)
    rw [Nat.sub_sub_self (by omega),min_comm]

private theorem mag_sign {p : ℕ} [NeZero p] (x : ZMod p) :
    (mag x:ZMod p)=x ∨ (mag x:ZMod p)= -x := by
  by_cases small : x.val≤p-x.val
  · exact Or.inl (by rw [mag,min_eq_left small,ZMod.natCast_zmod_val])
  · right
    rw [mag,min_eq_right (by omega),Nat.cast_sub (ZMod.val_lt x).le,ZMod.natCast_self,
      ZMod.natCast_zmod_val,zero_sub]

private theorem mag_regular {p : ℕ} [NeZero p] {x : ZMod p} (nz : x≠0) :
    0<mag x ∧ mag x≤p/2 := by
  have lt:=ZMod.val_lt x
  have pos : 0<x.val := Nat.pos_of_ne_zero (fun h=>nz ((ZMod.val_eq_zero ..).mp h))
  unfold mag
  omega

private theorem scale_mag {p : ℕ} [NeZero p] (a x : ZMod p) : mag (a*(mag x:ZMod p))=mag (a*x) := by
  rcases mag_sign x with h|h
  · rw [h]
  · rw [h,mul_neg,mag_neg]

private theorem half_mag {p t : ℕ} (pos : 0<p) (half : t≤p/2) : near p t=t := by
  rw [near,Nat.mod_eq_of_lt (by omega),min_eq_left (by omega)]

private theorem cop {p t : ℕ} [hp : Fact p.Prime] (pos : 0<t) (lt : t<p) : t.Coprime p :=
  (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos lt)).symm

private theorem nonzero {p t : ℕ} [hp : Fact p.Prime] (pos : 0<t) (lt : t<p) : (t:ZMod p)≠0 :=
  isUnit_iff_ne_zero.mp ((ZMod.isUnit_iff_coprime ..).mpr (cop pos lt))

private theorem fraction_nonzero {p D B : ℕ} [hp : Fact p.Prime] (db : D<p) (bb : B<p)
    {z : ℕ×ℕ} (mem : z∈rectangle D B) : point p z≠0 := by
  obtain ⟨⟨d,hd⟩,⟨a,ha⟩⟩:=in_rect.mp mem
  intro zero
  have eq:=clear_point z (cop a (ha.trans_lt bb))
  rw [zero,zero_mul] at eq
  exact nonzero d (hd.trans_lt db) eq.symm

/-- The formula by image is valid even when distinct primitive fractions coincide up to sign. -/
theorem magnitude_image {p B D : ℕ} [hp : Fact p.Prime] (bb : B<p) (db : D<p) :
    magnitudes p B D=(primitive D B).image (fun z=>mag (point p z)) := by
  classical
  ext t
  constructor
  · intro hit
    obtain ⟨ht,a,ha,short⟩:=magnitude_spec.mp hit
    obtain ⟨tp,th⟩:=mem_Icc.mp ht
    obtain ⟨ap,ab⟩:=mem_Icc.mp ha
    let x:ZMod p := (a:ZMod p)*t
    let d:=mag x
    have magX : d=near p (a*t) := by rw [←mag_cast,Nat.cast_mul]
    have live : x≠0:=mul_ne_zero (nonzero ap (ab.trans_lt bb)) (nonzero tp (by have := hp.out.pos; omega))
    have rect : (d,a)∈rectangle D B := in_rect.mpr ⟨⟨(mag_regular live).1,magX ▸ short⟩,ap,ab⟩
    obtain ⟨w,wm,ordinary⟩:=normalize rect
    obtain ⟨wa,wb⟩:=(in_rect.mp (mem_filter.mp wm).1).2
    have same := fraction_eq (z:=(d,a)) (w:=w) (cop ap (ab.trans_lt bb)) (cop wa (wb.trans_lt bb)) ordinary
    have clear := clear_point (d,a) (cop ap (ab.trans_lt bb))
    have az := nonzero ap (ab.trans_lt bb)
    have mk : point p (d,a)=(t:ZMod p) ∨ point p (d,a)= -(t:ZMod p) := by
      rcases mag_sign x with h|h
      · left; apply mul_right_cancel₀ az; rw [clear]; exact h.trans (mul_comm ..)
      · right; apply mul_right_cancel₀ az; rw [clear,neg_mul]
        exact h.trans (congrArg Neg.neg (mul_comm ..))
    refine mem_image.mpr ⟨w,wm,?_⟩
    rw [←same]
    rcases mk with h|h
    · rw [h,mag_cast,half_mag hp.out.pos th]
    · rw [h,mag_neg,mag_cast,half_mag hp.out.pos th]
  · intro h
    obtain ⟨z,zm,rfl⟩:=mem_image.mp h
    have rect := (mem_filter.mp zm).1
    obtain ⟨⟨d,hd⟩,⟨a,ha⟩⟩:=in_rect.mp rect
    have valid := mag_regular (fraction_nonzero db bb rect)
    refine magnitude_spec.mpr ⟨mem_Icc.mpr valid,z.2,mem_Icc.mpr ⟨a,ha⟩,?_⟩
    rw [←mag_cast,Nat.cast_mul,scale_mag,mul_comm,clear_point z (cop a (ha.trans_lt bb)),
      mag_cast,near,Nat.mod_eq_of_lt (hd.trans_lt db)]
    exact (min_le_left ..).trans hd

/-- Below the rational reconstruction threshold every primitive fraction gives its own magnitude. -/
theorem exact_count {p B D : ℕ} [hp : Fact p.Prime] (bb : B<p) (db : D<p)
    (room : 2*(D*B)<p) : (magnitudes p B D).card=(primitive D B).card := by
  rw [magnitude_image bb db]
  apply card_image_of_injOn
  intro z hz w hw eq
  apply square_injective room hz hw
  have cast := congrArg (Nat.cast : ℕ→ZMod p) eq
  apply sq_eq_sq_iff_eq_or_eq_neg.mpr
  rcases mag_sign (point p z) with h|h <;> rcases mag_sign (point p w) with k|k <;> rw [h,k] at cast
  · exact Or.inl cast
  · exact Or.inr cast
  · exact Or.inr (neg_eq_iff_eq_neg.mp cast)
  · exact Or.inl (neg_inj.mp cast)

/-- One scale covers exactly the initial segment of the magnitudes. -/
theorem single {p : ℕ} (pos : 0<p) (D : ℕ) : magnitudes p 1 D=Icc 1 (min (p/2) D) := by
  ext t
  simp only [magnitudes,mem_filter,mem_Icc,le_min_iff]
  constructor
  · rintro ⟨⟨tp,th⟩,a,⟨ap,ab⟩,hit⟩
    obtain rfl : a=1 := by omega
    rw [one_mul,half_mag pos th] at hit
    exact ⟨tp,th,hit⟩
  · rintro ⟨tp,th,td⟩
    exact ⟨⟨tp,th⟩,1,⟨le_rfl,le_rfl⟩,by simpa only [one_mul,half_mag pos th] using td⟩

/-- Spending the same linear row-update budget on a single two-sided scale
covers at least as many magnitudes. The covered sets themselves may differ. -/
theorem equal_work {p B D : ℕ} [hp : Fact p.Prime] (bb : B<p) (bp : 0<B) :
    (magnitudes p B D).card≤(magnitudes p 1 (D*B)).card := by
  rw [single hp.out.pos]
  by_cases full : p/2≤D*B
  · rw [min_eq_left full]
    exact card_le_card fun _ h=>(magnitude_spec.mp h).1
  · have area : D*B<p/2 := by omega
    have db : D<p := (Nat.le_mul_of_pos_right D bp).trans_lt (by omega)
    rw [exact_count bb db (by omega),Nat.card_Icc,min_eq_right area.le]
    have bound := card_le_card (show primitive D B⊆rectangle D B from filter_subset ..)
    simpa [rectangle,Nat.card_Icc] using bound

/-- All eligible nonzero residues, with signs kept separate. -/
noncomputable def residues (p B D : ℕ) : Finset ℕ :=
  (Ico 1 p).filter fun r => ∃ a∈Icc 1 B, near p (a*r)≤D

private theorem residue_spec {p B D r : ℕ} : r∈residues p B D ↔
    r∈Ico 1 p ∧ ∃ a∈Icc 1 B, near p (a*r)≤D := by simp only [residues,mem_filter]

private theorem fold_scale {p : ℕ} [NeZero p] (r a : ℕ) :
    near p (a*near p r)=near p (a*r) := by
  rw [←mag_cast,←mag_cast p r,←mag_cast p (a*r),Nat.cast_mul,Nat.cast_mul,scale_mag]

private theorem fold_mem {p B D r : ℕ} [hp : Fact p.Prime] (rp : 0<r) (rl : r<p) :
    r∈residues p B D ↔ near p r∈magnitudes p B D := by
  have limits := mag_regular (nonzero rp rl)
  rw [mag_cast] at limits
  have rmem : r∈Ico 1 p := mem_Ico.mpr ⟨rp,rl⟩
  have tmem : near p r∈Icc 1 (p/2) := mem_Icc.mpr limits
  simp only [residue_spec,magnitude_spec,rmem,tmem,fold_scale,true_and]

private theorem reflect {p t : ℕ} (tp : 0<t) (th : t≤p/2) : near p (p-t)=t := by
  rw [near,Nat.mod_eq_of_lt (by omega),Nat.sub_sub_self (by omega),min_eq_right (by omega)]

private theorem signs {p B D : ℕ} [hp : Fact p.Prime] :
    residues p B D=magnitudes p B D ∪ (magnitudes p B D).image (fun t=>p-t) := by
  ext r
  constructor
  · intro h
    obtain ⟨rp,rl⟩:=mem_Ico.mp (residue_spec.mp h).1
    have m:=(fold_mem rp rl).mp h
    rw [near,Nat.mod_eq_of_lt rl] at m
    by_cases small : r≤p-r
    · rw [min_eq_left small] at m
      exact mem_union_left _ m
    · rw [min_eq_right (by omega)] at m
      exact mem_union_right _ (mem_image.mpr ⟨p-r,m,Nat.sub_sub_self rl.le⟩)
  · intro h
    rcases mem_union.mp h with left|right
    · obtain ⟨lo,hi⟩:=mem_Icc.mp (magnitude_spec.mp left).1
      have := hp.out.pos
      exact (fold_mem lo (by omega)).mpr ((half_mag hp.out.pos hi).symm ▸ left)
    · obtain ⟨t,tm,rfl⟩:=mem_image.mp right
      obtain ⟨lo,hi⟩:=mem_Icc.mp (magnitude_spec.mp tm).1
      have := hp.out.pos
      exact (fold_mem (by omega) (by omega)).mpr ((reflect lo hi).symm ▸ tm)

/-- The two signs are distinct at an odd prime. -/
theorem signed_count {p : ℕ} [hp : Fact p.Prime] (odd : p%2=1) (B D : ℕ) :
    (residues p B D).card=2*(magnitudes p B D).card := by
  let S:=magnitudes p B D
  have bound {t : ℕ} (mem : t∈S) := mem_Icc.mp (magnitude_spec.mp mem).1
  have inj : Set.InjOn (fun t=>p-t) S := by
    intro x hx y hy eq
    have := bound hx
    have := bound hy
    dsimp at eq
    omega
  have dis : Disjoint S (S.image (fun t=>p-t)) := by
    apply disjoint_left.mpr
    intro r rm other
    obtain ⟨t,tm,eq⟩:=mem_image.mp other
    have := bound rm
    have := bound tm
    omega
  rw [signs,card_union_of_disjoint dis,card_image_of_injOn inj,two_mul]

/-- Every sign pair contains exactly one even r, giving an odd partner q=p+r. -/
noncomputable def oddPartners (p B D : ℕ) : Finset ℕ :=
  ((residues p B D).filter (fun r=>r%2=0)).image (fun r=>p+r)

theorem odd_count {p : ℕ} [hp : Fact p.Prime] (odd : p%2=1) (B D : ℕ) :
    (oddPartners p B D).card=(magnitudes p B D).card := by
  let S:=magnitudes p B D
  let f (t : ℕ) := if t%2=0 then t else p-t
  have bound {t : ℕ} (tm : t∈S) := mem_Icc.mp (magnitude_spec.mp tm).1
  have parity {t : ℕ} (tm : t∈S) : f t%2=0 := by
    obtain ⟨_,cap⟩:=bound tm
    dsimp [f]
    split_ifs <;> omega
  have normalize {t : ℕ} (tm : t∈S) : near p (f t)=t := by
    obtain ⟨lo,hi⟩:=bound tm
    dsimp [f]
    split_ifs
    · exact half_mag hp.out.pos hi
    · exact reflect lo hi
  have eq : ((residues p B D).filter (fun r=>r%2=0))=S.image f := by
    ext r
    constructor
    · intro h
      obtain ⟨mem,even⟩:=mem_filter.mp h
      rw [signs] at mem
      rcases mem_union.mp mem with left|right
      · exact mem_image.mpr ⟨r,left,if_pos even⟩
      · obtain ⟨t,tm,rfl⟩:=mem_image.mp right
        obtain ⟨_,th⟩:=bound tm
        exact mem_image.mpr ⟨t,tm,if_neg (by omega)⟩
    · intro h
      obtain ⟨t,tm,rfl⟩:=mem_image.mp h
      refine mem_filter.mpr ⟨?_,parity tm⟩
      rw [signs]
      dsimp [f]
      split_ifs
      · exact mem_union_left _ tm
      · exact mem_union_right _ (mem_image_of_mem _ tm)
  have inj : Set.InjOn f S := fun x hx y hy h => (normalize hx).symm.trans ((congrArg (near p) h).trans (normalize hy))
  rw [oddPartners,card_image_of_injective _ (fun x y h=>Nat.add_left_cancel h),eq,card_image_of_injOn inj]

/-- The measured first column is at most pD exactly for these residues. -/
theorem reached {p q B D : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) (band : q<2*p)
    (budget : 0<B) (small : B<p) :
    (∃ k, k≤cap (p*q) B ∧ k≤p*D ∧ seen (p*q) B k) ↔ q-p∈residues p B D := by
  have shift (a : ℕ) : near p (a*q)=near p (a*(q-p)) := by
    conv_lhs => rw [show q=p+(q-p) by omega,Nat.mul_add]
    simp [near,Nat.add_mod]
  constructor
  · rintro ⟨k,valid,tiny,hit⟩
    obtain ⟨a,ap,ab,h⟩:=(observed hp hq lt band budget small valid).mp hit
    rw [shift] at h
    exact residue_spec.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,a,mem_Icc.mpr ⟨ap,ab⟩,
      (Nat.le_of_mul_le_mul_left (h.trans tiny) hp.pos)⟩
  · intro mem
    obtain ⟨_,a,ha,hit⟩:=residue_spec.mp mem
    obtain ⟨ap,ab⟩:=mem_Icc.mp ha
    rw [←shift] at hit
    by_cases valid : p*near p (a*q)≤cap (p*q) B
    · exact ⟨_,valid,Nat.mul_le_mul_left _ hit,(observed hp hq lt band budget small valid).mpr ⟨a,ap,ab,le_rfl⟩⟩
    · obtain ⟨_,b,bp,bb,h⟩:=index_cap hp.pos lt band budget
      exact ⟨_,le_rfl,(le_of_not_ge valid).trans (Nat.mul_le_mul_left _ hit),
        (observed hp hq lt band budget small le_rfl).mpr ⟨b,bp,bb,h⟩⟩

open MixedPrefixSample
open private mem_primes mem_sample from PrimeFactors.MixedPrefixSample

set_option maxRecDepth 8192
attribute [local irreducible] ordered sample primes

/-- Each qualifying unordered 1,024-bit prime pair is counted once. -/
noncomputable def eligibleShort (B D : ℕ) :=
  eligible.filter fun z => z.2-z.1∈residues z.1 B D

private theorem short_spec {B D : ℕ} {z : ℕ×ℕ} : z∈eligibleShort B D ↔
    z∈eligible ∧ z.2-z.1∈residues z.1 B D := by simp only [eligibleShort,mem_filter]

private theorem eligible_spec {z : ℕ×ℕ} (h : z∈eligible) :
    z.1∈primes ∧ z.2∈primes ∧ z.1<z.2 := by
  obtain ⟨ordered,lt⟩:=mem_sample.mp (show z∈sample (fun _=>True) from h)
  exact ⟨(mem_ordered.mp ordered).1,(mem_ordered.mp ordered).2.1,lt⟩

attribute [local irreducible] eligibleShort eligible residues magnitudes oddPartners

/-- Count actual prime pairs without assuming that their remainders are uniform. -/
theorem population {B D : ℕ} (bp : 0<B) (bb : B<X) :
    (eligibleShort B D).card≤X*(D*B) := by
  classical
  have large : 2<X := by decide +kernel
  let row := fun p : ℕ => (oddPartners p B D).image (Prod.mk p)
  have sub : eligibleShort B D⊆primes.biUnion row := by
    rintro ⟨p,q⟩ mem
    obtain ⟨elig,hit⟩:=short_spec.mp mem
    obtain ⟨pm,qm,lt⟩:=eligible_spec elig
    dsimp only at hit pm qm lt
    obtain ⟨⟨pl,_⟩,hp⟩:=mem_primes.mp pm
    obtain ⟨⟨ql,_⟩,hq⟩:=mem_primes.mp qm
    have po:=hp.eq_two_or_odd.resolve_left (by omega)
    have qo:=hq.eq_two_or_odd.resolve_left (by omega)
    have even : (q-p)%2=0 := by omega
    refine mem_biUnion.mpr ⟨p,pm,mem_image.mpr ⟨q,?_,rfl⟩⟩
    unfold oddPartners
    exact mem_image.mpr ⟨q-p,mem_filter.mpr ⟨hit,even⟩,by omega⟩
  have each (p : ℕ) (pm : p∈primes) : (row p).card≤D*B := by
    obtain ⟨⟨pl,_⟩,hp⟩:=mem_primes.mp pm
    letI : Fact p.Prime := ⟨hp⟩
    have odd:=hp.eq_two_or_odd.resolve_left (by omega)
    have bound:=equal_work (D:=D) (bb.trans_le pl) bp
    rw [single hp.pos,Nat.card_Icc] at bound
    exact (card_image_le.trans_eq (odd_count odd B D)).trans (by omega)
  have nprimes : primes.card≤X := by
    calc primes.card ≤ (Ico X (2*X)).card := card_le_card (fun p h=>mem_Ico.mpr (mem_primes.mp h).1)
         _ = X := by rw [Nat.card_Ico];omega
  calc
    _ ≤ _ := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _p∈primes,D*B := sum_le_sum each
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (D*B) nprimes

set_option exponentiation.threshold 4096 in
/-- Fewer than one in 2^966 eligible products has a hit at column at most p*2^16
among the 2^16 signed pairs of rows. -/
theorem rare : 2^966*(eligibleShort (2^16) (2^16)).card<eligible.card := by
  have c:=Nat.mul_le_mul_left ((2:ℕ)^966*21000000)
    (population (B:=2^16) (D:=2^16) (by decide) (by decide +kernel))
  have small : (2:ℕ)^966*21000000*(X*(2^16*2^16))<2^2046 := by decide +kernel
  apply (Nat.mul_lt_mul_left (by decide : 0<21000000)).mp
  calc
    _ = (2^966*21000000)*(eligibleShort (2^16) (2^16)).card := by rw [Nat.mul_assoc,Nat.mul_left_comm 21000000]
    _ ≤ _ := c
    _ < _ := small
    _ < _ := ChebyshevPrimeSample.eligible_count

end PrimeFactors.PascalMenuCoverage
