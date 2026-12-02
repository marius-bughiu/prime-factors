import PrimeFactors.OddPrefixRationalPeriods

/-! # Four distinct small rational labels at one product

Even denominator multiplicities force a pairing. Equality of the two
rational waves then leaves a finite list whose signed products disagree
at every prime grid above eleven. -/

namespace PrimeFactors.OddPrefixSmallRationalProducts

open Finset OddPrefixFirstWrap OddPrefixShiftKernel OddPrefixRationalWrap OddPrefixRationalPeriods

noncomputable section

/-- Some partition into two pairs has equal products. This permits every
original ordering of the factor endings. -/
private def Balanced {M : Type*} [CommMonoid M] (a b c e : M) : Prop :=
  a*b=c*e ∨ a*c=b*e ∨ a*e=b*c

private theorem swap_pairs {M : Type*} [CommMonoid M] (a b c e : M) :
    Balanced c e a b ↔ Balanced a b c e := by
  simp only [Balanced,mul_comm c a,mul_comm e b,mul_comm c b,mul_comm e a]
  tauto

/-- Every four-element sequence with even denominator fibers has one of
the three labeled pairings. All four denominators may a priori be equal. -/
theorem grouped (D : Fin 4 → ℕ)
    (evenDen : ∀ v, Even (((univ : Finset (Fin 4)).filter fun i=>D i=v).card)) :
    (D 0=D 1 ∧ D 2=D 3) ∨ (D 0=D 2 ∧ D 1=D 3) ∨ (D 0=D 3 ∧ D 1=D 2) := by
  have typ (v : ℕ) := Nat.even_iff.mp (evenDen v)
  simp only [card_filter,Fin.sum_univ_four] at typ
  by_cases ab : D 0=D 1
  · left; refine ⟨ab,?_⟩; by_contra ce
    have h:=typ (D 2)
    rw [ab] at h
    by_cases mid : D 1=D 2 <;> simp [mid,Ne.symm ce] at h
  by_cases ac : D 0=D 2
  · right; left; refine ⟨ac,?_⟩; by_contra be
    have h:=typ (D 1)
    rw [←ac] at h
    simp [ab,Ne.symm be] at h
  by_cases ae : D 0=D 3
  · right; right; refine ⟨ae,?_⟩; by_contra bc
    have h:=typ (D 1)
    rw [←ae] at h
    simp [ab,Ne.symm bc] at h
  have h:=typ (D 0)
  simp [Ne.symm ab,Ne.symm ac,Ne.symm ae] at h

private def smallPair (a b : Fraction) (t : ℕ) :=
  pair a.den (min a.num b.num) (max a.num b.num) t

private theorem sorted_wave {a b : Fraction} (same : a.den=b.den) (t : ℕ) :
    smallPair a b t=wave a.num a.den t+wave b.num b.den t := by
  unfold smallPair pair
  by_cases le : a.num≤b.num
  · simp [min_eq_left le,max_eq_right le,same]
  · simp [min_eq_right (le_of_not_ge le),max_eq_left (le_of_not_ge le),same,add_comm]

private theorem admit {a b : Fraction} (same : a.den=b.den) (ne : a≠b)
    (ap : 0<a.num) (bp : 0<b.num) (ah : a.num≤3) (bh : b.num≤3) (vp : 0<a.den)
    (ca : a.num.Coprime a.den) (cb : b.num.Coprime b.den) :
    Admissible a.den (min a.num b.num) (max a.num b.num) := by
  have ab : a.num≠b.num := by
    intro eq; apply ne; cases a; cases b; congr
  have cb' : a.den.Coprime b.num:=same ▸ cb.symm
  unfold Admissible
  by_cases le : a.num≤b.num
  · rw [min_eq_left le,max_eq_right le]; exact ⟨vp,ap,by omega,bh,ca.symm,cb'⟩
  · rw [min_eq_right (by omega),max_eq_left (by omega)]; exact ⟨vp,bp,by omega,ah,cb',ca.symm⟩

private def doubled (a : Fraction) := if a.den=1 then 2*a.num else a.num
private def unordered (a b x y : ℕ) := (a=x ∧ b=y) ∨ (a=y ∧ b=x)

private theorem alternate_values {a b : Fraction} (same : a.den=b.den)
    (alt : Alternating a.den (min a.num b.num) (max a.num b.num)) :
    (a.den=1 ∧ (unordered (doubled a) (doubled b) 2 4 ∨ unordered (doubled a) (doubled b) 4 6)) ∨
    (a.den=2 ∧ unordered (doubled a) (doubled b) 1 3) := by
  rcases alt with ⟨den,⟨a1,b2⟩|⟨a1,b2⟩⟩|⟨den,a1,b2⟩ <;>
    simp only [doubled,unordered,←same,den] <;> norm_num <;>
    by_cases le : a.num≤b.num <;> simp [min_def,max_def,le] at a1 b2 <;> omega

private theorem doubled_sq {d s : ℕ} [Fact d.Prime] {a : Fraction} {z : U d} (fit : Fits s z a)
    (den : a.den=1 ∨ a.den=2) : (2*z.val)^2=((doubled a:ℕ):ZMod d)^2 := by
  obtain ⟨y,e,sign⟩:=fit.lift
  rcases den with h|h
  · simp [h] at e
    unfold doubled; rw [if_pos h,Nat.cast_mul,Nat.cast_ofNat,←e]
    rcases sign with rfl|rfl <;> simp
  · simp [h] at e
    unfold doubled; rw [if_neg (by omega),←e]
    rcases sign with rfl|rfl <;> simp

private theorem prime_cutoff {d : ℕ} [pr : Fact d.Prime] (large : 11<d) :
    ¬d∣124740 := by
  intro dvd
  rw [show 124740=2*2*3*3*3*3*5*7*11 by decide] at dvd
  simp only [pr.out.dvd_mul] at dvd
  rcases dvd with (((((((h|h)|h)|h)|h)|h)|h)|h)|h <;>
    have lim:=Nat.le_of_dvd (by decide) h <;> omega

private theorem separated {d : ℕ} [Fact d.Prime] (large : 11<d) (m n : ℕ)
    (le : m≤n) (divides : n^2-m^2∣124740) : ((m:ZMod d)^2)≠(n:ZMod d)^2 := by
  intro eq
  have mod : m^2 ≡ n^2 [MOD d] :=
    (ZMod.natCast_eq_natCast_iff ..).mp (by push_cast; exact eq)
  exact prime_cutoff large (dvd_trans ((Nat.modEq_iff_dvd' (Nat.pow_le_pow_left le 2)).mp mod) divides)

private theorem forbidden {d : ℕ} [Fact d.Prime] (large : 11<d) (a b c e : ℕ)
    (ab : unordered a b 1 3)
    (ce : unordered c e 2 4 ∨ unordered c e 4 6) :
    ¬Balanced ((a:ZMod d)^2) ((b:ZMod d)^2) ((c:ZMod d)^2) ((e:ZMod d)^2) := by
  have p := separated large 3 8 (by decide) (by decide)
  have q := separated large 2 12 (by decide) (by decide)
  have r := separated large 4 6 (by decide) (by decide)
  have p' := separated large 3 24 (by decide) (by decide)
  have q' := separated large 4 18 (by decide) (by decide)
  have r' := separated large 6 12 (by decide) (by decide)
  rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases ce with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    norm_num [Balanced] at * <;> tauto

private theorem frac_ext {a b : Fraction} (n : a.num=b.num) (v : a.den=b.den) : a=b := by
  cases a; cases b; congr

private theorem exclude_pairing {d s : ℕ} [Fact d.Prime] (large : 11<d)
    (xs : Fin 4 → U d) (labels : Fin 4 → Fraction) (fits : ∀ i,Fits s (xs i) (labels i))
    (unique : Function.Injective labels) (pos : ∀ i,0<(labels i).num) (small : ∀ i,(labels i).num≤3)
    (a b c e : Fin 4) (nd : [a,b,c,e].Nodup)
    (ab : (labels a).den=(labels b).den) (ce : (labels c).den=(labels e).den)
    (same : ∀ t,smallPair (labels a) (labels b) t=smallPair (labels c) (labels e) t)
    (bal : Balanced ((2*(xs a).val)^2) ((2*(xs b).val)^2) ((2*(xs c).val)^2) ((2*(xs e).val)^2)) :
    False := by
  simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,List.not_mem_nil,List.nodup_nil,
    not_or,and_true,true_and] at nd
  have cmp {x y : Fin 4} (ix : x≠y) (uv : (labels x).den=(labels y).den) :
      (labels x).num≠(labels y).num := fun eq=>ix (unique (frac_ext eq uv))
  have distinct : (labels a).den≠(labels c).den := by
    intro eq
    have := cmp (x:=a) (y:=b) (by tauto) ab
    have := cmp (x:=a) (y:=c) (by tauto) eq
    have := cmp (x:=a) (y:=e) (by tauto) (eq.trans ce)
    have := cmp (x:=b) (y:=c) (by tauto) (ab.symm.trans eq)
    have := cmp (x:=b) (y:=e) (by tauto) ((ab.symm.trans eq).trans ce)
    have := cmp (x:=c) (y:=e) (by tauto) ce
    have := pos a; have := pos b; have := pos c; have := pos e
    have := small a; have := small b; have := small c; have := small e
    omega
  have adm {i j : Fin 4} (ij : i≠j) (den : (labels i).den=(labels j).den) :=
    admit den (unique.ne ij) (pos i) (pos j) (small i) (small j) (fits i).positive
      (fits i).reduced (fits j).reduced
  have cla:=classify (adm (by tauto) ab) (adm (by tauto) ce) 0 (fun t=>by simpa [smallPair] using same t)
  rcases cla with ⟨eq,_,_⟩|⟨al,ar⟩
  · exact distinct eq
  have lv:=alternate_values ab al
  have rv:=alternate_values ce ar
  have dl : (labels a).den=1 ∨ (labels a).den=2 := lv.elim (fun h=>Or.inl h.1) (fun h=>Or.inr h.1)
  have dr : (labels c).den=1 ∨ (labels c).den=2 := rv.elim (fun h=>Or.inl h.1) (fun h=>Or.inr h.1)
  rw [doubled_sq (fits a) dl,doubled_sq (fits b) (ab▸dl),
    doubled_sq (fits c) dr,doubled_sq (fits e) (ce▸dr)] at bal
  rcases lv with ⟨lv,shapeL⟩|⟨lv,shapeL⟩ <;> rcases rv with ⟨rv,shapeR⟩|⟨rv,shapeR⟩
  · exact distinct (lv.trans rv.symm)
  · exact forbidden large _ _ _ _ shapeR shapeL ((swap_pairs ..).mpr bal)
  · exact forbidden large _ _ _ _ shapeL shapeR bal
  · exact distinct (lv.trans rv.symm)

/-- Four distinct reduced labels of numerator at most three cannot persist
at one product if their rational phase sums vanish and every denominator
occurs an even number of times. The lower bound on the prime permits the
finite signed-product comparisons after clearing the denominator two. -/
theorem impossible {d s : ℕ} [prime : Fact d.Prime] (large : 11<d) (cop : s.Coprime d)
    (xs : Fin 4 → U d) (labels : Fin 4 → Fraction) (fits : ∀ i,Fits s (xs i) (labels i))
    (unique : Function.Injective labels) (small : ∀ i,(labels i).num≤3)
    (evenDen : ∀ v, Even (((univ : Finset (Fin 4)).filter fun i=>(labels i).den=v).card))
    (zero : ∀ t,(∑ i,wave (labels i).num (labels i).den t)=0)
    (prodEq : xs 0*xs 1=xs 2*xs 3) : False := by
  have pos (i : Fin 4) : 0<(labels i).num := by
    obtain ⟨y,h,_⟩:=(fits i).lift
    have unit:=(ZMod.isUnit_iff_coprime _ _).mpr (cop.coprime_dvd_left (fits i).divides)
    by_contra! no
    rw [show (labels i).num=0 by omega,Nat.cast_zero] at h
    exact (mul_ne_zero unit.ne_zero y.ne_zero) h
  let W:=fun (i : Fin 4) t=>wave (labels i).num (labels i).den t
  have total (t : ℕ) : W 0 t+W 1 t+W 2 t+W 3 t=0 := by
    simpa [Fin.sum_univ_four,W,add_assoc] using zero t
  have matchWave (a b c e : Fin 4) (ab : (labels a).den=(labels b).den)
      (ce : (labels c).den=(labels e).den) (h : ∀ t,W a t+W b t+W c t+W e t=0) :
      ∀ t,smallPair (labels a) (labels b) t=smallPair (labels c) (labels e) t := by
    intro t; rw [sorted_wave ab,sorted_wave ce]
    change W a t+W b t=W c t+W e t
    rw [←sub_eq_zero,CharTwo.sub_eq_add,←add_assoc]; exact h t
  have prod : ((2*(xs 0).val)^2)*((2*(xs 1).val)^2)=((2*(xs 2).val)^2)*((2*(xs 3).val)^2) := by
    have p:=congrArg Units.val prodEq
    change (xs 0).val*(xs 1).val=(xs 2).val*(xs 3).val at p
    calc _ = (4*((xs 0).val*(xs 1).val))^2 := by ring
         _ = _ := by rw [p]; ring
  rcases grouped (fun i=>(labels i).den) evenDen with ⟨ab,ce⟩|⟨ac,be⟩|⟨ae,bc⟩
  · exact exclude_pairing large xs labels fits unique pos small 0 1 2 3 (by decide)
      ab ce (matchWave 0 1 2 3 ab ce total) (Or.inl prod)
  · exact exclude_pairing large xs labels fits unique pos small 0 2 1 3 (by decide)
      ac be (matchWave 0 2 1 3 ac be (fun t=>by simpa [add_assoc,add_left_comm,add_comm] using total t))
      (Or.inr (Or.inl prod))
  · exact exclude_pairing large xs labels fits unique pos small 0 3 1 2 (by decide)
      ae bc (matchWave 0 3 1 2 ae bc (fun t=>by simpa [add_assoc,add_left_comm,add_comm] using total t))
      (Or.inr (Or.inl (prod.trans (mul_comm ..))))

/-- At eleven the two alternating descriptions are compatible with equal
signed products. The four endings here represent 1, 2, 1/2, and −3/2.
This control concerns the phase baseline alone. -/
theorem eleven_control :
    (1:ZMod 11)*2=6*4 ∧ 2*(6:ZMod 11)=1 ∧ 2*(4:ZMod 11)= -3 ∧
    ∀ t,pair 1 1 2 t=pair 2 1 3 t := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun t=>?_⟩
  exact ((denom_one t).1).trans (alternating_word (v:=2) (i:=1) (j:=3)
    (Or.inr ⟨rfl,rfl,rfl⟩) t).symm

end

end PrimeFactors.OddPrefixSmallRationalProducts
