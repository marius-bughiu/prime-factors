import PrimeFactors.OneBitBytePrediction

/-! # A single dyadic prefix chosen before the public product

At any reduced dyadic denominator at least 32, four specially chosen
ordered unit pairs have one product remainder and one parity, while their
signed sum bytes are all distinct. The failing product class may depend
on the selected numerator. -/

namespace PrimeFactors.FixedDyadicBytePredictionLimit

open Finset AdaptiveByteFrequency AdaptiveByteReadings OneBitBytePrediction
open NinthPrefixRefinement (raw)
open private PrimeFactors.TripledDyadicPrefix.signed from PrimeFactors.TripledDyadicPrefix
open private PrimeFactors.OneBitBytePrediction.class_total from PrimeFactors.OneBitBytePrediction
open private PrimeFactors.AdaptiveByteFrequency.bounded from PrimeFactors.AdaptiveByteFrequency

private noncomputable def pairs (alternate : Bool) : Fin 4 → ℕ × ℕ :=
  ![(27,35),(21,45),(15,63),if alternate then (7,135) else (9,105)]

private noncomputable def total (alternate : Bool) (i : Fin 4) :=
  (pairs alternate i).1+(pairs alternate i).2

private theorem constants : ∀ f : Bool,
    (∀ i : Fin 4, let z:=pairs f i
      z.1*z.2=945 ∧ Odd z.1 ∧ Odd z.2) ∧
    ∀ i k : Fin 4,i≠k → total f i%256≠total f k%256 ∧ (total f i+total f k)%256≠0 := by
  decide +kernel

private theorem floor_pair {d : ℕ} (size : 5≤d) (i : Fin 4) :
    let z:=pairs (decide (d=6)) i
    (z.1/2^d+z.2/2^d)%2=if d=5 then 1 else 0 := by
  rcases eq_or_lt_of_le size with rfl|bigger
  · revert i; decide +kernel
  by_cases six : d=6
  · subst d; revert i; decide +kernel
  have large : 128≤2^d := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 7≤d)
  have cut : ∀ i : Fin 4,(pairs false i).1<128 ∧ (pairs false i).2<128 := by decide +kernel
  simp only [six,decide_false,if_neg (by omega : d≠5)]
  rw [Nat.div_eq_of_lt ((cut i).1.trans_le large),Nat.div_eq_of_lt ((cut i).2.trans_le large)]

private theorem floor_congr {w a b : ℕ} (eq : a≡b [MOD 2*w]) :
    a/w≡b/w [MOD 2] := by
  have e:=congrArg (· / w) (show a%(2*w)=b%(2*w) from eq)
  simpa only [Nat.mul_comm 2 w,Nat.mod_mul_right_div_self] using e

private theorem oriented_sign {u v : ℕ} (eq : TripledDyadicPrefix.oriented u=TripledDyadicPrefix.oriented v) :
    u≡v [MOD 256] ∨ (u+v)%256=0 := by
  unfold TripledDyadicPrefix.oriented PrimeFactors.TripledDyadicPrefix.signed at eq
  change u%256=v%256 ∨ _
  split_ifs at eq <;> omega

private theorem odd_square {t : ℕ} (odd : Odd t) : (t*t*945)%8=1 := by
  have tab : ∀ i : Fin 8,i.val%2=1 → (i.val*i.val*945)%8=1 := by decide +kernel
  have eq:=((Nat.mod_modEq t 8).mul (Nat.mod_modEq t 8)).mul_right 945
  exact Eq.trans eq.symm (tab ⟨_,Nat.mod_lt _ (by decide)⟩ (by change t%8%2=1; have:=Nat.odd_iff.mp odd; omega))

private theorem scale {d j : ℕ} (jo : Odd j) :
    ∃ t : ℕ, Odd t ∧ j*t≡1 [MOD 2*2^d] := by
  let w:=2^(d+1)
  have c:j.Coprime w := jo.coprime_two_right.pow_right _
  let t:=((j : ZMod w)⁻¹).val
  have inv : j*t≡1 [MOD w] := (ZMod.natCast_eq_natCast_iff ..).mp (by
    simp only [Nat.cast_mul,Nat.cast_one]
    exact ZMod.mul_val_inv c)
  have par:=inv.of_dvd (show 2∣w from dvd_pow_self 2 (by omega))
  change (j*t)%2=1%2 at par
  have odd:=Nat.odd_mul.mp (Nat.odd_iff.mpr par)
  exact ⟨t,odd.2,by simpa only [w,pow_succ,Nat.mul_comm (2^d) 2] using inv⟩

private theorem raw_scaled {d j t : ℕ} (size : 5≤d) (inv : j*t≡1 [MOD 2*2^d]) (i : Fin 4) :
    let z:=pairs (decide (d=6)) i
    raw (2^d) (t*z.1) (t*z.2) j=(j*(t*t*945)/2^d+(if d=5 then 1 else 0))%2 := by
  let z:=pairs (decide (d=6)) i
  have prod : z.1*z.2=945 := ((constants _).1 i).1
  have pos (x : ℕ) : j*(t*x)/2^d≡x/2^d [MOD 2] := by
    apply floor_congr
    simpa only [Nat.mul_assoc,one_mul] using inv.mul_right x
  have col := (pos z.1).add (pos z.2)
  have floors := floor_pair size i
  change (z.1/2^d+z.2/2^d)%2=_ at floors
  change (j*(t*z.1*(t*z.2))/2^d+j*(t*z.1)/2^d+j*(t*z.2)/2^d)%2=_
  rw [show t*z.1*(t*z.2)=t*t*945 by rw [←prod]; ring,Nat.add_assoc]
  apply (col.add_left _).trans
  apply Nat.ModEq.add_left
  change (z.1/2^d+z.2/2^d)%2=_%2
  rw [floors]; split <;> decide

private theorem distinct {t : ℕ} (odd : Odd t) (f : Bool) :
    Function.Injective (fun i : Fin 4=>TripledDyadicPrefix.oriented (t*(total f i))) := by
  intro i k eq
  by_contra diff
  obtain ⟨ne,neg⟩:=(constants f).2 i k diff
  have cop : Nat.Coprime 256 t := (show t.Coprime (2^8) from odd.coprime_two_right.pow_right _).symm
  rcases oriented_sign eq with plus|minus
  · exact ne (Nat.ModEq.cancel_left_of_coprime cop plus)
  · apply neg
    apply Nat.ModEq.cancel_left_of_coprime (c:=t) (m:=256) cop (b:=0)
    simpa only [Nat.mul_add,Nat.mul_zero] using minus

/-- All four rows even have the same integer product. The common factors
here are auxiliary unit representatives for the population of residue pairs. -/
theorem four_rows {d j : ℕ} (size : 5≤d) (jo : Odd j) :
    ∃ n b : ℕ, n%8=1 ∧
      ∃ z : Fin 4 → ℕ×ℕ,
        (∀ i, (z i).1*(z i).2=n ∧ Odd (z i).1 ∧ Odd (z i).2 ∧
          raw (2^d) (z i).1 (z i).2 j=b) ∧
        Function.Injective (fun i=>TripledDyadicPrefix.oriented ((z i).1+(z i).2)) := by
  obtain ⟨t,odd,inv⟩:=scale (d:=d) jo
  let f:=decide (d=6)
  refine ⟨t*t*945,(j*(t*t*945)/2^d+(if d=5 then 1 else 0))%2,odd_square odd,fun i=> (t*(pairs f i).1,t*(pairs f i).2),?_,?_⟩
  · intro i
    obtain ⟨prod,u,v⟩:=(constants f).1 i
    exact ⟨by dsimp only; rw [←prod]; ring,odd.mul u,odd.mul v,raw_scaled size inv i⟩
  · simpa only [total,Nat.mul_add] using distinct odd f

/-- A raw inclusive Jacobi-prefix parity on canonical unit representatives. -/
noncomputable def bit {h : ℕ} (r : U h) (w j : ℕ) (a : U h) : Bool :=
  decide (raw w a.val.val (a⁻¹*r).val.val j=1)

private theorem orient_reduce {s t : ℕ} (h : s≡t [MOD 256]) :
    TripledDyadicPrefix.oriented s=TripledDyadicPrefix.oriented t := by
  have small := h.of_dvd (by decide : 8∣256)
  change s%8=t%8 at small
  change s%256=t%256 at h
  unfold TripledDyadicPrefix.oriented PrimeFactors.TripledDyadicPrefix.signed
  rw [small]; split <;> omega

private theorem raw_reduce {d h p q : ℕ} (hd : 0<d) (dh : d≤h) (po : Odd p) (qo : Odd q)
    (j : ℕ) : raw (2^d) (p%2^h) (q%2^h) j=raw (2^d) p q j := by
  have wp:0<2^d:=by positivity
  have two:2∣2^d:=dvd_pow_self 2 hd.ne'
  have dh' : 2^d∣2^h:=pow_dvd_pow 2 dh
  have two' : 2∣2^h:=two.trans dh'
  have odd (x : ℕ) (xo : Odd x) : Odd (x%2^h) :=
    Nat.odd_iff.mpr ((Nat.mod_mod_of_dvd _ two').trans (Nat.odd_iff.mp xo))
  have a:=DyadicParityLaneCollapse.reduce_factors wp two (odd p po) (odd q qo) j
  have b:=DyadicParityLaneCollapse.reduce_factors wp two po qo j
  rw [Nat.mod_mod_of_dvd p dh',Nat.mod_mod_of_dvd q dh'] at a
  exact a.trans b.symm

/-- Actual distinct primes in the two residue classes have precisely the
displayed bit at every proper numerator on the chosen grid. -/
theorem actual_bit {d h p q j : ℕ} (dp : 0<d) (dh : d≤h) (r a : U h)
    (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (proper : j<2^d)
    (po : Odd p) (qo : Odd q) (ap : a.val.val=p%2^h) (bp : (a⁻¹*r).val.val=q%2^h) :
    bit r (2^d) j a=decide (((JacobiEighthParity.characterSum (p*q) (j*(p*q)/2^d) : ZMod 2).val)=1) := by
  unfold bit
  rw [ap,bp,raw_reduce dp dh po qo,TripledDyadicPrefix.actual pp qp ne proper,ZMod.val_natCast,
    Nat.mod_eq_of_lt (show TripledDyadicPrefix.raw j (2^d) p q<2 from Nat.mod_lt _ (by decide))]

/-- On equal-weight byte classes, one occurrence of the same Boolean in all
four classes prevents even the best decoder from attaining half. -/
theorem common_bit_loss {h : ℕ} (depth : 8≤h) (r : U h) (gate : r.val.val%8=1)
    (read : U h → Bool) (b : Bool)
    (cover : ∀ s∈answers r.val.val, ∃ a : U h,output r a=s ∧ read a=b) (g : Bool → ℕ) :
    score r read g < 2*2^(h-3) := by
  obtain ⟨lo,hl,hi,hh,_,bound,_,_⟩:=optimal depth r gate read
  have low:=PrimeFactors.OneBitBytePrediction.class_total depth r gate read lo
  have high:=PrimeFactors.OneBitBytePrediction.class_total depth r gate read hi
  rw [if_pos hl] at low
  rw [if_pos hh] at high
  have pos (s : ℕ) (hs : s∈answers r.val.val) : 0<count r read b s := by
    obtain ⟨a,hs',hb⟩:=cover s hs
    exact card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hs',hb⟩⟩
  have x:=pos lo hl
  have y:=pos hi hh
  have le:=bound g
  cases b <;> omega

/-- For each fixed reduced dyadic site with denominator at least 32, there
is a single compatible public product ending at every finer precision where
all prediction rules from that bit fall strictly short of half. The product
class is selected after the numerator. -/
theorem fixed_site {d j : ℕ} (size : 5≤d) (jo : Odd j) :
    ∃ n : ℕ,n%8=1 ∧ ∀ h : ℕ,8≤h → d≤h →
      ∃ r : U h,r.val.val=n%2^h ∧ ∀ g : Bool → ℕ,score r (bit r (2^d) j) g<2*2^(h-3) := by
  obtain ⟨n,b,gate,z,rows,inj⟩:=four_rows size jo
  refine ⟨n,gate,?_⟩
  intro h depth dh
  have odd : Odd n := Nat.odd_iff.mpr (by omega)
  let unit (x : ℕ) (o : Odd x) : U h:=ZMod.unitOfCoprime x (o.coprime_two_right.pow_right h)
  let r:=unit n odd
  let a (i : Fin 4):=unit (z i).1 (rows i).2.1
  let c (i : Fin 4):=unit (z i).2 (rows i).2.2.1
  have val (x : ℕ) (o : Odd x) : (unit x o).val.val=x%2^h := ZMod.val_natCast ..
  have partner (i : Fin 4) : (a i)⁻¹*r=c i := by
    have prod : a i*c i=r := by
      apply Units.ext
      change ((z i).1 : ZMod (2^h))*(z i).2=n
      exact_mod_cast congrArg (fun x : ℕ=>(x : ZMod (2^h))) (rows i).1
    rw [←prod,inv_mul_cancel_left]
  have low : 256∣2^h:=pow_dvd_pow 2 depth
  have ok : r.val.val%8=1 := by rw [val n odd,Nat.mod_mod_of_dvd _ ((by decide : 8∣256).trans low),gate]
  have out (i : Fin 4) : output r (a i)=TripledDyadicPrefix.oriented ((z i).1+(z i).2) := by
    unfold output
    rw [partner,val _ (rows i).2.1,val _ (rows i).2.2.1]
    exact orient_reduce (((Nat.mod_modEq _ _).add (Nat.mod_modEq _ _)).of_dvd low)
  have parity (i : Fin 4) : bit r (2^d) j (a i)=decide (b=1) := by
    unfold bit
    rw [partner,val _ (rows i).2.1,val _ (rows i).2.2.1,raw_reduce (by omega) dh (rows i).2.1 (rows i).2.2.1,(rows i).2.2.2]
  let label (i : Fin 4):=output r (a i)
  have sub : univ.image label ⊆ answers r.val.val := by
    intro s hs
    obtain ⟨i,_,rfl⟩:=mem_image.mp hs
    rw [show label i=value r.val.val (code r (a i)) from decode_output depth r _ ok]
    exact mem_image_of_mem _ (mem_range.mpr (PrimeFactors.AdaptiveByteFrequency.bounded r (a i)))
  have unique : Function.Injective label := by
    intro i k eq
    exact inj ((out i).symm.trans (eq.trans (out k)))
  have complete : univ.image label=answers r.val.val := by
    apply eq_of_subset_of_card_le sub
    rw [card_image_of_injective _ unique,card_answers ok]
    simp
  refine ⟨r,val n odd,fun g=>common_bit_loss depth r ok _ (decide (b=1)) ?_ g⟩
  intro s hs
  rw [←complete] at hs
  obtain ⟨i,_,eq⟩:=mem_image.mp hs
  exact ⟨a i,eq,parity i⟩

/-- Every positive proper dyadic fraction below 1/16 has reduced denominator
at least 32. The earlier uniform bound therefore fails for a fixed choice
of any such site. -/
theorem before_sixteenth {d j : ℕ} (jo : Odd j) (early : 16*j<2^d) :
    ∃ n : ℕ,n%8=1 ∧ ∀ h : ℕ,8≤h → d≤h →
      ∃ r : U h,r.val.val=n%2^h ∧ ∀ g : Bool → ℕ,score r (bit r (2^d) j) g<2*2^(h-3) := by
  apply fixed_site _ jo
  by_contra small
  have cap : 2^d≤16 := Nat.pow_le_pow_right (by decide : 0<2) (by omega : d≤4)
  have := Nat.odd_iff.mp jo
  omega

end PrimeFactors.FixedDyadicBytePredictionLimit
