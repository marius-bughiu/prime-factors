import PrimeFactors.LargeDyadicBytePredictionLimit

/-! # Quantitative prediction limit from 32 translated factor endings

For each of three nonexceptional transcripts, at most twenty of every
32 shifts of a first ending give either designated parity. Each fixed
shift permutes the corresponding signed-byte class. -/

namespace PrimeFactors.FineDyadicBytePredictionRate

open Finset AdaptiveByteFrequency AdaptiveByteReadings OneBitBytePrediction
open FixedDyadicBytePredictionLimit LargeDyadicBytePredictionLimit
open NinthPrefixRefinement (raw)
open private PrimeFactors.DyadicPredictionOrbit.neg32 PrimeFactors.DyadicPredictionOrbit.neg_cast
  PrimeFactors.DyadicPredictionOrbit.shift_sum PrimeFactors.DyadicPredictionOrbit.shift_prod
  PrimeFactors.DyadicPredictionOrbit.floor16 from PrimeFactors.DyadicPredictionOrbit
open private PrimeFactors.LargeDyadicBytePredictionLimit.sloped PrimeFactors.LargeDyadicBytePredictionLimit.raw_classes
  from PrimeFactors.LargeDyadicBytePredictionLimit
open private PrimeFactors.FixedDyadicBytePredictionLimit.orient_reduce
  PrimeFactors.FixedDyadicBytePredictionLimit.floor_congr from PrimeFactors.FixedDyadicBytePredictionLimit
open private PrimeFactors.AdaptiveByteFrequency.odd PrimeFactors.AdaptiveByteFrequency.same_product
  from PrimeFactors.AdaptiveByteFrequency
open private PrimeFactors.OneBitBytePrediction.score_split PrimeFactors.OneBitBytePrediction.class_total
  from PrimeFactors.OneBitBytePrediction

private abbrev neg (x : ℕ) := PrimeFactors.DyadicPredictionOrbit.neg32 x

private def halfBit (A B c k : ℕ) := ((A+k)/16+(B+neg (c*k))/16)%2

/-- An odd multiplier only permutes the 32 positions in a local count. -/
private theorem window (A B c j P : ℕ) (jo : Odd j) (slope : c=9 ∨ c=17 ∨ c=25)
    (b : Bool) : (∑ t : Fin 32, if decide ((P+(A+j*t.val)/16+(B+j*neg (c*t.val))/16)%2=1)=b
      then 1 else 0) ≤ (20 : ℕ) := by
  let f (t : Fin 32) : Fin 32:=⟨(A+j*t.val)%32,Nat.mod_lt _ (by decide)⟩
  let D:=(B+c*A)%32
  have cop: (32 : ℕ).Coprime j := (show j.Coprime (2^5) from jo.coprime_two_right.pow_right 5).symm
  have inj : Function.Injective f := by
    intro x y eq
    have same : A+j*x.val≡A+j*y.val [MOD 32] := congrArg Fin.val eq
    have canc:=Nat.ModEq.cancel_left_of_coprime cop (same.add_left_cancel' A)
    exact Fin.ext ((Nat.mod_eq_of_lt x.isLt).symm.trans (Eq.trans canc (Nat.mod_eq_of_lt y.isLt)))
  let e:=((if b then 1 else 0)+P)%2
  have relate (t : Fin 32) :
      (decide ((P+(A+j*t.val)/16+(B+j*neg (c*t.val))/16)%2=1)=b) ↔
        halfBit 0 D c (f t).val=e := by
    have jt : A+j*t.val≡(f t).val [MOD 32] := (Nat.mod_modEq _ 32).symm
    have neg' : B+j*neg (c*t.val)≡D+neg (c*(f t).val) [MOD 32] := by
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      have g : (A:ZMod 32)+(j:ZMod 32)*(t.val:ZMod 32)=(f t).val := by
        simpa only [Nat.cast_add,Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff ..).mpr jt
      have dd : (D : ZMod 32)=B+c*A := by
        simpa only [Nat.cast_add,Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff ..).mpr
          (Nat.mod_modEq (B+c*A) 32)
      simp only [neg,Nat.cast_add,Nat.cast_mul,PrimeFactors.DyadicPredictionOrbit.neg_cast,dd]
      rw [←g]; ring
    have eq:=(PrimeFactors.DyadicPredictionOrbit.floor16 jt).add
      (PrimeFactors.DyadicPredictionOrbit.floor16 neg')
    have sum : ((A+j*t.val)/16+(B+j*neg (c*t.val))/16)%2=halfBit 0 D c (f t).val := by
      simpa only [halfBit,zero_add] using eq
    dsimp only [e]
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true,decide_eq_false_iff_not,
      decide_eq_true_eq] <;> omega
  have perm : (∑ t : Fin 32,if halfBit 0 D c (f t).val=e then 1 else 0) =
      ∑ k : Fin 32,if halfBit 0 D c k.val=e then 1 else 0 :=
    Fintype.sum_bijective f ⟨inj,Finite.surjective_of_injective inj⟩ _ _ (fun _=>rfl)
  have tab : ∀ b : Fin 32,∀ c∈([9,17,25] : List ℕ),∀ e : Fin 2,
      (∑ k : Fin 32,if halfBit 0 b.val c k.val=e.val then 1 else 0)≤(20:ℕ) := by decide +kernel
  calc
    _ = ∑ t : Fin 32,if halfBit 0 D c (f t).val=e then 1 else 0 :=
      sum_congr rfl fun t _=>by simp only [relate t]
    _ = _ := perm
    _ ≤ _ := tab ⟨D,Nat.mod_lt _ (by decide)⟩ _
      (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using slope) ⟨e,Nat.mod_lt _ (by decide)⟩

private noncomputable def shift {h : ℕ} (depth : 5≤h) (L : ℕ) (evenL : Even L)
    (t : Fin 32) (a : U h) : U h :=
  ZMod.unitOfCoprime (a.val.val+L*t.val)
    (((PrimeFactors.AdaptiveByteFrequency.odd depth a).add_even (evenL.mul_right t.val)).coprime_two_right.pow_right h)

private theorem shift_inj {h : ℕ} (depth : 5≤h) (L : ℕ) (evenL : Even L) (t : Fin 32) :
    Function.Injective (shift depth L evenL t) := by
  intro a b eq
  have ve:=congrArg (fun u : U h=>(u:ZMod (2^h))) eq
  apply Units.ext
  simpa only [shift,ZMod.coe_unitOfCoprime,Nat.cast_add,ZMod.natCast_zmod_val,add_left_inj] using ve

private theorem local_counts {d h j : ℕ} (large : 9≤d) (dh : d≤h) (jo : Odd j)
    (r a : U h) (gate : r.val.val%8=1) (other : code r a≠(exceptional r.val.val).val) (b : Bool)
    {L : ℕ} (lp : 0<L) (ll : 32∣L) (wp : 2^d=16*L) (evenL : Even L) (depth : 5≤h) :
    (∀ t,output r (shift depth L evenL t a)=output r a) ∧
    (∑ t : Fin 32,if bit r (2^d) j (shift depth L evenL t a)=b then 1 else 0)≤(20:ℕ) := by
  let p:=a.val.val
  let q:=(a⁻¹*r).val.val
  have old := PrimeFactors.AdaptiveByteFrequency.same_product r a
  obtain ⟨c,cs,ratio⟩:=PrimeFactors.LargeDyadicBytePredictionLimit.sloped (p:=p) (q:=q) gate
    (old.of_dvd (show 32∣2^h from pow_dvd_pow 2 depth)) other
  let A:=j*p/L
  let B:=j*q/L
  let P:=j*(p*q)/(16*L)
  have row (t : Fin 32) : output r (shift depth L evenL t a)=output r a ∧
      bit r (2^d) j (shift depth L evenL t a)=decide ((P+(A+j*t.val)/16+(B+j*neg (c*t.val))/16)%2=1) := by
    let x:=p+L*t.val
    let u:=neg (c*t.val)
    let y:=q+L*u
    let X:=shift depth L evenL t a
    have xo : Odd x:=(PrimeFactors.AdaptiveByteFrequency.odd depth a).add_even (evenL.mul_right _)
    have yo : Odd y:=(PrimeFactors.AdaptiveByteFrequency.odd depth (a⁻¹*r)).add_even (evenL.mul_right _)
    have prod : x*y≡p*q [MOD 2*(2^d)] := by
      rw [wp,←Nat.mul_assoc]; exact PrimeFactors.DyadicPredictionOrbit.shift_prod ll ratio
    have div : 2^d∣2^h:=pow_dvd_pow 2 dh
    have ax : X.val.val≡x [MOD 2^d] := by
      change ((x:ZMod (2^h)).val)≡x [MOD 2^d]
      rw [ZMod.val_natCast]; exact (Nat.mod_modEq _ _).of_dvd div
    have actual:= (PrimeFactors.AdaptiveByteFrequency.same_product r X).of_dvd div
    have target : x*y≡r.val.val [MOD 2^d] := (prod.of_dvd (dvd_mul_left _ _)).trans (old.of_dvd div)
    have ay : (X⁻¹*r).val.val≡y [MOD 2^d] :=
      Nat.ModEq.cancel_left_of_coprime (xo.coprime_two_right.pow_right d).symm
        (((ax.symm.mul_right _).trans actual).trans target.symm)
    have small : 256∣2^d:=pow_dvd_pow 2 (show 8≤d by omega)
    constructor
    · apply PrimeFactors.FixedDyadicBytePredictionLimit.orient_reduce
      exact ((ax.add ay).of_dvd small).trans (PrimeFactors.DyadicPredictionOrbit.shift_sum ll cs)
    · have eq:=PrimeFactors.LargeDyadicBytePredictionLimit.raw_classes (by omega : 0<d)
        (PrimeFactors.AdaptiveByteFrequency.odd depth X) (PrimeFactors.AdaptiveByteFrequency.odd depth (X⁻¹*r)) xo yo ax ay j
      change decide (raw (2^d) X.val.val (X⁻¹*r).val.val j=1)=_
      rw [eq,wp]
      have quot (z k : ℕ) : j*(z+L*k)/(16*L)=(j*z/L+j*k)/16 := by
        rw [Nat.mul_comm 16 L,←Nat.div_div_eq_div_mul,show j*(z+L*k)=j*z+L*(j*k) by ring,
          Nat.add_mul_div_left _ _ lp]
      have pc:=PrimeFactors.FixedDyadicBytePredictionLimit.floor_congr (prod.mul_left j)
      rw [wp] at pc
      change decide ((j*(x*y)/(16*L)+j*(p+L*t.val)/(16*L)+j*(q+L*u)/(16*L))%2=1)=_
      rw [quot,quot]
      exact congrArg (fun n : ℕ=> decide (n=1)) ((pc.add_right _).add_right _)
  refine ⟨fun t=>(row t).1,?_⟩
  calc
    _ = ∑ t : Fin 32,if decide ((P+(A+j*t.val)/16+(B+j*neg (c*t.val))/16)%2=1)=b then 1 else 0 :=
      sum_congr rfl fun t _=>by rw [(row t).2]
    _ ≤ _ := window A B c j P jo cs b

/-- Double-count a finite class over 32 injective translations preserving
that class. Equal translated totals convert the local ceiling to a rate. -/
private theorem double_count {A : Type*} [DecidableEq A] (S : Finset A) (move : Fin 32 → A → A)
    (inj : ∀ t,Function.Injective (move t)) (closed : ∀ t,∀ a∈S,move t a∈S)
    (hit : A → ℕ) (rows : ∀ a∈S,(∑ t : Fin 32,hit (move t a))≤20) :
    32*(∑ a∈S,hit a)≤20*S.card := by
  have perm (t : Fin 32) : S.image (move t)=S := by
    apply eq_of_subset_of_card_le
    · exact fun a ha=>by obtain ⟨x,hx,rfl⟩:=mem_image.mp ha; exact closed t x hx
    · rw [card_image_of_injective _ (inj t)]
  have same (t : Fin 32) : ∑ a∈S,hit (move t a)=∑ a∈S,hit a := by
    calc
      _ = ∑ a∈S.image (move t),hit a := (sum_image (inj t).injOn).symm
      _ = _ := by rw [perm]
  calc
    _ = ∑ t : Fin 32,∑ a∈S,hit (move t a) := by simp [same]
    _ = ∑ a∈S,∑ t : Fin 32,hit (move t a) := sum_comm
    _ ≤ ∑ _a∈S,20 := sum_le_sum fun a ha=>rows a ha
    _ = _ := by simp [Nat.mul_comm]

/-- At most 20/32 of each ordinary (nonexceptional) byte class gives either
specified Boolean. Equivalently, at least 12/32 gives its opposite. -/
theorem regular_count {d h j : ℕ} (large : 9≤d) (dh : d≤h) (jo : Odd j) (r : U h)
    (gate : r.val.val%8=1) (b : Bool) (s : ℕ)
    (regular : s≠value r.val.val (exceptional r.val.val).val) :
    32*count r (bit r (2^d) j) b s≤20*2^(h-3) := by
  classical
  let L:=2^(d-4)
  have wp : 2^d=16*L := by
    change 2^d=2^4*2^(d-4)
    rw [←pow_add,show 4+(d-4)=d by omega]
  have ll : 32∣L:=pow_dvd_pow 2 (show 5≤d-4 by omega)
  have evenL:Even L:=even_iff_two_dvd.mpr ((by decide : 2∣32).trans ll)
  have depth : 5≤h:=by omega
  let S:=univ.filter (fun a : U h=>output r a=s)
  let hit:=fun a : U h => if bit r (2^d) j a=b then (1:ℕ) else 0
  let mv:=shift depth L evenL
  have loc (a : U h) (ha : a∈S) :
      (∀ t,output r (mv t a)=output r a) ∧ (∑ t : Fin 32,hit (mv t a))≤20 := by
    have other : code r a≠(exceptional r.val.val).val := by
      intro eq; apply regular
      rw [←(mem_filter.mp ha).2,decode_output (by omega) r a gate,eq]
    exact local_counts large dh jo r a gate other b (by dsimp [L]; positivity) ll wp evenL depth
  have within (t : Fin 32) (a : U h) (ha : a∈S) : mv t a∈S :=
    mem_filter.mpr ⟨mem_univ _,((loc a ha).1 t).trans (mem_filter.mp ha).2⟩
  have double:=double_count S mv (shift_inj depth L evenL) within hit (fun a ha=>(loc a ha).2)
  have total : ∑ a∈S,hit a=count r (bit r (2^d) j) b s := by
    simp only [S,hit,count,sum_boole,filter_filter,Nat.cast_id]
  rw [total] at double
  have card : S.card ≤ 2^(h-3) := by
    change (univ.filter (fun a : U h=>output r a=s)).card≤_
    rw [output_count (by omega) r gate]; split <;> simp
  exact double.trans (Nat.mul_le_mul_left _ card)

private theorem ordinary_total {d h j : ℕ} (large : 9≤d) (dh : d≤h) (r : U h)
    (gate : r.val.val%8=1) (s : ℕ) :
    count r (bit r (2^d) j) false s+count r (bit r (2^d) j) true s≤2^(h-3) := by
  rw [PrimeFactors.OneBitBytePrediction.class_total (by omega) r gate]; split <;> simp

private theorem population {h : ℕ} (depth : 8≤h) : Fintype.card (U h)=4*2^(h-3) := by
  rw [ZMod.card_units_eq_totient,Nat.totient_prime_pow Nat.prime_two (by omega),
    show h-1=2+(h-3) by omega,pow_add]
  simp

/-- If both predictions avoid the exceptional byte, at most 5/16 of ordered
pairs receive a correct prediction, uniformly in the public product. -/
theorem ordinary_guesses {d h j : ℕ} (large : 9≤d) (dh : d≤h) (jo : Odd j) (r : U h)
    (gate : r.val.val%8=1) (g : Bool → ℕ)
    (ordinary : ∀ b,g b≠value r.val.val (exceptional r.val.val).val) :
    16*score r (bit r (2^d) j) g≤5*Fintype.card (U h) := by
  have f:=regular_count large dh jo r gate false (g false) (ordinary false)
  have t:=regular_count large dh jo r gate true (g true) (ordinary true)
  rw [PrimeFactors.OneBitBytePrediction.score_split,population (by omega)]
  omega

/-- Any guess based on a single odd-numerator prefix at denominator at least
512 is correct on at most 13/32 of the ordered residue pairs. -/
theorem ceiling {d h j : ℕ} (large : 9≤d) (dh : d≤h) (jo : Odd j) (r : U h)
    (gate : r.val.val%8=1) (g : Bool → ℕ) :
    32*score r (bit r (2^d) j) g≤13*Fintype.card (U h) := by
  let e:=value r.val.val (exceptional r.val.val).val
  have F:=ordinary_total (j:=j) large dh r gate (g false)
  have T:=ordinary_total (j:=j) large dh r gate (g true)
  rw [PrimeFactors.OneBitBytePrediction.score_split,population (by omega)]
  by_cases f:g false=e
  · by_cases t:g true=e
    · rw [←f] at t; rw [t]; omega
    · have h:=regular_count large dh jo r gate true (g true) t; omega
  · have h:=regular_count large dh jo r gate false (g false) f; omega

/-- The factor 20 cannot be decreased for an arbitrary single local orbit. -/
theorem local_example : (∑ k : Fin 32,if halfBit 0 29 9 k.val=1 then 1 else 0)=(20:ℕ) := by
  decide +kernel

private def partner17 (a : ℕ) := (17*a^127)%512

private noncomputable def true_rows (s : ℕ) :=
  ((range 256).filter fun i=>let a:=2*i+1; let b:=partner17 a
    TripledDyadicPrefix.oriented (a+b)=s ∧ raw 512 a b 1=1).card

/-- All 256 ordered endings for public remainder 17 at width 512.
The best predictor earns 64+36−14=86 correct rows. -/
theorem example_512 :
    (∀ i : Fin 256,(2*i.val+1)*partner17 (2*i.val+1)%512=17) ∧
    ([18,34,162,210] : List ℕ).map true_rows=[28,36,28,14] := by
  decide +kernel

end PrimeFactors.FineDyadicBytePredictionRate
