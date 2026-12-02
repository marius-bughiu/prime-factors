import PrimeFactors.FermatPowerCollisionMenu
import PrimeFactors.UniformFiberBirthday

/-! # Exact birthday probabilities for independent Fermat powers

All input words are uniform over units with replacement. Fixing a product
of distinct primes gives independent uniform image coordinates by CRT. -/
namespace PrimeFactors.FermatPowerBirthday

open Finset UniformFiberBirthday
open private injective_card bothEquiv probability_nonneg probability_le_one from PrimeFactors.UniformFiberBirthday
open scoped Classical

abbrev U (n : ℕ) := (ZMod n)ˣ
def common (p q : ℕ) := (p-1).gcd (q-1)
def side (p q : ℕ) := (p-1)/common p q

private noncomputable def values (G : Type*) [CommGroup G] [Fintype G] (e : ℕ) :=
  univ.image (fun a : G=>a^e)

private noncomputable def output {G : Type*} [CommGroup G] [Fintype G] (e : ℕ) (u : G) : values G e :=
  ⟨u^e,mem_image.mpr ⟨u,mem_univ _,rfl⟩⟩

private theorem regular {G : Type*} [CommGroup G] [Fintype G] (e : ℕ) (b : values G e) :
    Nat.card {u : G // output e u=b}=(univ.filter fun u : G=>u^e=1).card := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have eq : (univ.filter (fun u : G=>output e u=b))=univ.filter fun u : G=>u^e=b.val := by
    ext x; simp [Subtype.ext_iff,output]
  rw [eq]
  obtain ⟨x,_,hx⟩:=mem_image.mp b.property
  exact MonoidHom.card_fiber_eq_of_mem_range (powMonoidHom (α:=G) e) ⟨x,hx⟩ ⟨1,one_pow _⟩

/-- All assignments of independent units have the same weight. The
number with no equal power outputs is an exact falling factorial times
the fiber multiplicity to the number of draws, also for m exceeding the image. -/
theorem full_distinct_count {p q : ℕ} [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime)
    (ne : p≠q) (m : ℕ) :
    Nat.card {w : Fin m→U (p*q) // Function.Injective (fun i=>(w i)^(p*q-1))} =
      (FermatPowerCollisionMenu.outputs (p*q)).card.descFactorial m * (common p q ^ 2)^m := by
  let e:=p*q-1
  let f:=@output (U (p*q)) _ _ e
  have reg (b) : Nat.card {u : U (p*q) // f u=b}=common p q^2 := by
    rw [show Nat.card {u : U (p*q) // f u=b} = _ from regular e b]
    have eq : (univ.filter fun u : U (p*q)=>u^e=1)=FermatPassPopulation.passing (p*q) e := by
      ext x; simp [FermatPassPopulation.passing]
    convert (congrArg Finset.card eq).trans (FermatPassPopulation.pass_count hp hq ne) using 1
    congr 1; ext x; simp
  have same (w : Fin m→U (p*q)) :
      Function.Injective (fun i=>(w i)^e) ↔ Function.Injective (f ∘ w) := by
    constructor
    · intro h i j eq; exact h (congrArg Subtype.val eq)
    · intro h i j eq; exact h (Subtype.ext eq)
  rw [Nat.card_congr (Equiv.subtypeEquivRight same),distinct_card f reg,Fintype.card_coe]
  have eq : values (U (p*q)) e=FermatPowerCollisionMenu.outputs (p*q) := by
    ext x; simp [values,FermatPowerCollisionMenu.outputs,e]
  rw [eq]

/-- Probability of at least one full-modulus Fermat-power collision. -/
noncomputable def fullRate (p q m : ℕ) : ℝ := 1-distinctProbability (side p q * side q p) m

/-- Probability of at least one collision modulo either prime. -/
noncomputable def eitherRate (p q m : ℕ) : ℝ :=
  1-distinctProbability (side p q) m*distinctProbability (side q p) m

theorem side_mul {p q : ℕ} : side p q*common p q=p-1 := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)

theorem side_pos {p q : ℕ} (pp : 1<p) : 0<side p q := by
  have e:=side_mul (p:=p) (q:=q)
  by_contra! h
  rw [show side p q=0 by omega,zero_mul] at e; omega

private theorem image_size {p q : ℕ} [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime) (ne : p≠q) :
    (FermatPowerCollisionMenu.outputs (p*q)).card=side p q*side q p := by
  have gp : 0<common p q:=Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt hp.one_lt)
  apply Nat.eq_of_mul_eq_mul_right (show 0<common p q^2 by positivity)
  have eq:=FermatPowerCollisionMenu.image_times_kernel hp hq ne
  have flip : common p q=common q p:=Nat.gcd_comm ..
  calc _ = (p-1)*(q-1) := eq
       _ = (side p q*common p q)*(side q p*common q p) := by rw [side_mul,side_mul]
       _ = _ := by rw [←flip]; ring

/-- Full power outputs are uniform on the Cartesian product of the two
local images, so the exact no-repeat probability is their birthday law. -/
theorem full_probability {p q : ℕ} [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime)
    (ne : p≠q) (m : ℕ) :
    (Nat.card {w : Fin m→U (p*q) // Function.Injective (fun i=>(w i)^(p*q-1))}:ℝ) /
        (Fintype.card (U (p*q)):ℝ)^m = 1-fullRate p q m := by
  rw [full_distinct_count hp hq ne,SingleBaseRepeat.unit_count hp hq ne,
    ←FermatPowerCollisionMenu.image_times_kernel hp hq ne,image_size hp hq ne]
  simp only [fullRate,sub_sub_cancel,distinctProbability,Nat.cast_mul,Nat.cast_pow,mul_pow,common]
  rw [mul_div_mul_right _ _ (by have := Nat.gcd_pos_of_pos_left (q-1) (Nat.sub_pos_of_lt hp.one_lt); positivity)]

/-- Unit CRT equivalence for the two prime coordinates. -/
noncomputable def crt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q) :
    U (p*q) ≃* U p × U q :=
  (Units.mapEquiv (ZMod.chineseRemainder ((Nat.coprime_primes hp hq).mpr ne)).toMulEquiv).trans MulEquiv.prodUnits

private theorem local_regular {p q e : ℕ} [NeZero p] (hp : p.Prime) (qp : 0<q)
    (he : e=p*q-1) (b : values (U p) e) :
    Nat.card {u : U p // output e u=b}=common p q := by
  letI : Fact p.Prime:=⟨hp⟩
  have H := FrobeniusFixedCounts.cyclic_count (U p) e
  have H' : (univ.filter (fun u : U p=>u^e=1)).card=e.gcd (Fintype.card (U p)) := by
    convert H using 1
  refine (regular e b).trans ?_
  calc _ = e.gcd (Fintype.card (U p)) := by
         convert H' using 1
         congr 1; ext x; simp
       _ = _ := by rw [(Nat.prime_iff_card_units _).mp hp,he,Nat.gcd_comm,
                        gcd_predecessor_product hp.pos qp,common]

/-- No repeat in either coordinate, stated on the original seed words.
A repeat at either prime includes every proper or global match. -/
theorem either_probability {p q : ℕ} [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime)
    (ne : p≠q) (m : ℕ) :
    (Nat.card {w : Fin m→U (p*q) //
        Function.Injective (fun i=>(crt hp hq ne ((w i)^(p*q-1))).1) ∧
        Function.Injective (fun i=>(crt hp hq ne ((w i)^(p*q-1))).2)}:ℝ) /
        (Fintype.card (U (p*q)):ℝ)^m = 1-eitherRate p q m := by
  letI : NeZero p:=⟨hp.ne_zero⟩
  letI : NeZero q:=⟨hq.ne_zero⟩
  let E:=p*q-1
  let er:=crt hp hq ne
  let A:=values (U p) E
  let B:=values (U q) E
  let F:=fun x : U (p*q)=>(output E (er x).1,output E (er x).2)
  have regP:=local_regular hp hq.pos rfl
  have regQ:=local_regular hq hp.pos (show E=q*p-1 by simp [E,Nat.mul_comm])
  have reg (v : A×B) : Nat.card {x : U (p*q) // F x=v}=common p q*common q p:=by
    have e:=er.toEquiv.subtypeEquiv (p:=fun x=>F x=v)
      (q:=fun x=> (output E x.1,output E x.2)=v) (fun _=>Iff.rfl)
    exact (Nat.card_congr e).trans (product_fibers _ _ regP regQ v)
  have size {a b : ℕ} [NeZero a] (pp : a.Prime) (qpos : 0<b) :
      Fintype.card (values (U a) (a*b-1))=side a b:=by
    have H:=seed_card _ (local_regular pp qpos rfl)
    rw [(Nat.prime_iff_card_units _).mp pp] at H
    exact Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt pp.one_lt)) (H.symm.trans side_mul.symm)
  have countP : Fintype.card A=side p q:=size hp hq.pos
  have countQ : Fintype.card B=side q p:=by dsimp [B,E]; rw [Nat.mul_comm p q]; exact size hq hp.pos
  let event:=fun w : Fin m→ A×B=>Function.Injective (Prod.fst ∘ w) ∧ Function.Injective (Prod.snd ∘ w)
  have word (w : Fin m→U (p*q)) :
      (Function.Injective (fun i=>(crt hp hq ne ((w i)^E)).1) ∧
       Function.Injective (fun i=>(crt hp hq ne ((w i)^E)).2)) ↔ event (F ∘ w) := by
    simp only [map_pow,event,Function.Injective,Function.comp_apply,F,
      Subtype.ext_iff,output,er]
    rfl
  have gpos : 0<common p q*common q p:=Nat.mul_pos
    (Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt hp.one_lt)) (Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt hq.one_lt))
  rw [Nat.card_congr (Equiv.subtypeEquivRight word),event_probability F reg gpos event]
  dsimp only [event]
  rw [Nat.card_congr (bothEquiv A B m),Nat.card_prod,
    injective_card,injective_card,
    Fintype.card_prod,countP,countQ]
  simp [eitherRate,distinctProbability,mul_pow,div_mul_div_comm]

/-- The union bound remains valid when there are more draws than labels. -/
theorem birthday_mul {d : ℕ} (hd : 0<d) (m : ℕ) :
    (1-distinctProbability d m)*(2*(d:ℝ)) ≤ (m:ℝ)^2 := by
  have pos : 0<(d:ℝ):=by exact_mod_cast hd
  by_cases hm : m≤d
  · have H:=distinct_probability_lower hd hm
    have H' : 1-distinctProbability d m ≤ (m:ℝ)*(m-1)/(2*d) := by linarith
    have H'' := (le_div_iff₀ (by positivity)).mp H'
    nlinarith [show (0:ℝ)≤m by positivity]
  · have hdm : d+1≤m:=by omega
    have h : (d:ℝ)+1≤m := by exact_mod_cast hdm
    have posD:=probability_nonneg d m
    nlinarith [sq_nonneg ((m:ℝ)-1),mul_nonneg posD pos.le]

theorem full_cap (p q m : ℕ) : fullRate p q m≤1 := by
  unfold fullRate; linarith [probability_nonneg (side p q*side q p) m]

theorem either_cap (p q m : ℕ) : eitherRate p q m≤1 := by
  unfold eitherRate
  linarith [mul_nonneg (probability_nonneg (side p q) m) (probability_nonneg (side q p) m)]

/-- Pointwise bounds in terms of the two prime predecessor sizes. -/
theorem rates_mul {p q X : ℕ} (xp : 0<X) (px : X≤p-1) (qx : X≤q-1) (m : ℕ) :
    fullRate p q m*(2*(X:ℝ)^2)≤(m:ℝ)^2*(common p q:ℝ)^2 ∧
    eitherRate p q m*(X:ℝ)≤(m:ℝ)^2*(common p q:ℝ) := by
  let L:=side p q
  let R:=side q p
  let G:=common p q
  have gl : G=common q p:=Nat.gcd_comm ..
  have left : (X:ℝ)≤(L:ℝ)*G := by exact_mod_cast px.trans_eq side_mul.symm
  have right : (X:ℝ)≤(R:ℝ)*G := by
    exact_mod_cast qx.trans_eq (side_mul (p:=q) (q:=p)).symm |>.trans_eq (congrArg (side q p * ·) gl.symm)
  have lh : 0<L:=side_pos (by omega)
  have rh : 0<R:=side_pos (by omega)
  have lpos : 0≤1-distinctProbability L m:=sub_nonneg.mpr (probability_le_one lh m)
  have rpos : 0≤1-distinctProbability R m:=sub_nonneg.mpr (probability_le_one rh m)
  have fpos : 0≤fullRate p q m:=sub_nonneg.mpr (probability_le_one (Nat.mul_pos lh rh) m)
  have hh:=birthday_mul (Nat.mul_pos lh rh) m
  rw [Nat.cast_mul] at hh
  constructor
  · have sqb:=mul_le_mul left right (by positivity) (by positivity)
    calc fullRate p q m*(2*(X:ℝ)^2) ≤ fullRate p q m*(2*((L:ℝ)*G*((R:ℝ)*G))) := by
           gcongr; simpa [sq] using sqb
         _ = (1-distinctProbability (L*R) m)*(2*((L:ℝ)*R))*(G:ℝ)^2 := by unfold fullRate L R; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  · have ub : eitherRate p q m≤(1-distinctProbability L m)+(1-distinctProbability R m) := by
      unfold eitherRate; nlinarith [mul_nonneg lpos rpos]
    have hb (d : ℕ) (dp : 0<d) (hs : (X:ℝ)≤(d:ℝ)*G) :
        (1-distinctProbability d m)*(X:ℝ)≤(m:ℝ)^2*G/2 := by
      have u:=mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr (probability_le_one dp m))
      have v:=mul_le_mul_of_nonneg_right (birthday_mul dp m) (show (0:ℝ)≤G by positivity)
      linarith only [u,v]
    have s:=mul_le_mul_of_nonneg_right ub (show (0:ℝ)≤X by positivity)
    linarith only [s,hb L lh left,hb R rh right]

end PrimeFactors.FermatPowerBirthday
