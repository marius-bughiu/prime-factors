import PrimeFactors.ChebyshevPrimeSample

/-! # Divisible candidates strictly above the radix quotient

An interval of J integers immediately above the public quotient can only
hit a multiple of a factor when the other factor falls just below a radix
multiple. The positive gap and the index of that multiple give a finite
count even when the radix exceeds both primes. -/
namespace PrimeFactors.AboveRadixWindowPopulation

open Finset MixedPrefixSample
open scoped Classical

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

/-- Every positive binary width is allowed, and equality at the lower end
of the interval is excluded. -/
def Admits (J p q : ℕ) : Prop := ∃ k t : ℕ, 0<k ∧ p*q/2^k<t ∧ t≤p*q/2^k+J ∧
  (p∣t ∨ q∣t)

noncomputable def hits (J : ℕ) : Finset (ℕ×ℕ) :=
  eligible.filter fun z => Admits J z.1 z.2

/-- A hit yields a positive excess e with p*e bounded by B*J. Both
inequalities permit equality at the upper endpoint of the original window. -/
theorem gap {p q B J t : ℕ} (bp : 0<B) (strict : p*q/B<t) (cap : t≤p*q/B+J)
    (dvd : p∣t) : ∃ m e : ℕ, t=p*m ∧ 0<m ∧ 0<e ∧ q+e=B*m ∧ p*e≤B*J := by
  obtain ⟨m,rfl⟩ := dvd
  have pos : 0<p*m := (Nat.zero_le _).trans_lt strict
  have more : p*q<p*(B*m) := by
    simpa only [Nat.mul_assoc, Nat.mul_comm m B] using (Nat.div_lt_iff_lt_mul bp).mp strict
  have lt : q<B*m := Nat.lt_of_mul_lt_mul_left more
  let e := B*m-q
  have eq : q+e=B*m := Nat.add_sub_of_le lt.le
  refine ⟨m,e,rfl,Nat.pos_of_mul_pos_left pos,Nat.sub_pos_of_lt lt,eq,?_⟩
  have left : B*(p*m)=p*q+p*e := by rw [←Nat.mul_add,eq]; ring
  have upper := Nat.mul_le_mul_left B cap
  rw [left,Nat.mul_add] at upper
  have division := Nat.div_add_mod (p*q) B
  omega

/-- The forced positive gap is precisely the distance from the companion
to the next radix multiple. -/
theorem remainder_gap {p q B J t : ℕ} (bp : 0<B) (small : J<p) (strict : p*q/B<t)
    (cap : t≤p*q/B+J) (dvd : p∣t) : p*(B-q%B)≤B*J := by
  obtain ⟨m,e,_,mp,ep,eq,area⟩ := gap bp strict cap dvd
  have eb : e<B := Nat.lt_of_mul_lt_mul_left
    (area.trans_lt ((Nat.mul_lt_mul_of_pos_left small bp).trans_eq (Nat.mul_comm B p)))
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero mp.ne'
  rw [Nat.mul_succ] at eq
  have repr : q=B*m+(B-e) := by omega
  have rem : q%B=B-e := by rw [repr,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  rw [rem,show B-(B-e)=e by omega]
  exact area

/-- In the widths strictly past 1024, the entire interval lies below the
dividing prime, even when the leading coefficient vanishes. -/
theorem wide {p q k J : ℕ} (budget : J≤2^128) (pl : X≤p) (qu : q<2*X) (width : 1025≤k) :
    p*q/2^k+J<p := by
  let B := (2:ℕ)^k
  have twiceQ : 2*q<B := (Nat.mul_lt_mul_of_pos_left qu (by decide : 0<2)).trans_le
    ((by decide +kernel : 2*(2*X)≤(2:ℕ)^1025).trans (Nat.pow_le_pow_right (by decide) width))
  have twiceJ : 2*J<p := ((Nat.mul_le_mul_left 2 budget).trans_lt
    (by decide +kernel : 2*2^128<X)).trans_le pl
  have half : 2*(p*q/B)<p := by
    apply Nat.lt_of_mul_lt_mul_right (a:=B)
    calc
      2*(p*q/B)*B = 2*((p*q/B)*B) := by ring
      _ ≤ 2*(p*q) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
      _ = p*(2*q) := by ring
      _ < p*B := Nat.mul_lt_mul_of_pos_left twiceQ ((Nat.two_pow_pos 1023).trans_le pl)
  change p*q/B+J<p
  omega

/-- The two positive integers encoding the companion have a total of
2^129 choices per width. This applies to every width, including 1024. -/
theorem bounds {p q k J t : ℕ} (budget : J≤2^128) (pl : X≤p) (qu : q<2*X)
    (strict : p*q/2^k<t) (cap : t≤p*q/2^k+J) (dvd : p∣t) :
    895≤k ∧ k≤1024 ∧ ∃ m e : ℕ,
      0<m ∧ m≤2^(1024-k) ∧ 0<e ∧ e≤2^(k-895) ∧ q+e=2^k*m := by
  let B := (2:ℕ)^k
  have bp : 0<B := Nat.two_pow_pos k
  obtain ⟨m,e,_,mp,ep,eq,area⟩ := gap bp strict cap dvd
  have pq : p*e≤B*2^128 := area.trans (Nat.mul_le_mul_left _ budget)
  have low : 895≤k := by
    have h := pl.trans ((Nat.le_mul_of_pos_right p ep).trans pq)
    change 2^1023 ≤ (2:ℕ)^k*2^128 at h
    rw [←pow_add] at h
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h
    omega
  have short : 2*J<p := ((Nat.mul_le_mul_left 2 budget).trans_lt
    (by decide +kernel : 2*2^128<X)).trans_le pl
  have twice : 2*e<B := by
    apply Nat.lt_of_mul_lt_mul_left (a:=p)
    calc
      p*(2*e) = 2*(p*e) := by ring
      _ ≤ 2*(B*J) := Nat.mul_le_mul_left _ area
      _ = (2*J)*B := by ring
      _ < p*B := Nat.mul_lt_mul_of_pos_right short bp
  have up : k≤1024 := by
    have le : B≤B*m := Nat.le_mul_of_pos_right _ mp
    have h : B<2*q := by omega
    have endpt : 2*q<2^1025 := (Nat.mul_lt_mul_of_pos_left qu (by decide : 0<2)).trans_eq
      (by decide +kernel)
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (h.trans endpt)
    omega
  have er : e≤2^(k-895) := by
    apply Nat.le_of_mul_le_mul_left (c:=X) _ (Nat.two_pow_pos 1023)
    have scale : B*2^128 = X*2^(k-895) := by
      change (2:ℕ)^k*2^128=2^1023*2^(k-895)
      rw [←pow_add,←pow_add]
      congr 1
      omega
    exact ((Nat.mul_le_mul_right e pl).trans pq).trans_eq scale
  have mr : m≤2^(1024-k) := by
    by_contra h
    have le := Nat.mul_le_mul_left B (Nat.succ_le_of_lt (Nat.lt_of_not_ge h))
    rw [Nat.mul_succ] at le
    have scale : B*2^(1024-k)=2^1024 := by
      change (2:ℕ)^k*2^(1024-k)=2^1024
      rw [←pow_add,Nat.add_sub_of_le up]
    rw [scale] at le
    have top : 2*X=2^1024 := by decide +kernel
    omega
  exact ⟨low,up,m,e,mp,mr,ep,er,eq⟩

private noncomputable def companions (k : ℕ) : Finset ℕ :=
  ((Icc 1 (2^(1024-k))) ×ˢ (Icc 1 (2^(k-895)))).image
    (fun z : ℕ×ℕ => 2^k*z.1-z.2)

private theorem block_card {k : ℕ} (wl : 895≤k) (wh : k≤1024) : (companions k).card≤2^129 := by
  rw [companions]
  refine card_image_le.trans_eq ?_
  rw [card_product,Nat.card_Icc,Nat.card_Icc]
  simp only [Nat.add_sub_cancel]
  rw [←pow_add]
  congr 1
  omega

private noncomputable def oneSide : Finset (ℕ×ℕ) :=
  (Icc 895 1024).biUnion fun k => Ico X (2*X) ×ˢ companions k

attribute [local irreducible] hits companions oneSide eligible primes

private theorem side_card : oneSide.card≤130*2^1152 := by
  have each (k) (h : k∈Icc 895 1024) : (Ico X (2*X) ×ˢ companions k).card≤X*2^129 := by
    rw [card_product,Nat.card_Ico,show 2*X-X=X by omega]
    exact Nat.mul_le_mul_left _ (block_card (mem_Icc.mp h).1 (mem_Icc.mp h).2)
  rw [oneSide]
  exact (card_biUnion_le_card_mul _ _ _ each).trans_eq (by rw [Nat.card_Icc]; decide +kernel)

private theorem side_mem {p q k J t : ℕ} (budget : J≤2^128) (pm : p∈Ico X (2*X)) (qu : q<2*X)
    (strict : p*q/2^k<t) (cap : t≤p*q/2^k+J) (dvd : p∣t) : (p,q)∈oneSide := by
  obtain ⟨lo,hi,m,e,mp,mr,ep,er,eq⟩ := bounds budget (mem_Ico.mp pm).1 qu strict cap dvd
  rw [oneSide,mem_biUnion]
  refine ⟨k,mem_Icc.mpr ⟨lo,hi⟩,mem_product.mpr ⟨pm,?_⟩⟩
  rw [companions,mem_image]
  exact ⟨(m,e),mem_product.mpr ⟨mem_Icc.mpr ⟨mp,mr⟩,mem_Icc.mpr ⟨ep,er⟩⟩,by
    change 2^k*m-e=q
    omega⟩

theorem capacity {J : ℕ} (budget : J≤2^128) : (hits J).card≤130*2^1153 := by
  have sub : hits J⊆oneSide ∪ oneSide.image Prod.swap := by
    rintro ⟨p,q⟩ h
    rw [hits,mem_filter] at h
    obtain ⟨eligiblePair,k,t,_,strict,cap,dv⟩ := h
    rw [eligible,sample,mem_filter] at eligiblePair
    obtain ⟨pm,qm,_,_,_⟩ := (mem_ordered (z:=(p,q)) (E:=fun _ => True)).mp eligiblePair.1
    rw [primes,mem_filter] at pm qm
    rcases dv with pd|qd
    · exact mem_union_left _ (side_mem budget pm.1 (mem_Ico.mp qm.1).2 strict cap pd)
    · rw [Nat.mul_comm p q] at strict cap
      exact mem_union_right _ (mem_image.mpr
        ⟨(q,p),side_mem budget qm.1 (mem_Ico.mp pm.1).2 strict cap qd,rfl⟩)
  calc
    (hits J).card ≤ _ := card_le_card sub
    _ ≤ oneSide.card+(oneSide.image Prod.swap).card := card_union_le ..
    _ ≤ 130*2^1152+130*2^1152 := Nat.add_le_add side_card (card_image_le.trans side_card)
    _ = 130*2^1153 := by decide +kernel

/-- Over every width and every positive offset through J, uniformly sampled
distinct 1024-bit primes conditioned on a 2048-bit product satisfy this rate. -/
theorem fraction {J : ℕ} (budget : J≤2^128) : 2^861*(hits J).card<eligible.card := by
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000)
  exact (Nat.mul_le_mul_left 21000000 (Nat.mul_le_mul_left (2^861) (capacity budget))).trans_lt
    ((by decide +kernel : 21000000*(2^861*(130*2^1153))≤2^2046).trans_lt
      ChebyshevPrimeSample.eligible_count)

end PrimeFactors.AboveRadixWindowPopulation
