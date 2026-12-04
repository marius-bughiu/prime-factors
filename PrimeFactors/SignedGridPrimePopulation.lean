import PrimeFactors.SignedBinaryWeight
import PrimeFactors.SignedFourDigitWindow
import PrimeFactors.SquareRootPhasePopulation

/-! # Frequency of factors whose signed binary digits lie on a grid

The event concerns the canonical nonadjacent signed expansion of either
prime, at any weight and any stride greater than one. The denominator counts
distinct 1024-bit primes conditioned on an actual 2048-bit product. -/
namespace PrimeFactors.SignedGridPrimePopulation
open Finset SignedBinaryWeight MixedPrefixSample

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

/-- All occupied canonical positions are divisible by a single stride. -/
def OnGrid (p : ℕ) : Prop := ∃ d : ℕ, 2≤d ∧ ∀ a∈target p, d∣a.1

noncomputable def hits (s : Finset (ℕ×ℕ)) := by
  classical exact s.filter fun z => OnGrid z.1 ∨ OnGrid z.2

private theorem top_digit {p : ℕ} (width : 2^1023≤p ∧ p<2^1024) :
    ∃ ys E, target p=ys++[(E,true)] ∧ (E=1023 ∨ E=1024) := by
  have rep := (target_spec p).1
  have apart := (target_spec p).2.2.1
  have lo : (2:ℤ)^1023≤p := by exact_mod_cast width.1
  have hi : (p:ℤ)<2^1024 := by exact_mod_cast width.2
  rcases (target p).eq_nil_or_concat' with nil|⟨ys,⟨E,s⟩,eq⟩
  · rw [nil] at rep
    simp [value] at rep
    omega
  rw [eq] at apart rep
  obtain ⟨ord,_,gap⟩ := List.pairwise_append.mp apart
  have strict := ord.imp (show ∀ {a b : Digit}, a.1+2≤b.1 → a.1<b.1 by omega)
  have limits (a : Digit) (ha : a∈ys) : a.1<E-1 := by
    have := gap a ha (E,s) (by simp)
    dsimp at this
    omega
  have rem : |value ys|<(2:ℤ)^(E-1) := SignedFourDigitWindow.abs_value_lt strict limits
  have ⟨lower,upper⟩ := abs_lt.mp rem
  have rep' : value ys+sign s*2^E=(p:ℤ) := by simpa [value,term] using rep
  have topPos : 0<E := by
    by_contra! h
    have e : E=0 := by omega
    rw [e] at rem rep'
    cases s <;> simp [sign] at rep' rem <;> omega
  have dbl : (2:ℤ)^E=2^(E-1)*2 := by
    conv_lhs => rw [show E=(E-1)+1 by omega,pow_succ]
  cases s with
  | false =>
    simp [sign] at rep'
    have h : (0:ℤ)<2^(E-1) := by positivity
    omega
  | true =>
    simp [sign] at rep'
    have hE : E=1023 ∨ E=1024 := by
      by_contra! bad
      rcases lt_or_ge E 1023 with small|large
      · have cap := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show E+1≤1023 by omega)
        rw [pow_succ] at cap
        omega
      · have cap := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show 1024≤E-1 by omega)
        omega
    exact ⟨ys,E,eq,hE⟩

/-- Values of all ternary digit assignments on positions r,2r,...,mr. -/
private noncomputable def interiors (r : ℕ) : ℕ → Finset ℤ
  | 0 => {0}
  | m+1 =>
    let S := interiors r m
    let v := (2:ℤ)^(r*(m+1))
    S ∪ S.image (·+v) ∪ S.image (·-v)

private theorem interiors_size (r m : ℕ) : (interiors r m).card≤3^m := by
  induction m with
  | zero => simp [interiors]
  | succ m ih =>
    change ((interiors r m ∪ _ ) ∪ _).card≤_
    refine (card_union_le _ _).trans ((Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _)) card_image_le).trans ?_)
    rw [pow_succ]
    omega

private theorem neg_mem (r m : ℕ) {z : ℤ} (hz : z∈interiors r m) : -z∈interiors r m := by
  induction m generalizing z with
  | zero => simpa [interiors] using hz
  | succ m ih =>
    simp only [interiors,mem_union,mem_image] at hz ⊢
    rcases hz with (h|⟨x,h,rfl⟩)|⟨x,h,rfl⟩
    · exact Or.inl (Or.inl (ih h))
    · exact Or.inr ⟨-x,ih h,by ring⟩
    · exact Or.inl (Or.inr ⟨-x,ih h,by ring⟩)

/-- Splitting at the highest permitted slot leaves a word on the smaller grid. -/
private theorem interiors_complete {r : ℕ} (m : ℕ) (xs : List Digit)
    (ord : xs.Pairwise (fun a b => a.1<b.1))
    (bounds : ∀ a∈xs, 0<a.1 ∧ a.1≤r*m ∧ r∣a.1) : value xs∈interiors r m := by
  induction m generalizing xs with
  | zero =>
    have nil : xs=[] := List.eq_nil_iff_forall_not_mem.mpr fun a ha => by
      obtain ⟨lo,hi,_⟩ := bounds a ha
      simp only [Nat.mul_zero] at hi
      omega
    simp [nil,value,interiors]
  | succ m ih =>
    have shrink {i : ℕ} (small : i<r*(m+1)) (dvd : r∣i) : i≤r*m := by
      obtain ⟨t,rfl⟩ := dvd
      exact Nat.mul_le_mul_left r (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left small))
    let S := interiors r m
    have skip {ys : List Digit} (v : value ys∈S) : value ys∈interiors r (m+1) :=
      mem_union_left _ (mem_union_left _ v)
    rcases xs.eq_nil_or_concat' with nil|⟨ys,a,rfl⟩
    · apply skip
      exact ih xs ord (by simp [nil])
    · obtain ⟨lo,hi,dvd⟩ := bounds a (by simp)
      by_cases last : a.1=r*(m+1)
      · obtain ⟨ordered,_,lt⟩ := List.pairwise_append.mp ord
        have prev := ih ys ordered (by
          intro b hb
          obtain ⟨pos,_,div⟩ := bounds b (by simp [hb])
          exact ⟨pos,shrink (last ▸ lt b hb a (by simp)) div,div⟩)
        simp only [interiors,mem_union,mem_image]
        have eq : value (ys++[a])=value ys+term a := by simp [value]
        rw [eq]
        cases s : a.2
        · exact Or.inr ⟨_,prev,by simp [term,sign,s,last,sub_eq_add_neg]⟩
        · exact Or.inl (Or.inr ⟨_,prev,by simp [term,sign,s,last]⟩)
      · apply skip
        apply ih _ ord
        intro b hb
        obtain ⟨pos,le,div⟩ := bounds b hb
        have top : b.1≤a.1 := by
          rcases List.mem_append.mp hb with ins|single
          · exact ((List.pairwise_append.mp ord).2.2 b ins a (by simp)).le
          · rw [List.mem_singleton.mp single]
        exact ⟨pos,shrink (by omega) div,div⟩

/-- The factor lies above its leading power when E=1023, and below it when
E=1024. Reflecting the entire remainder makes its units sign positive. -/
private noncomputable def words (E r m : ℕ) : Finset ℕ :=
  (interiors r m).image fun t => (if E=1023 then (2:ℤ)^E+|1+t| else 2^E-|1+t|).toNat

private theorem words_size (E r m : ℕ) : (words E r m).card≤3^m :=
  card_image_le.trans (interiors_size r m)

open private PrimeFactors.SignedFourDigitWindow.value_dvd from PrimeFactors.SignedFourDigitWindow

private theorem in_words {p E r m : ℕ} (width : 2^1023≤p ∧ p<2^1024)
    (odd : Odd p) {ys : List Digit} (eq : target p=ys++[(E,true)])
    (top : E=1023 ∨ E=1024) (scale : E=r*(m+1))
    (grid : ∀ a∈target p, r∣a.1) : p∈words E r m := by
  have rep := (target_spec p).1
  have apart := (target_spec p).2.2.1
  rw [eq] at rep apart grid
  have rep' : (p:ℤ)=2^E+value ys := by
    simpa [value,term,sign,add_comm] using rep.symm
  have strict := (List.pairwise_append.mp apart).1.imp
    (show ∀ {a b : Digit}, a.1+2≤b.1 → a.1<b.1 by omega)
  have zero : ∃ a∈ys, a.1=0 := by
    by_contra! no
    have low : (2:ℤ)∣value ys := PrimeFactors.SignedFourDigitWindow.value_dvd (n:=1)
      (fun a ha => Nat.pos_of_ne_zero (no a ha))
    have high : (2:ℤ)∣2^E := dvd_pow_self _ (by omega)
    have divides : (2:ℤ)∣(p:ℤ) := rep' ▸ dvd_add high low
    have even : 2∣p := by exact_mod_cast divides
    obtain ⟨i,hi⟩ := odd
    omega
  obtain ⟨z,hz,zero⟩ := zero
  cases ys with
  | nil => simp at hz
  | cons a xs =>
    have h₀ : a.1=0 := by
      rcases List.mem_cons.mp hz with first|later
      · exact first ▸ zero
      · have := (List.pairwise_cons.mp strict).1 z later
        omega
    have range (b : Digit) (hb : b∈xs) : 0<b.1 ∧ b.1≤r*m ∧ r∣b.1 := by
      have inside : b∈a::xs := List.mem_cons_of_mem _ hb
      have div := grid b (List.mem_append_left _ inside)
      have lower := (List.pairwise_cons.mp strict).1 b hb
      have upper := (List.pairwise_append.mp apart).2.2 b inside (E,true) (by simp)
      change b.1+2≤E at upper
      obtain ⟨j,hj⟩ := div
      have jlt : j<m+1 := Nat.lt_of_mul_lt_mul_left (show r*j<r*(m+1) by omega)
      exact ⟨by omega,hj ▸ Nat.mul_le_mul_left r (Nat.le_of_lt_succ jlt),⟨j,hj⟩⟩
    have mem := interiors_complete m xs (List.pairwise_cons.mp strict).2 range
    have low : value (a::xs)=sign a.2+value xs := by simp [value,term,h₀]
    have absWord : ∃ t∈interiors r m, |value (a::xs)|=|1+t| := by
      rw [low]
      cases s : a.2
      · refine ⟨_,neg_mem r m mem,?_⟩
        rw [show sign false+value xs= -(1 + -value xs) by simp [sign]; ring,abs_neg]
      · exact ⟨_,mem,by simp [sign]⟩
    obtain ⟨t,tm,mag⟩ := absWord
    refine mem_image.mpr ⟨t,tm,?_⟩
    rw [←mag]
    rcases top with rfl|rfl
    · have lo : (2:ℤ)^1023≤p := by exact_mod_cast width.1
      rw [if_pos rfl,abs_of_nonneg (by omega),←rep',Int.toNat_natCast]
    · have hi : (p:ℤ)<2^1024 := by exact_mod_cast width.2
      rw [if_neg (by decide),abs_of_neg (by omega),sub_neg_eq_add,←rep',Int.toNat_natCast]

private noncomputable def pool := words 1024 2 511 ∪ words 1023 3 340 ∪ words 1023 11 92 ∪ words 1023 31 32

def capacity : ℕ := 3^511+3^340+3^92+3^32

private theorem pool_size : pool.card≤capacity := by
  unfold pool capacity
  apply (card_union_le _ _).trans
  apply Nat.add_le_add _ (words_size ..)
  apply (card_union_le _ _).trans
  apply Nat.add_le_add _ (words_size ..)
  exact (card_union_le _ _).trans (Nat.add_le_add (words_size ..) (words_size ..))

/-- The possible prime divisors of the stride come from the two possible
top exponents, 1024 and 1023=3·11·31. -/
theorem stride_classes {p d : ℕ} (width : 2^1023≤p ∧ p<2^1024) (big : 2≤d)
    (grid : ∀ a∈target p,d∣a.1) :
    (d.minFac=2 ∨ d.minFac=3 ∨ d.minFac=11 ∨ d.minFac=31) := by
  obtain ⟨ys,E,h,top⟩ := top_digit width
  have rd := Nat.minFac_dvd d
  have rp := Nat.minFac_prime (show d≠1 by omega)
  have dvd := rd.trans (grid (E,true) (by simp [h]))
  change d.minFac∣E at dvd
  rcases top with rfl|rfl
  · rw [show 1023=3*(11*31) by decide] at dvd
    rcases rp.dvd_mul.mp dvd with h|h
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq rp (by decide)).mp h))
    · rcases rp.dvd_mul.mp h with h|h
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq rp (by decide)).mp h)))
      · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq rp (by decide)).mp h)))
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp
      (rp.dvd_of_dvd_pow (n:=10) (by simpa only [show (2:ℕ)^10=1024 by decide] using dvd)))

attribute [local irreducible] words pool primes ordered sample eligible hits

private theorem pool_covers {p : ℕ} (hp : p∈primes) (promised : OnGrid p) : p∈pool := by
  rw [primes,mem_filter] at hp
  obtain ⟨range,prime⟩ := hp
  obtain ⟨lo,hi⟩ := mem_Ico.mp range
  have large : 2<X := by decide +kernel
  have odd := prime.odd_of_ne_two (large.trans_le lo).ne'
  have width : 2^1023≤p ∧ p<2^1024 := ⟨lo,hi.trans_eq (by decide +kernel)⟩
  obtain ⟨d,big,grid⟩ := promised
  obtain ⟨ys,E,h,top⟩ := top_digit width
  have rg (a : Digit) (ha : a∈target p) := (Nat.minFac_dvd d).trans (grid a ha)
  have dvd := rg (E,true) (by simp [h])
  change d.minFac∣E at dvd
  unfold pool
  rcases stride_classes width big grid with hr|hr|hr|hr <;> rw [hr] at dvd rg
  · have eq : E=1024 := top.resolve_left (by rintro rfl; norm_num at dvd)
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ (in_words (m:=511) width odd
      (eq ▸ h) (Or.inr rfl) (by decide) rg)))
  · have eq : E=1023 := top.resolve_right (by rintro rfl; norm_num at dvd)
    exact mem_union_left _ (mem_union_left _ (mem_union_right _ (in_words (m:=340) width odd
      (eq ▸ h) (Or.inl rfl) (by decide) rg)))
  · have eq : E=1023 := top.resolve_right (by rintro rfl; norm_num at dvd)
    exact mem_union_left _ (mem_union_right _ (in_words (m:=92) width odd
      (eq ▸ h) (Or.inl rfl) (by decide) rg))
  · have eq : E=1023 := top.resolve_right (by rintro rfl; norm_num at dvd)
    exact mem_union_right _ (in_words (m:=32) width odd (eq ▸ h) (Or.inl rfl) (by decide) rg)

/-- The factor population before choosing its unrestricted companion. -/
noncomputable def gridPrimes : Finset ℕ := by
  classical exact primes.filter OnGrid

theorem single : gridPrimes.card≤capacity := by
  classical
  have sub : gridPrimes ⊆ pool := by
    intro p hp
    rw [gridPrimes,mem_filter] at hp
    exact pool_covers hp.1 hp.2
  exact (card_le_card sub).trans pool_size

private theorem cardCap (s t : Finset (ℕ×ℕ)) (f : ℕ×ℕ→ℕ×ℕ) (n : ℕ)
    (sub : s⊆t.image f) (size : t.card≤n) : s.card≤n := (card_le_card sub).trans (card_image_le.trans size)
private theorem cardDouble (s t : Finset (ℕ×ℕ)) (n : ℕ)
    (sub : s⊆t∪t.image Prod.swap) (size : t.card≤n) : s.card≤2*n :=
  (card_le_card sub).trans ((card_union_le ..).trans
    ((Nat.add_le_add size (card_image_le.trans size)).trans_eq (two_mul _).symm))

/-- The absolute count does not impose any digit restriction on the other prime. -/
theorem counts : (hits eligible).card≤capacity*primes.card ∧
    (hits (ordered fun _ => True)).card≤2*(capacity*primes.card) := by
  classical
  let S := pool ×ˢ primes
  let sort (z : ℕ×ℕ) := (min z.1 z.2,max z.1 z.2)
  have cap : S.card≤capacity*primes.card := by
    change (pool ×ˢ primes).card≤_
    rw [card_product]
    exact Nat.mul_le_mul_right _ pool_size
  have sorted : hits eligible⊆S.image sort := by
    rintro ⟨p,q⟩ h
    rw [hits,mem_filter,eligible,sample,mem_filter] at h
    obtain ⟨⟨ord,less⟩,event⟩ := h
    obtain ⟨hp,hq,_⟩ := (mem_ordered (z:=(p,q)) (E:=fun _ => True)).mp ord
    rcases event with P|Q
    · exact mem_image.mpr ⟨(p,q),mem_product.mpr ⟨pool_covers hp P,hq⟩,
        by simp [sort,min_eq_left less.le,max_eq_right less.le]⟩
    · exact mem_image.mpr ⟨(q,p),mem_product.mpr ⟨pool_covers hq Q,hp⟩,
        by simp [sort,min_eq_right less.le,max_eq_left less.le]⟩
  have both : hits (ordered fun _ => True)⊆S∪S.image Prod.swap := by
    rintro ⟨p,q⟩ h
    rw [hits,mem_filter] at h
    obtain ⟨hp,hq,_⟩ := (mem_ordered (z:=(p,q)) (E:=fun _ => True)).mp h.1
    rcases h.2 with P|Q
    · exact mem_union_left _ (mem_product.mpr ⟨pool_covers hp P,hq⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(q,p),mem_product.mpr ⟨pool_covers hq Q,hp⟩,rfl⟩)
  exact ⟨cardCap _ _ _ _ sorted cap,cardDouble _ _ _ both cap⟩

private theorem normalized {x c k s p t u v : ℕ}
    (numerical : c*(k*s)≤x) (price : x*p<c*t) (size : u≤s*p) (orderedSize : v≤2*(s*p)) :
    k*u<t ∧ k*v<2*t := by
  have times := (Nat.mul_le_mul_right p numerical).trans_lt price
  rw [Nat.mul_assoc] at times
  have bound := Nat.lt_of_mul_lt_mul_left times
  rw [Nat.mul_assoc] at bound
  refine ⟨(Nat.mul_le_mul_left _ size).trans_lt bound,?_⟩
  calc
    _ ≤ k*(2*(s*p)) := Nat.mul_le_mul_left _ orderedSize
    _ = 2*(k*(s*p)) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left bound (by decide)

private theorem numerical : 41056*(2^197*capacity)≤X := by decide +kernel

/-- Under uniform sampling, in either ordering convention, fewer than one
in 2^197 eligible pairs has either factor's canonical digits on any stride
at least two. This counts the promised family regardless of weight. -/
theorem fraction : 2^197*(hits eligible).card<eligible.card ∧
    2^197*(hits (ordered fun _ => True)).card<(ordered fun _ => True).card := by
  have pair := normalized numerical SquareRootPhasePopulation.marginal counts.1 counts.2
  refine ⟨pair.1,?_⟩
  rw [two_orders,←eligible]
  exact pair.2

end PrimeFactors.SignedGridPrimePopulation
