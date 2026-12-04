import PrimeFactors.ChebyshevPrimePowers

/-! The exact least common multiple of the products of at most r distinct
integers in [1,v]. Each prime may attain its maximum on a different subset. -/
namespace PrimeFactors.PascalSubsetDenominator
open Finset ChebyshevPrimePowers

noncomputable def D (v r : ℕ) := ∏ i∈range r, L (v/(i+1))

theorem positive (v r : ℕ) : 0<D v r := prod_pos fun _ _=>L_pos _

theorem succ (v r : ℕ) : D v (r+1)=D v r*L (v/(r+1)) := prod_range_succ _ _

theorem valuation {p : ℕ} (hp : p.Prime) (v r : ℕ) :
    (D v r).factorization p = ∑ i∈range r, Nat.log p (v/(i+1)) := by
  induction r with
  | zero => simp [D]
  | succ r ih =>
    rw [succ,Nat.factorization_mul (positive ..).ne' (L_pos _).ne',Finsupp.add_apply,
      valuation_L hp,ih,sum_range_succ]

private noncomputable def multiples (v d : ℕ) := (Icc 1 (v/d)).image (·*d)

private theorem num_multiples (v : ℕ) {d : ℕ} (dp : 0<d) :
    (multiples v d).card=v/d := by
  rw [multiples,card_image_of_injective _ (fun x y eq=>Nat.eq_of_mul_eq_mul_right dp eq),Nat.card_Icc,Nat.add_sub_cancel]

private theorem mem_multiples {v d x : ℕ} (dp : 0<d) :
    x∈multiples v d ↔ x∈Icc 1 v ∧ d∣x := by
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    obtain ⟨lo,hi⟩:=mem_Icc.mp hi
    exact ⟨mem_Icc.mpr ⟨Nat.mul_pos lo dp,(Nat.le_div_iff_mul_le dp).mp hi⟩,dvd_mul_left ..⟩
  · rintro ⟨hx,c,hc⟩
    obtain ⟨lo,hi⟩:=mem_Icc.mp hx
    rw [hc,Nat.mul_comm] at lo hi ⊢
    exact mem_image.mpr ⟨c,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_right lo,(Nat.le_div_iff_mul_le dp).mpr hi⟩,rfl⟩

private theorem dual {v d r : ℕ} (dp : 0<d) (rp : 0<r) :
    r≤v/d ↔ d≤v/r := by
  rw [Nat.le_div_iff_mul_le dp,Nat.le_div_iff_mul_le rp,Nat.mul_comm]

private theorem product_pos {S : Finset ℕ} {v : ℕ} (sub : S⊆Icc 1 v) :
    0<∏ x∈S,x := prod_pos fun _ hx=>(mem_Icc.mp (sub hx)).1

/-- Among r+1 distinct positive entries ≤v, one has valuation at most
floor(log_p(floor(v/(r+1)))). Otherwise there would be too many multiples
of the next power of p. -/
private theorem removable {p v r : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (sub : S⊆Icc 1 v) (size : S.card=r+1) :
    ∃ x∈S, x.factorization p≤Nat.log p (v/(r+1)) := by
  by_contra! high
  let d := p^(Nat.log p (v/(r+1))+1)
  have dp : 0<d := pow_pos hp.pos _
  have incl : S⊆multiples v d := by
    intro x hx
    exact (mem_multiples dp).mpr ⟨sub hx,(hp.pow_dvd_iff_le_factorization
      (Nat.ne_of_gt (mem_Icc.mp (sub hx)).1)).mpr (high x hx)⟩
  have cap := card_le_card incl
  rw [size,num_multiples _ dp] at cap
  exact (not_le_of_gt (Nat.lt_pow_succ_log_self hp.one_lt (v/(r+1)))) ((dual dp (Nat.succ_pos r)).mp cap)

private theorem valuation_bound {p v : ℕ} (hp : p.Prime) (r : ℕ) (S : Finset ℕ)
    (sub : S⊆Icc 1 v) (size : S.card≤r) :
    (∏ x∈S,x).factorization p≤(D v r).factorization p := by
  classical
  induction r generalizing S with
  | zero => simp [show S=∅ from card_eq_zero.mp (by omega),D]
  | succ r ih =>
    rw [succ,Nat.factorization_mul (positive ..).ne' (L_pos _).ne',Finsupp.add_apply,valuation_L hp]
    by_cases small : S.card≤r
    · exact (ih S sub small).trans (Nat.le_add_right _ _)
    · obtain ⟨x,hx,low⟩:=removable hp S sub (by omega : S.card=r+1)
      have reduced := ih (S.erase x) (erase_subset _ _ |>.trans sub)
        (by rw [card_erase_of_mem hx];omega)
      have decomp : (∏ y∈S,y)=(∏ y∈S.erase x,y)*x := (prod_erase_mul _ _ hx).symm
      rw [decomp,Nat.factorization_mul (product_pos (erase_subset _ _ |>.trans sub)).ne'
        (Nat.ne_of_gt (mem_Icc.mp (sub hx)).1),Finsupp.add_apply]
      exact Nat.add_le_add reduced low

/-- Any product of at most r distinct denominators from 1 through v divides D. -/
theorem product_dvd {S : Finset ℕ} {v r : ℕ} (sub : S⊆Icc 1 v) (size : S.card≤r) :
    (∏ x∈S,x)∣D v r := by
  apply (Nat.factorization_le_iff_dvd (product_pos sub).ne' (positive ..).ne').mp
  intro p
  by_cases hp : p.Prime
  · exact valuation_bound hp r S sub size
  · simp [Nat.factorization_eq_zero_of_non_prime _ hp]

/-- At each prime there is a subset attaining the displayed sum of the r
largest valuations. When r exceeds v, subsequent summands are zero. -/
theorem attained {p : ℕ} (hp : p.Prime) (v r : ℕ) :
    ∃ S : Finset ℕ, S⊆Icc 1 v ∧ S.card≤r ∧
      (∏ x∈S,x).factorization p=(D v r).factorization p := by
  classical
  induction r with
  | zero => exact ⟨∅,empty_subset _,by simp,by simp [D]⟩
  | succ r ih =>
    obtain ⟨S,sub,size,eq⟩:=ih
    have right : (D v (r+1)).factorization p=(D v r).factorization p+Nat.log p (v/(r+1)) := by
      rw [succ,Nat.factorization_mul (positive ..).ne' (L_pos _).ne',Finsupp.add_apply,valuation_L hp]
    by_cases fits : r+1≤v
    · let d := p^(Nat.log p (v/(r+1)))
      have dp : 0<d := pow_pos hp.pos _
      have many : r+1≤(multiples v d).card := by
        rw [num_multiples _ dp,dual dp (Nat.succ_pos r)]
        exact Nat.pow_log_le_self p (Nat.div_pos fits (Nat.succ_pos r)).ne'
      have ns : ¬multiples v d⊆S := fun h=>by have := card_le_card h;omega
      obtain ⟨x,hx,fresh⟩:=not_subset.mp ns
      obtain ⟨xv,div⟩:=(mem_multiples dp).mp hx
      have xvpos := (mem_Icc.mp xv).1
      have lower := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt xvpos)).mp div
      have sub' : insert x S⊆Icc 1 v := insert_subset xv sub
      have size' : (insert x S).card≤r+1 := by rw [card_insert_of_not_mem fresh];omega
      refine ⟨insert x S,sub',size',le_antisymm (valuation_bound hp (r+1) _ sub' size') ?_⟩
      rw [prod_insert fresh,Nat.factorization_mul (Nat.ne_of_gt xvpos) (product_pos sub).ne',
        Finsupp.add_apply,eq,right,Nat.add_comm (x.factorization p)]
      exact Nat.add_le_add_left lower _
    · exact ⟨S,sub,size.trans (Nat.le_succ r),by rw [right,Nat.div_eq_of_lt (by omega),Nat.log_zero_right,Nat.add_zero,eq]⟩

/-- A natural number is divisible by every permitted product exactly when it
is divisible by D. This includes a zero common multiple. -/
theorem least {v r M : ℕ} :
    (∀ S : Finset ℕ, S⊆Icc 1 v → S.card≤r → (∏ x∈S,x)∣M) ↔ D v r∣M := by
  constructor
  · intro all
    by_cases mz : M=0
    · simp [mz]
    apply (Nat.factorization_le_iff_dvd (positive ..).ne' mz).mp
    intro p
    by_cases hp : p.Prime
    · obtain ⟨S,sub,size,eq⟩:=attained hp v r
      rw [←eq]
      exact (Nat.factorization_le_iff_dvd (product_pos sub).ne' mz).mpr (all S sub size) p
    · simp [Nat.factorization_eq_zero_of_non_prime _ hp]
  · intro h S sub size
    exact (product_dvd sub size).trans h

/-- Exact denominator for all second elementary-symmetric summands. -/
theorem pairs (v : ℕ) : D v 2=L v*L (v/2) := by
  simp [D,prod_range_succ]

/-- At or beyond v terms, the product of the whole interval is among the
allowed choices and is itself a common multiple. -/
theorem saturated {v r : ℕ} (width : v≤r) : D v r=∏ x∈Icc 1 v,x := by
  apply Nat.dvd_antisymm
  · apply least.mp
    exact fun S sub _ => Finset.prod_dvd_prod_of_subset _ _ _ sub
  · apply product_dvd (Subset.rfl)
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using width

end PrimeFactors.PascalSubsetDenominator
