import PrimeFactors.BinarySplitSquare
import PrimeFactors.PrimePowerSumFilter

/-! An all-ones run above the low two bits removes the split test's
ability to distinguish the residuals in an entire public congruence block.
The results concern increasing residual order and allow any split budget. -/
namespace PrimeFactors.BinarySplitRankBlock
open Finset BinarySplitSquare BinaryCarryLocalization
open scoped Classical

private theorem card_bits (n : ℕ) : (bits n).card=n.bitIndices.length :=
  List.toFinset_card_of_nodup Nat.bitIndices_sorted.nodup

/-- The budget used by a feasible trial residual. The theorems below
apply when the residual does not exceed the public amount. -/
noncomputable def price (m r : ℕ) := cost m r (m-r)

private theorem odd_even (m r : ℕ) (fits : r≤m) :
    price (2*m+1) (2*r)=price m r := by
  simp only [price,cost,card_bits,show 2*m+1-2*r=2*(m-r)+1 by omega,
    Nat.bitIndices_two_mul_add_one,Nat.bitIndices_two_mul,List.length_cons,List.length_map]
  omega

private theorem odd_odd (m r : ℕ) :
    price (2*m+1) (2*r+1)=price m r := by
  simp only [price,cost,card_bits,show 2*m+1-(2*r+1)=2*(m-r) by omega,
    Nat.bitIndices_two_mul_add_one,Nat.bitIndices_two_mul,List.length_cons,List.length_map]
  omega

private theorem even_even (m r : ℕ) : price (2*m) (2*r)=price m r := by
  simp only [price,cost,card_bits,show 2*m-2*r=2*(m-r) by omega,
    Nat.bitIndices_two_mul,List.length_map]

private def ones (h u : ℕ) := 2^h*u+(2^h-1)

private theorem ones_succ (h u : ℕ) : ones (h+1) u=2*ones h u+1 := by
  unfold ones
  have pos : 0<2^h := by positivity
  rw [pow_succ]
  ring_nf
  omega

private theorem low_words {h u v i : ℕ} (fits : v≤u) (low : i<2^h) :
    price (ones h u) (2^h*v+i)=price u v := by
  induction h generalizing i with
  | zero =>
    have zero : i=0 := by simpa using low
    simp [ones,zero]
  | succ h ih =>
    have half : i/2<2^h := by rw [pow_succ] at low; omega
    have cap : 2^h*v+i/2≤ones h u := by
      have := Nat.mul_le_mul_left (2^h) fits
      dsimp only [ones]; omega
    have first : 2^(h+1)*v+i=2*(2^h*v+i/2)+i%2 := by rw [pow_succ]; ring_nf; omega
    rw [ones_succ,first]
    rcases (show i%2=0 ∨ i%2=1 by omega) with even|odd
    · rw [even]; simp only [Nat.add_zero]; exact (odd_even _ _ cap).trans (ih half)
    · rw [odd,odd_odd,ih half]

/-- If N≡−1 modulo 2^(h+2), then N−1 has this form, with all h
digits above its fixed low bits equal to one. -/
def amount (h u : ℕ) := 4*ones h u+2
def residual (h v i : ℕ) := 4*(2^h*v+i)+2

theorem amount_eq (h u : ℕ) : amount h u+2=2^(h+2)*(u+1) := by
  have pos : 0<2^h := by positivity
  unfold amount ones
  rw [pow_add]
  ring_nf
  omega

theorem residue (h v i : ℕ) : residual h v i%4=2 := by simp [residual,Nat.add_mod]

theorem plateau {h u v i : ℕ} (fits : v≤u) (low : i<2^h) :
    price (amount h u) (residual h v i)=price u v := by
  unfold amount residual
  rw [show 4*(ones h u)+2=2*(2*(ones h u)+1) by ring,
      show 4*(2^h*v+i)+2=2*(2*(2^h*v+i)+1) by ring,even_even,odd_odd,low_words fits low]

/-- Count residuals in ascending order with the public low-two-bit
congruence, including the upper endpoint when it qualifies. -/
noncomputable def accepted (m L U k : ℕ) := (Icc L U).filter fun r=>r%4=m%4 ∧ price m r≤k

private theorem ordered (h v i j : ℕ) : residual h v i≤residual h v j ↔ i≤j := by
  unfold residual; omega

/-- Exact cardinality on every prefix of a block, including its endpoint.
An accepted block contributes its entire length, even at budget zero. -/
theorem prefix_count {h u v i k : ℕ} (fits : v≤u) (low : i<2^h) :
    (accepted (amount h u) (residual h v 0) (residual h v i) k).card=
      if price u v≤k then i+1 else 0 := by
  have cls : amount h u%4=2 := by simp [amount,Nat.add_mod]
  let block := (range (i+1)).image (residual h v)
  have incl {r} (mem : r∈Icc (residual h v 0) (residual h v i)) (lane : r%4=2) :
      ∃ j ≤ i, r=residual h v j := by
    obtain ⟨l,t⟩ := mem_Icc.mp mem
    unfold residual at l t ⊢
    exact ⟨r/4-2^h*v,by omega,by omega⟩
  split_ifs with paid
  · have eq : accepted (amount h u) (residual h v 0) (residual h v i) k=block := by
      ext r
      constructor
      · intro hit
        obtain ⟨mem,lane,_⟩ := mem_filter.mp hit
        obtain ⟨j,ij,rfl⟩ := incl mem (lane.trans cls)
        exact mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩
      · intro hb
        obtain ⟨j,jm,rfl⟩ := mem_image.mp hb
        have ij := mem_range.mp jm
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(ordered ..).mpr (Nat.zero_le _),(ordered ..).mpr (by omega)⟩,
          (residue ..).trans cls.symm,(plateau fits (by omega : j<2^h)) ▸ paid⟩
    rw [eq,card_image_of_injective,card_range]
    intro a b same
    exact le_antisymm ((ordered ..).mp same.le) ((ordered ..).mp same.ge)
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_not_mem.mpr
    intro r hit
    obtain ⟨mem,lane,cost⟩ := mem_filter.mp hit
    obtain ⟨j,ij,rfl⟩ := incl mem (lane.trans cls)
    exact paid ((plateau fits (ij.trans_lt low)) ▸ cost)

/-- Lower bound on the ascending one-based rank. Earlier public blocks
can only increase the number of accepted residuals. -/
theorem rank_lower {h u v i k L : ℕ} (fits : v≤u) (low : i<2^h) (paid : price u v≤k)
    (starts : L≤residual h v 0) :
    i+1≤(accepted (amount h u) L (residual h v i) k).card := by
  have sub : accepted (amount h u) (residual h v 0) (residual h v i) k⊆
      accepted (amount h u) L (residual h v i) k := by
    intro r hit
    obtain ⟨lr,qual⟩ := mem_filter.mp hit
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨starts.trans (mem_Icc.mp lr).1,(mem_Icc.mp lr).2⟩,qual⟩
  have size := card_le_card sub
  rwa [prefix_count fits low,if_pos paid] at size

/-- The strongest sum-and-product filter from *any* power of two.
When N≡7 modulo eight, it selects one residue class modulo eight at
every precision e≥3. -/
theorem dyadic_iff {N r e : ℕ} (width : 3≤e) (seven : N%8=7) (even : 2∣r) :
    AdmissibleSum (N:ZMod (2^e)) ((r+2:ℕ):ZMod (2^e)) ↔ r%8=6 := by
  obtain ⟨a,rfl⟩ := even
  have law := PrimePowerSumFilter.three_mod_four (N:=(N:ℤ)) (h:=(a:ℤ)+1) (by omega) width
  have sum (m : ℕ) : ((2*a+2:ℕ):ZMod m)=2*(((a:ℤ)+1:ℤ):ZMod m) := by push_cast; ring
  rw [sum,show (N:ZMod (2^e))=((N:ℤ):ZMod (2^e)) by simp,law,←sum]
  rw [show ((N:ℤ):ZMod 8)+1=((N+1:ℕ):ZMod 8) by push_cast; rfl,
    ZMod.natCast_eq_natCast_iff]
  change ((2*a+2)%8=(N+1)%8) ↔ _
  omega

/-- Even after an arbitrary-precision dyadic feasibility check the last
accepted block still contains 2^h trials. The cap i+1 charges an
ascending scan up to any odd index 2*i+1 in the block. -/
theorem dyadic_rank_lower {h u v i k L e : ℕ} (width : 3≤e) (fits : v≤u)
    (low : i<2^h) (paid : price u v≤k) (starts : L≤residual (h+1) v 0) :
    i+1≤((accepted (amount (h+1) u) L (residual (h+1) v (2*i+1)) k).filter
      fun r=>AdmissibleSum ((amount (h+1) u+1:ℕ):ZMod (2^e)) ((r+2:ℕ):ZMod (2^e))).card := by
  classical
  let f (j : ℕ) := residual (h+1) v (2*j+1)
  have size : ((range (i+1)).image f).card=i+1 := by
    rw [card_image_of_injective,card_range]
    intro a b eq
    dsimp only [f,residual] at eq
    omega
  rw [←size]
  apply card_le_card
  intro r mem
  obtain ⟨j,jm,rfl⟩ := mem_image.mp mem
  have ij : j ≤ i := by have := mem_range.mp jm; omega
  have cap : 2*j+1<2^(h+1) := by rw [pow_succ]; omega
  have lane : f j%8=6 := by dsimp [f,residual]; rw [pow_succ]; ring_nf; omega
  have seven : (amount (h+1) u+1)%8=7 := by
    have eq := amount_eq (h+1) u
    rw [show h+1+2=h+3 by omega,pow_add] at eq
    norm_num at eq
    have mult : 8 ∣ amount (h+1) u+2 := ⟨2^h*(u+1),by rw [eq]; ring⟩
    omega
  apply mem_filter.mpr
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨starts.trans ((ordered ..).mpr (Nat.zero_le _)),
    (ordered ..).mpr (by omega)⟩,?_,(plateau fits cap) ▸ paid⟩,(dyadic_iff width seven (by omega)).mpr lane⟩
  rw [residue]
  simp [amount,Nat.add_mod]

/-- The gap from the width-based upper endpoint to the true sum is
exactly the product of the two deficits divided by the width cap. -/
theorem sum_slack {p q M : ℕ} (pos : 0<M) (hp : p≤M) (hq : q≤M) :
    M+p*q/M=p+q+(M-p)*(M-q)/M := by
  have eq : p*q+M*M=(M-p)*(M-q)+(p+q)*M := by zify [hp,hq]; ring
  have div := congrArg (fun x : ℕ=>x/M) eq
  dsimp only at div
  rw [Nat.add_mul_div_left _ _ pos,Nat.add_mul_div_right _ _ pos] at div
  omega

theorem sum_upper {p q M : ℕ} (pos : 0<M) (hp : p≤M) (hq : q≤M) :
    p+q≤M+p*q/M := (sum_slack pos hp hq).symm ▸ Nat.le_add_right _ _

/-- When the block containing the public upper endpoint is rejected,
and its predecessor is accepted, the predecessor's last residual is
the greatest surviving trial. Both block prices use the public product. -/
theorem last_before_rejected {h u v L U k : ℕ} (fits : v+1≤u)
    (paid : price u v≤k) (rejected : k<price u (v+1))
    (above : L≤residual h v (2^h-1)) (below : residual h v (2^h-1)≤U)
    (cap : U≤residual h (v+1) (2^h-1)) :
    IsGreatest (↑(accepted (amount h u) L U k) : Set ℕ) (residual h v (2^h-1)) := by
  have pos : 0<2^h := by positivity
  have cls : amount h u%4=2 := by simp [amount,Nat.add_mod]
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨above,below⟩,(residue ..).trans cls.symm,
    (plateau (show v≤u by omega) (by omega : 2^h-1<2^h)) ▸ paid⟩,?_⟩
  intro r hit
  obtain ⟨inside,lane,cheap⟩ := mem_filter.mp hit
  obtain ⟨_,upper⟩ := mem_Icc.mp inside
  rw [cls] at lane
  by_contra later
  have in_next : ∃ j < 2^h, r=residual h (v+1) j := by
    dsimp only [residual] at later cap ⊢
    rw [Nat.mul_succ] at cap ⊢
    exact ⟨r/4-(2^h*v+2^h),by omega,by omega⟩
  obtain ⟨j,ij,rfl⟩ := in_next
  rw [plateau fits ij] at cheap
  omega

/-- At every rank preceding the correct residual of a semiprime, the
positive-unit square test fails. This concerns individual ascending trials. -/
theorem miss_before {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (earlier : r+2<p+q) (positive : r+1<p*q) :
    ¬∃ w : ℤ, SignedBandQuadratic.discriminant ((p:ℤ)*q) 1 (p*q-1-r:ℕ)=w^2 := by
  intro square
  have eq := unique_residual hp hq (by omega : 1+r+(p*q-1-r)=p*q) (by omega) square
  omega

end PrimeFactors.BinarySplitRankBlock
