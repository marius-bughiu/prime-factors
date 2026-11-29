import PrimeFactors.NinthPrefixExceptionalStates

/-! # A five-bit endpoint chosen from the public product

For N ≠ 9 the exceptional transcript is impossible at some dyadic width.
The pre-endpoint schedule at every width stays at or below three thirty-seconds.
The last numerator above one ninth is unnecessary when the width is chosen
after seeing the product. -/

namespace PrimeFactors.ProductDependentNinthPrefix

open NinthPrefixRefinement NinthPrefixExceptionalStates JacobiEighthParity

/-- Try 64,128,... from the public input only. The cap also handles 0 and 9. -/
def depth (N : ℕ) : Option ℕ :=
  (List.range (N.log2-5+1)).find? fun k=>decide (N%width k≠9)

private theorem cap (N : ℕ) : N<width (N.log2-5) := by
  have h:=Nat.lt_pow_succ_log_self (by decide : 1<2) N
  rw [←Nat.log2_eq_log_two] at h
  dsimp [width]
  rcases le_total 5 N.log2 with le|le
  · rwa [show 64*2^(N.log2-5)=2^(N.log2+1) by
      rw [show (64:ℕ)=2^6 by decide,←pow_add]; congr 1; omega]
  · have z : N.log2-5=0 := by omega
    rw [z]; norm_num
    exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide : 0<2) (by omega : N.log2+1≤6))

/-- The successful output is the least level at which the public residue
changes and uses at most the input bit length minus six (truncated at zero). -/
theorem depth_spec {N k : ℕ} : depth N=some k ↔
    N%width k≠9 ∧ k≤N.log2-5 ∧ ∀ j<k, N%width j=9 := by
  rw [depth,List.find?_range_eq_some]
  simp [Nat.lt_succ_iff]

theorem depth_exists (N : ℕ) (ne : N≠9) : ∃ k, depth N=some k := by
  cases h : depth N with
  | some k => exact ⟨k,rfl⟩
  | none =>
    rw [depth,List.find?_range_eq_none] at h
    have bad:=h (N.log2-5) (by omega)
    simp [Nat.mod_eq_of_lt (cap N),ne] at bad

/-- All the early readings lie at or below 3/32. -/
theorem low_endpoint {k j : ℕ} (mem : j∈lowMenu k) : 32*j≤3*width k := by
  induction k generalizing j with
  | zero =>
    simp only [lowMenu,Finset.mem_insert,Finset.mem_singleton] at mem
    change 32*j≤3*64
    omega
  | succ k ih =>
    have pos:=Nat.two_pow_pos k
    have eq : width (k+1)=128*2^k := by dsimp [width]; rw [pow_succ]; ring
    rw [eq]
    rcases Finset.mem_insert.mp mem with rfl|other
    · omega
    rcases Finset.mem_insert.mp other with rfl|other
    · omega
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp other
    have prev:=ih hi
    dsimp only [width] at prev
    omega

theorem endpoint_attained (k : ℕ) : 6*2^k∈lowMenu k ∧ 32*(6*2^k)=3*width k := by
  refine ⟨?_,by dsimp [width]; ring⟩
  induction k with
  | zero => decide
  | succ k ih =>
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨_,ih,by rw [pow_succ]; ring⟩))

theorem reading_count (k : ℕ) : (lowMenu k).card≤5+2*k := by
  have fresh : width k/9+1∉lowMenu k := by
    intro h; have:=low_bound k h; omega
  have h:=menu_size k
  rw [menu,Finset.card_insert_of_not_mem fresh] at h
  omega

/-- Once the public residue differs from nine, agreement on just the sparse
early schedule forces the same answer for every competing ordered residue pair. -/
theorem determines {k p q a b : ℕ} (one : (p*q)%8=1) (escape : (p*q)%width k≠9)
    (prod : p*q≡a*b [MOD width k])
    (same : ∀ j∈lowMenu k, raw (width k) p q j=raw (width k) a b j) :
    oriented (p+q)=oriented (a+b) := by
  by_contra different
  rcases rivals one prod same different with h|h
  · exact escape (((profiles one).1 h.1).1)
  · exact escape (((profiles one).2 h.2).1)

/-- An a priori bound on the product also supplies a single common grid
for the entire bounded input domain. -/
theorem bounded {k p q a b : ℕ} (one : (p*q)%8=1) (ne : p*q≠9) (bound : p*q<width k)
    (prod : p*q≡a*b [MOD width k])
    (same : ∀ j∈lowMenu k, raw (width k) p q j=raw (width k) a b j) :
    oriented (p+q)=oriented (a+b) :=
  determines one (by rwa [Nat.mod_eq_of_lt bound]) prod same

theorem full_size_grid : width 2042 = 2^2048 ∧ 5+2*2042=4089 := by
  have formula (k : ℕ) : width k=(2:ℕ)^(6+k) := by rw [pow_add]; rfl
  have exp := congrArg (fun i : ℕ=>(2:ℕ)^i) (show 6+2042=2048 by decide)
  exact ⟨(formula 2042).trans exp,by decide⟩

private theorem product_ne_nine {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) : p*q≠9 := by
  intro eq
  have three {a b : ℕ} (prime : a.Prime) (mul : a*b=9) : a=3 := by
    have dvd : a∣3*3 := ⟨b,mul.symm⟩
    have h : a∣3 := (prime.dvd_mul.mp dvd).elim id id
    exact ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h).resolve_left prime.ne_one
  exact ne ((three pp eq).trans (three qp ((Nat.mul_comm q p).trans eq)).symm)

/-- The actual observations are parities of Jacobi prefixes. The public width
works simultaneously against every competing distinct prime pair with the
same product remainder, including competitors of different sizes. -/
theorem measured {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (one : (p*q)%8=1) :
    ∃ k, depth (p*q)=some k ∧ k≤(p*q).log2-5 ∧
    ∀ a b : ℕ, a.Prime → b.Prime → a≠b → p*q≡a*b [MOD width k] →
    (∀ j∈lowMenu k,
      (characterSum (p*q) (j*(p*q)/width k):ZMod 2)=(characterSum (a*b) (j*(a*b)/width k):ZMod 2)) →
    oriented (p+q)=oriented (a+b) := by
  obtain ⟨k,hk⟩:=depth_exists (p*q) (product_ne_nine pp qp ne)
  obtain ⟨escape,cap,_⟩:=depth_spec.mp hk
  refine ⟨k,hk,cap,?_⟩
  intro a b ap bp ab prod same
  apply determines one escape prod
  intro j hj
  have low:=low_bound k hj
  have eq:=same j hj
  rw [TripledDyadicPrefix.actual pp qp ne (by omega : j<width k),
    TripledDyadicPrefix.actual ap bp ab (by omega : j<width k)] at eq
  have mod:=(ZMod.natCast_eq_natCast_iff ..).mp eq
  change raw (width k) p q j%2=raw (width k) a b j%2 at mod
  simpa only [raw,TripledDyadicPrefix.raw,Nat.mod_mod] using mod

set_option maxRecDepth 4096 in
/-- Both eight-bit primes give an actually ambiguous width-64 transcript.
At width 128 the product is 73 and the numerator 9 has odd parity. -/
theorem control :
    Nat.Prime 137 ∧ Nat.Prime 193 ∧ 137*193=26441 ∧ depth 26441=some 1 ∧
    26441%64=9 ∧ 26441%128=73 ∧
    ([1,2,4,5,6].map (raw 64 137 193))=[0,0,0,0,0] ∧
    ([1,2,4,8,9,10,12].map (raw 128 137 193))=[0,0,0,0,1,0,0] ∧
    oriented (137+193)=10 ∧ 12*26441/128=2478 ∧ 8*26441/64=3305 := by
  have log : 6≤(26441:ℕ).log2 := by
    rw [Nat.log2_eq_log_two]; exact Nat.le_log_of_pow_le (by decide) (by decide)
  have chosen : depth 26441=some 1 := depth_spec.mpr ⟨by decide,by omega,by
    intro j h
    have hj : j=0 := by omega
    subst j
    decide⟩
  exact ⟨by decide +kernel,by decide +kernel,rfl,chosen,by decide +kernel⟩

end PrimeFactors.ProductDependentNinthPrefix
