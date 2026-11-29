import PrimeFactors.WedgeTerminalRows
import PrimeFactors.SmallNormSquarePopulation

/-! # Coverage of the terminal two-square test at full width

Every accepted 2,048-bit product has a unique code given by a terminal
coordinate and its odd ordinate gap. Removing a forbidden residue modulo
five bounds the number of codes across all eligible distinct prime pairs.
-/

namespace PrimeFactors.WedgeTerminalPopulation

open Finset MixedPrefixSample WedgeTerminalRows
open private PrimeFactors.WedgeTerminalRows.root_bounds
  PrimeFactors.WedgeTerminalRows.full_height from PrimeFactors.WedgeTerminalRows
open private PrimeFactors.SmallNormSquarePopulation.pair_data from PrimeFactors.SmallNormSquarePopulation

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
attribute [local irreducible] sample eligible primes ordered

/-- A hit counts the public terminal representation decision once per sorted pair. -/
noncomputable def hits := sample (fun N => accepts N (2^511)=true)

/-- A counted hit means that a strict representation actually occurs in the
last 2^511 rows of this prime product. -/
theorem mem_hits_iff {z : ℕ×ℕ} : z∈hits ↔ z∈eligible ∧
    ∃ a b, Representation (z.1*z.2) (2^511) a b := by
  have band (size : 2*X^2≤z.1*z.2) : Band (z.1*z.2) (2^511) := by
    apply full_band
    rwa [show 2*X^2=2^2047 by decide +kernel] at size
  simp only [hits,eligible,sample,mem_filter,mem_ordered]
  constructor
  · rintro ⟨⟨p,q,ne,size,hit⟩,ord⟩
    exact ⟨⟨⟨p,q,ne,size,trivial⟩,ord⟩,(exists_iff (band size)).mpr hit⟩
  · rintro ⟨⟨⟨p,q,ne,size,_⟩,ord⟩,rep⟩
    exact ⟨⟨p,q,ne,size,(exists_iff (band size)).mp rep⟩,ord⟩

/-- Lower endpoint of the global coordinate interval. -/
def leftEdge : ℕ := 2^1023-2^511
/-- Strict upper endpoint of the global coordinate interval. -/
def rightEdge : ℕ := 23*2^1019
/-- Number of blocks of five coordinates covering the interval. -/
def coordinateBlocks : ℕ := (rightEdge-leftEdge+4)/5

/-- At full width, the global coordinate interval and the short odd gap
both hold for every terminal representation. -/
theorem coordinate_bounds {N a b : ℕ} (lo : 2^2047≤N) (hi : N<2^2048)
    (odd : Odd N) (rep : Representation N (2^511) a b) :
    2^1023-2^511≤a ∧ a<23*2^1019 ∧ b-a<2*2^511 ∧ (b-a)%2=1 := by
  have bottom := PrimeFactors.WedgeTerminalRows.full_height lo
  have upper : height N<23*2^1019 := by
    apply Nat.sqrt_lt'.mpr
    have scale : 2^2048≤2*(23*2^1019)^2 := by decide +kernel
    omega
  have near := PrimeFactors.WedgeTerminalRows.root_bounds N
  have label := representation_label (full_band lo) rep
  obtain ⟨start,stop,ab,eq⟩ := rep
  have parity := Nat.odd_iff.mp odd
  have square (x : ℕ) : x^2%2=x%2 := by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one x with h|h <;> rw [h]
  rw [←eq,Nat.add_mod,square,square] at parity
  omega

/-- The phase a ≡ b−a (mod 5) would force five to divide the represented norm. -/
theorem excluded_phase {N a b : ℕ} (ab : a≤b) (eq : a^2+b^2=N) (unit : ¬5∣N) :
    a%5≠(b-a)%5 := by
  intro same
  have h : a ≡ b-a [MOD 5] := same
  have hb : b ≡ a+a [MOD 5] := by
    have add := h.symm.add_left a
    rwa [Nat.add_sub_of_le ab] at add
  have scaled := (show a^2 ≡ a^2 [MOD 5] from Nat.ModEq.refl _).add (hb.pow 2)
  rw [eq,show a^2+(a+a)^2=5*a^2 by ring] at scaled
  apply unit
  apply Nat.dvd_of_mod_eq_zero
  simpa [Nat.ModEq] using scaled

private theorem unit_five {z : ℕ×ℕ} (hz : z∈hits) : ¬5∣z.1*z.2 := by
  rw [hits,sample,mem_filter] at hz
  have mem := mem_ordered.mp hz.1
  obtain ⟨p,q,_,_,_⟩ := mem
  simp only [primes,mem_filter,mem_Ico] at p q
  have big : 5<X := by decide +kernel
  intro bad
  rcases Nat.prime_five.dvd_mul.mp bad with dvd|dvd
  · rcases (Nat.dvd_prime p.2).mp dvd with trivial|eq <;> omega
  · rcases (Nat.dvd_prime q.2).mp dvd with trivial|eq <;> omega

private def small (z : ℕ×ℕ) := (candidate (z.1*z.2)).1
private def large (z : ℕ×ℕ) := (candidate (z.1*z.2)).2
private def delta (z : ℕ×ℕ) := large z-small z

private theorem evidence {z : ℕ×ℕ} (hz : z∈hits) :
    leftEdge≤small z ∧ small z<rightEdge ∧ delta z<2*2^511 ∧ (delta z)%2=1 ∧
    (small z)%5≠(delta z)%5 ∧ (small z)^2+(small z+delta z)^2=z.1*z.2 := by
  rw [hits] at hz
  obtain ⟨_,_,_,odd,low,high,accepted⟩ := PrimeFactors.SmallNormSquarePopulation.pair_data hz
  have rep : Representation (z.1*z.2) (2^511) (small z) (large z) :=
    (representation_iff (full_band low)).mpr ⟨accepted,rfl⟩
  obtain ⟨l,r,d,o⟩ := coordinate_bounds low high odd rep
  have order := rep.2.2.1
  have eq := rep.2.2.2
  exact ⟨l,r,d,o,excluded_phase order.le eq (unit_five hz),
    by simpa only [delta,Nat.add_sub_of_le order.le] using eq⟩

/-- Pack the four permitted residues of a into digits 0 through 3. -/
private def digit (a d : ℕ) := if a%5<d%5 then a%5 else a%5-1

private def code (z : ℕ×ℕ) : ℕ×ℕ×ℕ :=
  (delta z/2,(small z-leftEdge)/5,digit (small z) (delta z))

private theorem digit_bound (a d : ℕ) : digit a d<4 := by
  unfold digit
  split <;> omega

private theorem decode {a b d l : ℕ} (al : l≤a) (bl : l≤b) (ax : a%5≠d%5)
    (bx : b%5≠d%5) (quot : (a-l)/5=(b-l)/5) (res : digit a d=digit b d) : a=b := by
  have equal : a%5=b%5 := by
    unfold digit at res
    split_ifs at res <;> omega
  have cong : a ≡ b [MOD 5] := equal
  have sub : (a-l) ≡ b-l [MOD 5] := Nat.ModEq.add_left_cancel' l (by
    rwa [Nat.add_sub_of_le al,Nat.add_sub_of_le bl])
  change (a-l)%5=(b-l)%5 at sub
  have x := Nat.mod_add_div (a-l) 5
  have y := Nat.mod_add_div (b-l) 5
  omega

attribute [local irreducible] hits leftEdge rightEdge small large delta

private def codeBox (k w : ℕ) := range k ×ˢ (range w ×ˢ range 4)

private theorem mem_box {k w i j d : ℕ} (hi : i<k) (hj : j<w) (hd : d<4) :
    (i,j,d)∈codeBox k w :=
  mem_product.mpr ⟨mem_range.mpr hi,mem_product.mpr ⟨mem_range.mpr hj,mem_range.mpr hd⟩⟩

private theorem box_card (k w : ℕ) : (codeBox k w).card=k*(w*4) := by
  simp [codeBox]

attribute [local irreducible] codeBox

private theorem into (z : ℕ×ℕ) (hz : z∈hits) : code z∈codeBox (2^511) coordinateBlocks := by
  obtain ⟨l,r,d,_,_,_⟩ := evidence (z:=z) hz
  have i : delta z/2<2^511 := by omega
  have j : (small z-leftEdge)/5<coordinateBlocks := by unfold coordinateBlocks; omega
  exact mem_box i j (digit_bound _ _)

private theorem product_unique {x y : ℕ×ℕ} (hx : x∈hits) (hy : y∈hits)
    (eq : x.1*x.2=y.1*y.2) : x=y := by
  rw [hits] at hx hy
  obtain ⟨xp,_,xo,_,_,_,_⟩ := PrimeFactors.SmallNormSquarePopulation.pair_data hx
  obtain ⟨yp,yq,yo,_,_,_,_⟩ := PrimeFactors.SmallNormSquarePopulation.pair_data hy
  obtain ⟨p,q⟩ := ordered_semiprime_pair_unique yp yq yo.le xo.le xp.one_lt eq
  exact Prod.ext p q

private theorem recover_norm {a b d e l : ℕ} (la : l≤a) (lb : l≤b)
    (od : d%2=1) (oe : e%2=1) (ad : a%5≠d%5) (be : b%5≠e%5)
    (eq : (d/2,(a-l)/5,digit a d)=(e/2,(b-l)/5,digit b e)) :
    a^2+(a+d)^2=b^2+(b+e)^2 := by
  obtain ⟨ig,rest⟩ := Prod.mk.inj eq
  obtain ⟨ib,id⟩ := Prod.mk.inj rest
  have gd : d=e := by omega
  subst e
  rw [decode la lb ad be ib id]

private theorem same_product {x y : ℕ×ℕ} (hx : x∈hits) (hy : y∈hits)
    (same : code x=code y) : x.1*x.2=y.1*y.2 := by
  have one := evidence hx
  have two := evidence hy
  have norms := recover_norm one.1 two.1 one.2.2.2.1 two.2.2.2.1
    one.2.2.2.2.1 two.2.2.2.2.1 same
  exact one.2.2.2.2.2.symm.trans (norms.trans two.2.2.2.2.2)

private theorem bounded_image {α β : Type*} (S : Finset α) (T : Finset β) (f : α → β)
    (maps : ∀ z∈S, f z∈T)
    (unique : ∀ {x y}, x∈S → y∈S → f x=f y → x=y) : S.card≤T.card :=
  card_le_card_of_injOn f (fun z hz => maps z hz) (fun _ hx _ hy same => unique hx hy same)

/-- Inject each accepted product into one short odd-gap index and a
coordinate in consecutive blocks of five, with at most four choices per block. -/
theorem candidate_count : hits.card ≤ 2^511 * (coordinateBlocks * 4) := by
  rw [←box_card]
  exact bounded_image hits _ code into fun hx hy same => product_unique hx hy (same_product hx hy same)

/-- Unconditional fraction among all sorted pairs of distinct 1024-bit
primes with a 2048-bit product. -/
theorem terminal_share : 2^489*hits.card<eligible.card := by
  have bounded := Nat.mul_le_mul_left 21000000 (Nat.mul_le_mul_left (2^489) candidate_count)
  have room : 21000000*(2^489*(2^511*(coordinateBlocks*4)))<2^2046 := by
    unfold coordinateBlocks rightEdge leftEdge
    decide +kernel
  exact Nat.lt_of_mul_lt_mul_left ((bounded.trans_lt room).trans ChebyshevPrimeSample.eligible_count)

end PrimeFactors.WedgeTerminalPopulation
