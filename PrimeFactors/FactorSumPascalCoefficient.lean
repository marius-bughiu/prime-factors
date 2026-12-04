import PrimeFactors.PascalReadout
import PrimeFactors.ShortPascalRow

/-! At twice the public square-root index, the leading 1,024 bits of the
ordinary 2,048-bit Pascal residue determine the larger prime. The decoder
uses one integer square root and its parity. The cost of obtaining those
leading modular bits remains a separate problem. -/
namespace PrimeFactors.FactorSumPascalCoefficient
set_option exponentiation.threshold 4096

noncomputable def coefficient (n k : ℕ) := (n-1).choose k
noncomputable def doubled (n k : ℕ) := (2*coefficient n k)%n

/-- An ordinary binomial coefficient in row p−1 reduces to a sign. -/
private theorem low_digit {p : ℕ} (hp : p.Prime) {j : ℕ} (small : j<p) :
    ((p-1).choose j:ZMod p)=(-1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have zero := (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr (hp.dvd_choose_self (Nat.succ_ne_zero _) small)
    have pascal : p.choose (j+1)=(p-1).choose j+(p-1).choose (j+1) := by
      conv_lhs => rw [←Nat.sub_add_cancel hp.pos]
      exact Nat.choose_succ_succ _ _
    rw [pascal,Nat.cast_add,ih (by omega)] at zero
    rw [pow_succ]
    linear_combination zero

private theorem lucas_digit {p q k : ℕ} (hp : p.Prime) (pos : 0<q) :
    (coefficient (p*q) k:ZMod p)=(-1)^(k%p)*((q-1).choose (k/p):ℕ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have eq := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=p*q-1) (k:=k)
  have rep : p*q-1=p*(q-1)+(p-1) := by
    have qa := Nat.sub_add_cancel pos
    have pa := Nat.sub_add_cancel hp.pos
    have pq := Nat.sub_add_cancel (Nat.mul_pos hp.pos pos)
    nlinarith only [congrArg (p*·) qa,pa,pq]
  have red : (p*q-1)%p=p-1 := by rw [rep,Nat.mul_add_mod,Nat.mod_eq_of_lt (show p-1<p by have := hp.pos; omega)]
  have quo : (p*q-1)/p=q-1 := by rw [rep,Nat.mul_add_div hp.pos,Nat.div_eq_of_lt (show p-1<p by have := hp.pos; omega),add_zero]
  rw [red,quo] at eq
  have z := (ZMod.natCast_eq_natCast_iff ..).mpr eq
  simpa only [coefficient,Nat.cast_mul,low_digit hp (Nat.mod_lt k hp.pos)] using z

private theorem width_bounds {p q : ℕ} (hp : p.Prime) (lt : p<q) (op : Odd p) (oq : Odd q) :
    3≤p ∧ p+2≤q := by
  obtain ⟨i,hi⟩ := op
  obtain ⟨j,hj⟩ := oq
  have := hp.two_le
  omega

/-- This pair of congruences is constant at every even index in the
intersection of the third p-block and the second q-block. -/
theorem plateau {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (oq : Odd q) (even : Even k) (start : 2*p≤k) (middle : q≤k)
    (top : k<3*p) (below : k<2*q) :
    (coefficient (p*q) k:ZMod p)=((q-1).choose 2:ℕ) ∧
    (coefficient (p*q) k:ZMod q)=1-(p:ZMod q) := by
  have pblock : k/p=2 := by apply Nat.div_eq_of_lt_le <;> omega
  have qblock : k/q=1 := by apply Nat.div_eq_of_lt_le <;> omega
  have PM := Nat.mod_add_div k p
  have QM := Nat.mod_add_div k q
  rw [pblock] at PM
  rw [qblock] at QM
  obtain ⟨i,ei⟩ := even
  have ep : Even (k%p) := ⟨i-p,by omega⟩
  have oq' : Odd (k%q) := by obtain ⟨j,hj⟩ := oq; exact ⟨i-j-1,by omega⟩
  have L := lucas_digit (k:=k) hp hq.pos
  have R := lucas_digit (k:=k) hq hp.pos
  rw [Nat.mul_comm q p] at R
  rw [ep.neg_one_pow,pblock,one_mul] at L
  rw [oq'.neg_one_pow,qblock,Nat.choose_one_right,Nat.cast_sub hp.pos,Nat.cast_one,neg_one_mul] at R
  exact ⟨L,by linear_combination R⟩

/-- The nonmodular representative is (q−1)(q−2)−2p. Writing it
relative to (q−3)² makes the entire quantization margin explicit. -/
def representative (p q : ℕ) := (q-3)^2+(3*q-(2*p+7))

private theorem rep_arithmetic {p q : ℕ} (p3 : 3≤p) (gap : p+2≤q) :
    representative p q+2*p=(q-1)*(q-2) ∧
    representative p q+2*p+3*q=q^2+2 := by
  have q3 : 3≤q := by omega
  have room : 2*p+7≤3*q := by omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le q3
  simp only [representative,show 3+j-3=j by omega,show 3+j-1=j+2 by omega,
    show 3+j-2=j+1 by omega]
  have pay := Nat.sub_add_cancel room
  constructor <;> nlinarith only [pay]

/-- At every plateau index, the doubled public value is this representative
modulo the single public modulus. -/
theorem residue {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (even : Even k) (start : 2*p≤k) (middle : q≤k)
    (top : k<3*p) (below : k<2*q) :
    doubled (p*q) k=representative p q%(p*q) := by
  obtain ⟨P,Q⟩ := plateau hp hq oq even start middle top below
  obtain ⟨p3,gap⟩ := width_bounds hp lt op oq
  obtain ⟨first,second⟩ := rep_arithmetic p3 gap
  have evenq : 2∣(q-1)*(q-2) := dvd_mul_of_dvd_left
    (show 2∣q-1 by obtain ⟨t,ht⟩:=oq; exact ⟨t,by omega⟩) _
  have choose : 2*(q-1).choose 2=(q-1)*(q-2) := by
    rw [Nat.choose_two_right,show q-1-1=q-2 by omega,Nat.mul_div_cancel' evenq]
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes hp hq).mpr lt.ne)).mp
  constructor
  · apply (ZMod.natCast_eq_natCast_iff ..).mp
    have a := congrArg (fun z : ℕ => (z:ZMod p)) first
    have b := congrArg (fun z : ℕ => (z:ZMod p)) choose
    push_cast at a b ⊢
    rw [ZMod.natCast_self] at a
    rw [P]; linear_combination b-a
  · apply (ZMod.natCast_eq_natCast_iff ..).mp
    have a := congrArg (fun z : ℕ => (z:ZMod q)) second
    push_cast at a ⊢
    rw [ZMod.natCast_self] at a
    rw [Q]; linear_combination -a

theorem public_index {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) (bal : q<2*p) :
    let k:=2*(p*q).sqrt
    2*p≤k ∧ q≤k ∧ k<3*p ∧ k<2*q := by
  dsimp only
  have lower : p≤(p*q).sqrt := Nat.le_sqrt.mpr (Nat.mul_le_mul_left p lt.le)
  have upper : (p*q).sqrt<q := Nat.sqrt_lt.mpr (Nat.mul_lt_mul_of_pos_right lt hq.pos)
  have sq := Nat.sqrt_le' (p*q)
  have bound := Nat.mul_lt_mul_of_pos_left bal hp.pos
  refine ⟨by omega,by omega,?_,by omega⟩
  nlinarith only [sq,bound,sq_nonneg (p:ℤ)]

private theorem rep_bounds {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p) :
    (q-3)^2+(p*q).sqrt≤representative p q+1 ∧ representative p q<(q-2)^2 ∧
    representative p q<2*(p*q) := by
  obtain ⟨p3,gap⟩ := width_bounds hp lt op oq
  let V := representative p q
  have form := (rep_arithmetic p3 gap).2
  change V+2*p+3*q=q^2+2 at form
  have q3 : 3≤q := by omega
  have q2 : 2≤q := by omega
  have sub3 := Nat.sub_add_cancel q3
  have sub2 := Nat.sub_add_cancel q2
  have root : (p*q).sqrt≤q-2 := by
    have bound := Nat.mul_le_mul_right q (show p≤q-2 by omega)
    have alg : (q-1)*(q-1)=(q-2)*q+1 := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le q2
      simp only [show 2+j-1=j+1 by omega,show 2+j-2=j by omega]
      ring
    have := Nat.sqrt_lt.mpr (show p*q<(q-1)*(q-1) by omega)
    omega
  have bottom : (q-3)^2+(p*q).sqrt≤V+1 := by
    dsimp [V,representative]
    omega
  have top : V<(q-2)^2 := by
    have alg : (q-2)^2+4*q=q^2+4 := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le q2
      rw [show 2+j-2=j by omega]
      ring
    omega
  have twice : V<2*(p*q) := by
    have bound := Nat.mul_lt_mul_of_pos_right bal hq.pos
    rw [←pow_two, mul_assoc] at bound
    omega
  exact ⟨bottom,top,twice⟩

/-- The canonical *undoubled* residue on the public second plateau. -/
noncomputable def raw (n : ℕ) := coefficient n (2*n.sqrt)%n

/-- The doubled integer representative is even and lies below 2N. Thus
the undoubled canonical residue is exactly its ordinary integer half. -/
theorem raw_exact {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p) :
    2*raw (p*q)=representative p q := by
  obtain ⟨p3,gap⟩ := width_bounds hp lt op oq
  have rep := (rep_arithmetic p3 gap).1
  have evenq : 2∣(q-1)*(q-2) := dvd_mul_of_dvd_left
    (show 2∣q-1 by obtain ⟨i,hi⟩:=oq; exact ⟨i,by omega⟩) _
  obtain ⟨i,hi⟩ := evenq
  have even : 2∣representative p q := ⟨i-p,by omega⟩
  obtain ⟨v,hv⟩ := even
  have upper := (rep_bounds hp hq lt op oq bal).2.2
  obtain ⟨a,b,c,d⟩ := public_index hp hq lt bal
  have eq := residue hp hq lt op oq (even_two_mul _) a b c d
  rw [hv] at eq
  have cong : coefficient (p*q) (2*(p*q).sqrt) ≡ v [MOD p*q] :=
    Nat.ModEq.cancel_left_of_coprime ((op.mul oq).coprime_two_right) eq
  change raw (p*q)=v%(p*q) at cong
  rw [Nat.mod_eq_of_lt (by omega : v<p*q)] at cong
  omega

/-- The canonical coefficient satisfies this exact ordinary-integer
identity before any reduction to a residue modulus. -/
theorem raw_identity {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p) :
    2*raw (p*q)+2*p+3*q=q^2+2 := by
  obtain ⟨p3,gap⟩ := width_bounds hp lt op oq
  rw [raw_exact hp hq lt op oq bal]
  exact (rep_arithmetic p3 gap).2

/-- If the supplied original residue has been rounded down by less than
half a square-root unit, the larger prime is an unadjusted integer root
plus three. -/
theorem raw_root {p q z : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p)
    (lo : z≤raw (p*q)) (close : 2*(raw (p*q)-z)<(p*q).sqrt) :
    (2*z).sqrt+3=q := by
  obtain ⟨p3,gap⟩ := width_bounds hp lt op oq
  have precise := raw_exact hp hq lt op oq bal
  obtain ⟨bottom,top,_⟩ := rep_bounds hp hq lt op oq bal
  have right : (2*z).sqrt<q-2 := Nat.sqrt_lt.mpr (by rw [←pow_two]; omega)
  have left : q-3≤(2*z).sqrt := Nat.le_sqrt.mpr (by rw [←pow_two]; omega)
  omega

/-- Adjust the integer root upwards to an even integer before adding three. -/
noncomputable def rawDecode (z : ℕ) := 2*(((2*z).sqrt+1)/2)+3

/-- The parity of the larger prime allows another integer of square-root
slack. This statement measures the full permitted downward error. -/
theorem raw_parity {p q z : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p)
    (lo : z≤raw (p*q)) (close : 2*(raw (p*q)-z)+10≤3*q) :
    rawDecode z=q := by
  obtain ⟨p3,gap⟩ := width_bounds hp lt op oq
  have precise := raw_exact hp hq lt op oq bal
  have form := (rep_arithmetic p3 gap).2
  have top := (rep_bounds hp hq lt op oq bal).2.1
  have alg : (q-4)^2+8*q=q^2+16 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 4≤q)
    rw [show 4+j-4=j by omega]; ring
  have right : (2*z).sqrt<q-2 := Nat.sqrt_lt.mpr (by rw [←pow_two]; omega)
  have left : q-4≤(2*z).sqrt := Nat.le_sqrt.mpr (by rw [←pow_two]; omega)
  obtain ⟨j,hj⟩ := oq
  unfold rawDecode
  omega

private theorem bucket_room {b p q : ℕ} (large : 128≤b) (bound : b^2≤2*(p*q))
    (order : p≤q) : 2*b+8≤3*q := by
  have sq := Nat.mul_le_mul_right q order
  by_contra! h
  have test := Nat.mul_self_le_mul_self (show 3*q≤2*b+8 by omega)
  have b2 := Nat.mul_le_mul_right b large
  nlinarith only [test,bound,sq,b2,large]

/-- A public bucket B through sqrt(2N) is admissible once B≥128.
This also gives smaller-width controls of the half-width decoder. -/
theorem raw_bucket {p q B : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p) (large : 128≤B) (bound : B^2≤2*(p*q)) :
    rawDecode (raw (p*q)/B*B)=q := by
  have room := bucket_room large bound lt.le
  apply raw_parity hp hq lt op oq bal (Nat.div_mul_le_self ..)
  have rem := Nat.mod_lt (raw (p*q)) (by omega : 0<B)
  have sum := Nat.div_add_mod (raw (p*q)) B
  rw [mul_comm B] at sum
  omega

/-- At full width the 1,024 leading bits of the original 2,048-bit
residue suffice. The lowest 1,024 bits never enter this decoder. -/
theorem raw_half_width {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p) (wide : 2^2047≤p*q) :
    rawDecode (raw (p*q)/2^1024*2^1024)=q := by
  apply raw_bucket hp hq lt op oq bal (by decide)
  exact Nat.mul_le_mul_left 2 wide

private theorem coarse_lifts {p q U z : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p)
    (reading : U=doubled (p*q) (2*(p*q).sqrt)) (lo : z≤U) (near : U<z+(p*q).sqrt) :
    (representative p q<p*q → z.sqrt+3=q) ∧ (p*q≤representative p q → (z+p*q).sqrt+3=q) := by
  obtain ⟨p3,gap⟩ := width_bounds hp lt op oq
  obtain ⟨a,b,c,d⟩ := public_index hp hq lt bal
  have key := residue hp hq lt op oq (even_two_mul _) a b c d
  rw [reading,key] at lo near
  let V := representative p q
  obtain ⟨bottom,top,twice⟩ := rep_bounds hp hq lt op oq bal
  change _≤V+1 at bottom
  change V<_ at top twice
  have read {x : ℕ} (up : x≤V) (close : V<x+(p*q).sqrt) : x.sqrt+3=q := by
    have right : x.sqrt<q-2 := Nat.sqrt_lt.mpr (by simpa only [pow_two] using (up.trans_lt top))
    have left : q-3≤x.sqrt := Nat.le_sqrt.mpr (by rw [←pow_two]; omega)
    omega
  constructor
  · intro small
    apply read
    · change z≤V%(p*q) at lo
      rwa [Nat.mod_eq_of_lt small] at lo
    · change V%(p*q)<z+(p*q).sqrt at near
      rwa [Nat.mod_eq_of_lt small] at near
  · intro large
    change p*q≤V at large
    have rep : V%(p*q)=V-p*q := by rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    change z≤V%(p*q) at lo
    change V%(p*q)<z+(p*q).sqrt at near
    rw [rep] at lo near
    exact read (by omega) (by omega)

/-- Knowing the integer residue from below to within floor(sqrt N)
already gives the larger prime. There are just two possible lifts. -/
theorem coarse_read {p q U z : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p)
    (reading : U=doubled (p*q) (2*(p*q).sqrt)) (lo : z≤U) (near : U<z+(p*q).sqrt) :
    z.sqrt+3=q ∨ (z+p*q).sqrt+3=q := by
  obtain ⟨first,second⟩ := coarse_lifts hp hq lt op oq bal reading lo near
  exact (lt_or_ge (representative p q) (p*q)).imp first second

/-- Quantization in any public bucket through floor(sqrt N), including
a dyadic bucket, preserves one of the two square-root candidates. -/
theorem coarse_prefix {p q B : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p) (positive : 0<B) (width : B≤(p*q).sqrt) :
    let U := doubled (p*q) (2*(p*q).sqrt)
    let z := U/B*B
    z.sqrt+3=q ∨ (z+p*q).sqrt+3=q := by
  dsimp only
  apply coarse_read hp hq lt op oq bal rfl (Nat.div_mul_le_self ..)
  have rem := Nat.mod_lt (doubled (p*q) (2*(p*q).sqrt)) positive
  have sum := Nat.div_add_mod (doubled (p*q) (2*(p*q).sqrt)) B
  rw [mul_comm B] at sum
  omega

/-- For a 2,048-bit input, discarding the bottom 1,023 bits of the
doubled modular coefficient still suffices. -/
theorem wide_read {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p) (wide : 2^2047≤p*q) :
    let U := doubled (p*q) (2*(p*q).sqrt)
    let z := U/2^1023*2^1023
    z.sqrt+3=q ∨ (z+p*q).sqrt+3=q := by
  apply coarse_prefix hp hq lt op oq bal (by positivity)
  apply Nat.le_sqrt.mpr
  rw [←pow_two,←pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 1023*2≤2047)).trans wide

/-- The nonmodular representative reaches the public modulus exactly at
prime gaps of six or more. Gaps two and four use the lower lift. -/
theorem wrap_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p) :
    p*q≤representative p q ↔ p+6≤q := by
  obtain ⟨p3,gap⟩ := width_bounds hp lt op oq
  have form := (rep_arithmetic p3 gap).2
  constructor
  · intro wrap
    by_contra! close
    have options : q=p+2 ∨ q=p+4 := by
      obtain ⟨i,hi⟩ := op
      obtain ⟨j,hj⟩ := oq
      omega
    rcases options with rfl|rfl
    · nlinarith only [form,wrap,p3]
    · have p7 : 7≤p := by
        by_contra! h
        have h5 : p=5 := by obtain ⟨i,hi⟩:=op; omega
        subst p
        exact (by decide : ¬Nat.Prime 9) hq
      nlinarith only [form,wrap,p7]
  · intro large
    have bound := Nat.mul_le_mul_right q large
    nlinarith only [bound,form,gap]

/-- The same coarse observation chooses the lift without an additional
factor test. An unwrapped observation lies within 4 floor(sqrt N) of N.
A wrapped one is farther away, uniformly over all permitted roundings. -/
theorem choose_lift {p q U z : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p)
    (reading : U=doubled (p*q) (2*(p*q).sqrt)) (lo : z≤U) (near : U<z+(p*q).sqrt) :
    p*q<z+4*(p*q).sqrt ↔ representative p q<p*q := by
  obtain ⟨p3,gap⟩ := width_bounds hp lt op oq
  obtain ⟨a,b,c,d⟩ := public_index hp hq lt bal
  have key := residue hp hq lt op oq (even_two_mul _) a b c d
  let V := representative p q
  have form := (rep_arithmetic p3 gap).2
  change V+2*p+3*q=q^2+2 at form
  have lower : p≤(p*q).sqrt := Nat.le_sqrt.mpr (Nat.mul_le_mul_left p lt.le)
  have upper : (p*q).sqrt<q := Nat.sqrt_lt.mpr (Nat.mul_lt_mul_of_pos_right lt hq.pos)
  have head : p*q≤V+3*p := by
    have bound := Nat.mul_le_mul_right (q-1) gap
    have pred := Nat.sub_add_cancel (by omega : 1≤q)
    nlinarith only [bound,form,congrArg (p*·) pred,congrArg (q*·) pred,pred]
  have tail : V+4*q<2*(p*q) := by
    have bound := Nat.mul_le_mul_right q (show q+1≤2*p by omega)
    nlinarith only [form,bound,p3]
  rw [reading,key] at lo near
  change z≤V%(p*q) at lo
  change V%(p*q)<z+(p*q).sqrt at near
  change _ ↔ V<p*q
  by_cases small : V<p*q
  · rw [Nat.mod_eq_of_lt small] at near
    exact iff_of_true (by omega) small
  · have rd : V%(p*q)=V-p*q := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [rd] at lo
    exact iff_of_false (by omega) small

/-- Single-square-root decoding from the public product and a coarse read.
The public cutoff already uses sqrt N. -/
noncomputable def decode (n z : ℕ) :=
  (if n<z+4*n.sqrt then z else z+n).sqrt+3

theorem single_root {p q U z : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p)
    (reading : U=doubled (p*q) (2*(p*q).sqrt)) (lo : z≤U) (near : U<z+(p*q).sqrt) :
    decode (p*q) z=q := by
  have lifts := coarse_lifts hp hq lt op oq bal reading lo near
  have choose := choose_lift hp hq lt op oq bal reading lo near
  unfold decode
  split_ifs with h
  · exact lifts.1 (choose.mp h)
  · exact lifts.2 (le_of_not_gt (choose.not.mp h))

theorem quantized_root {p q B : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p) (positive : 0<B) (width : B≤(p*q).sqrt) :
    let U := doubled (p*q) (2*(p*q).sqrt)
    decode (p*q) (U/B*B)=q := by
  dsimp only
  apply single_root hp hq lt op oq bal rfl (Nat.div_mul_le_self ..)
  have rem := Nat.mod_lt (doubled (p*q) (2*(p*q).sqrt)) positive
  have sum := Nat.div_add_mod (doubled (p*q) (2*(p*q).sqrt)) B
  rw [mul_comm B] at sum
  omega

/-- The upper part of the unscaled doubled modular residue, with its lowest
1,023 bits discarded, determines q by the public one-root decoder. -/
theorem wide_single {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p) (wide : 2^2047≤p*q) :
    let U := doubled (p*q) (2*(p*q).sqrt)
    decode (p*q) (U/2^1023*2^1023)=q := by
  apply quantized_root hp hq lt op oq bal (by positivity)
  apply Nat.le_sqrt.mpr
  rw [←pow_two,←pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 1023*2≤2047)).trans wide

private theorem multiple {q u : ℕ} (pos : 0<u) (small : u<2*q) (hit : q∣u) : u=q := by
  obtain ⟨j,rfl⟩ := hit
  have lim : j<2 := Nat.lt_of_mul_lt_mul_left (by simpa only [mul_comm 2 q] using small)
  interval_cases j <;> simp_all

/-- At every plateau column and every probe offset in [q,2q), the
larger prime appears in the shifted coefficient exactly at the factor-sum
index. Other offsets may still reveal the smaller prime. -/
theorem larger_iff {p q k r : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (oq : Odd q) (even : Even k) (start : 2*p≤k) (middle : q≤k) (top : k<3*p) (below : k<2*q)
    (lower : q≤r) (upper : r<2*q) :
    q∣coefficient (p*q) k+r+1 ↔ r=p+q-2 := by
  have R := (plateau hp hq oq even start middle top below).2
  have p2 := hp.two_le
  have cast : ((coefficient (p*q) k+r+1:ℕ):ZMod q)=(r+2-p:ℕ) := by
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_sub (show p≤r+2 by omega),Nat.cast_ofNat,R]
    ring
  rw [←ZMod.natCast_zmod_eq_zero_iff_dvd,cast,ZMod.natCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro hit
    have := multiple (by omega : 0<r+2-p) (by omega : r+2-p<2*q) hit
    omega
  · intro h
    rw [show r+2-p=q by omega]

/-- At the hidden sum the gcd is exactly q. The unfactored shifted
integer and the row column both have integer-only definitions. -/
theorem sum_gcd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p) :
    let r := p+q-2
    (coefficient (p*q) r+r+1).gcd (p*q)=q := by
  obtain ⟨p3,gap⟩ := width_bounds hp lt op oq
  let r := p+q-2
  have parity : Even r := by
    obtain ⟨i,hi⟩ := op
    obtain ⟨j,hj⟩ := oq
    exact ⟨i+j,by dsimp only [r]; omega⟩
  have start : 2*p≤r := by dsimp only [r]; omega
  have middle : q≤r := by dsimp only [r]; omega
  have top : r<3*p := by dsimp only [r]; omega
  have below : r<2*q := by dsimp only [r]; omega
  have hit := (larger_iff hp hq lt oq parity start middle top below middle below).mpr rfl
  change (coefficient (p*q) r+r+1).gcd (p*q)=q
  rw [mul_comm p q]
  apply NormBatchGCD.one_batch hp (by simpa only [mul_comm p q] using hit)
  rw [mul_comm q p]
  intro d
  have twice := dvd_mul_of_dvd_right d 2
  have P := (plateau hp hq oq parity start middle top below).1
  have product : 2*(q-1).choose 2=(q-1)*(q-2) := by
    rw [Nat.choose_two_right,show q-1-1=q-2 by omega,Nat.mul_div_cancel' (dvd_mul_of_dvd_left
      (show 2∣q-1 by obtain ⟨t,ht⟩:=oq; exact ⟨t,by omega⟩) _)]
  have zP := congrArg (fun z : ℕ => (z:ZMod p)) product
  have z := (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr twice
  have rcast : (r:ZMod p)=(q:ZMod p)-2 := by
    simp only [r,Nat.cast_sub (show 2≤p+q by omega),Nat.cast_add,Nat.cast_ofNat,ZMod.natCast_self,zero_add]
  push_cast at z zP
  rw [P,rcast] at z
  simp only [Nat.cast_sub (show 1≤q by omega),Nat.cast_sub (show 2≤q by omega),Nat.cast_one,Nat.cast_ofNat] at zP
  have stop : ((q*(q-1):ℕ):ZMod p)=0 := by
    push_cast [Nat.cast_sub (show 1≤q by omega)]
    linear_combination z-zP
  rcases hp.dvd_mul.mp ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp stop) with factor|factor
  · exact lt.ne ((hq.dvd_iff_eq hp.ne_one).mp factor).symm
  · have := multiple (by omega : 0<q-1) (by omega : q-1<2*p) factor
    omega

/-- Materializing this public coefficient requires at least k+1 bits for
k=2 floor(sqrt N) as soon as floor(sqrt N)≥5. This is a cost for exact
integer materialization, without claiming a lower bound for modular digits. -/
theorem exact_size {n : ℕ} (size : 5≤n.sqrt) :
    2^(2*n.sqrt)≤coefficient n (2*n.sqrt) := by
  apply ShortPascalRow.entry_floor
  have sq := Nat.sqrt_le' n
  have bound := Nat.mul_le_mul_right n.sqrt size
  nlinarith only [sq,bound,size,Nat.sub_add_cancel (show 1≤n by nlinarith only [sq,bound,size])]

end PrimeFactors.FactorSumPascalCoefficient
