import PrimeFactors.HigherGridParityDefinitions
import PrimeFactors.QuarterJacobiPrefixGrid
import PrimeFactors.QuadraticMomentGridRecurrence
import PrimeFactors.JacobiEighthParity

/-! # Leading Newton digits of the actual prime-product readings

An ordered Jacobi prefix has the parity of its number of coprime positions.
On each of the two square grids, the odd part of the Newton diagonal leaves
the parity of one binomial coefficient in every surviving row. -/

namespace PrimeFactors.PrimeProductGridDigits

open Finset Polynomial NegativeEightTamePair QuadraticMomentPolynomial OrderedDyadicMomentReadings
open JacobiProgressionWeights PeriodicMomentCongruence PairedGridEncoding EvenMomentFactorialBounds
open HigherGridParityResidues
open private PrimeFactors.QuarterJacobiPrefixGrid.endpoint_unique from PrimeFactors.QuarterJacobiPrefixGrid
open private PrimeFactors.PairedGridEncoding.row_eq PrimeFactors.PairedGridEncoding.seeds_eq
  PrimeFactors.PairedGridEncoding.row_near from PrimeFactors.PairedGridEncoding

noncomputable section

private noncomputable def offset (plus : Bool) : ℕ := if plus then 1 else 9
private noncomputable def mask (plus : Bool) (i : ℕ) : ℤ := if plus then c4 i+c8 i else c4 i-c8 i
private noncomputable def signed (plus : Bool) (F G : ℕ → ℚ) := if plus then F+G else F-G

private theorem prefix_bit {p q i U : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (odd : Odd (p*q)) (oi : Odd i) (even : 2∣U) (small : i<U) :
    orderedPrefix (p*q) U i ≡ ((i*(p*q)/U+i*p/U+i*q/U:ℕ):ℤ) [ZMOD 2] := by
  let N := p*q
  have up : 0<U := by omega
  have ni : Odd (i*N) := oi.mul odd
  have rem : i*N%U≠0 := by
    intro h
    have eo := Nat.mod_mod_of_dvd (i*N) even
    rw [h] at eo
    have := Nat.odd_iff.mp ni
    omega
  have ep : endpoint N U i=i*N/U+1 := by
    have decomp := Nat.mod_add_div (i*N) U
    have bound := Nat.mod_lt (i*N) up
    apply PrimeFactors.QuarterJacobiPrefixGrid.endpoint_unique up <;> rw [Nat.mul_succ] <;> omega
  have large : 1<N := pp.one_lt.trans_le (Nat.le_mul_of_pos_right p qp.pos)
  have eq : orderedPrefix N U i=JacobiEighthParity.characterSum N (i*N/U) := by
    unfold orderedPrefix prefixSum JacobiEighthParity.characterSum
    have set : range (i*N/U+1)=insert 0 (Ioc 0 (i*N/U)) := by
      ext s
      simp only [mem_range,mem_insert,mem_Ioc,Nat.lt_succ_iff]
      have nonneg := Nat.zero_le (i*N/U)
      omega
    rw [ep,set,sum_insert (by simp),Nat.cast_zero,jacobiSym.zero_left large,zero_add]
  have below : i*N/U<N := (Nat.div_lt_iff_lt_mul up).mpr
    (by simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right small (by omega : 0<N))
  have count := FractionalNonunitPrefix.count_to pp qp ne _ below
  have bit := JacobiEighthParity.parity (by omega : N≠0) (i*N/U)
  have swap (n a b : ℕ) : n/a/b=n/b/a := by rw [Nat.div_div_eq_div_mul,Nat.mul_comm a b,←Nat.div_div_eq_div_mul]
  have byp : i*N/U/p=i*q/U := by
    rw [swap,show i*N=i*q*p by dsimp [N]; ring,Nat.mul_div_cancel _ pp.pos]
  have byq : i*N/U/q=i*p/U := by
    rw [swap,show i*N=i*p*q by dsimp [N]; ring,Nat.mul_div_cancel _ qp.pos]
  rw [count,byp,byq] at bit
  rw [eq]
  apply (ZMod.intCast_eq_intCast_iff ..).mp
  simpa only [N,sub_eq_add_neg,CharTwo.neg_eq,Nat.cast_add,Int.cast_add,Int.cast_natCast,
      add_assoc,add_comm,add_left_comm] using eq_sub_of_add_eq bit

private theorem odd_diagonal (r : ℕ) :
    ∃ d : ℤ, Odd d ∧ (16:ℤ)^r*r.factorial=2^(bits 4 r)*d := by
  have get := DifferenceLane.dyadic_diagonal (bits 4 r) 4 r 1
  obtain ⟨d,hd⟩ := get.mpr (by simp [DifferenceLane.precision,bits])
  simp only [one_mul,show (2:ℤ)^4=16 by decide] at hd
  refine ⟨d,?_,hd⟩
  by_contra! no
  obtain ⟨t,ht⟩ := (Int.not_odd_iff_even.mp no).two_dvd
  have higher : (2:ℤ)^(bits 4 r+1)∣1*((2:ℤ)^4)^r*r.factorial := by
    refine ⟨t,?_⟩
    rw [one_mul,show (2:ℤ)^4=16 by decide,hd,ht,pow_succ]
    ring
  have impossible := (DifferenceLane.dyadic_diagonal _ 4 r 1).mp higher
  simp [DifferenceLane.precision,bits] at impossible

private theorem mask_cell {N i : ℕ} (one : N%8=1) (odd : Odd i) (b : Bool) :
    (if (N*i)^2%16=offset b then mask b i=2 ∨ mask b i= -2 else mask b i=0) := by
  have n8 : N^2 ≡ 1 [MOD 16] := by
    let n := N%16
    have tab : ∀ a : Fin 16, a.val%8=1 → a.val^2%16=1 := by decide
    have h := tab ⟨n,Nat.mod_lt _ (by decide)⟩ ((Nat.mod_mod_of_dvd _ (by decide : 8∣16)).trans one)
    exact ((Nat.mod_modEq N 16).symm.pow 2).trans h
  have ni : (N*i)^2%16=i^2%16 := by simpa only [mul_pow,one_mul] using n8.mul_right (i^2)
  rw [ni]
  have x := Nat.mod_modEq i 16
  have eq : i^2%16=(i%16)^2%16 := (x.symm.pow 2)
  have eo : Odd (i%16) := Nat.odd_iff.mpr ((Nat.mod_mod_of_dvd _ (by decide : 2∣16)).trans (Nat.odd_iff.mp odd))
  have table : ∀ b : Bool, ∀ j : Fin 16, Odd j.val →
      (if j.val^2%16=offset b then mask b j.val=2 ∨ mask b j.val= -2 else mask b j.val=0) := by
    simp only [mask,c4,c8,ZMod.χ₄_nat_eq_if_mod_four,ZMod.χ₈'_nat_eq_if_mod_eight]; decide
  have same : mask b (i%16)=mask b i := by
    simp only [mask,c4,c8,ZMod.χ₄_nat_eq_if_mod_four,ZMod.χ₈'_nat_eq_if_mod_eight,
      Nat.mod_mod_of_dvd _ (by decide : 2∣16),Nat.mod_mod_of_dvd _ (by decide : 4∣16),
      Nat.mod_mod_of_dvd _ (by decide : 8∣16)]
  rw [eq,←same]
  exact table b ⟨_,Nat.mod_lt _ (by decide)⟩ eo

private theorem cell {N i : ℕ} (one : N%8=1) (odd : Odd i) (r : ℕ) (b : Bool) :
    2*mask b i*(grid (offset b) 16 r).eval (((N:ℤ)*i)^2) ≡
      2^(bits 4 r+2)*(gate (offset b) r N i : ℤ) [ZMOD 2^(bits 4 r+3)] := by
  let a:=offset b
  let x:=(N*i)^2
  have maskv := mask_cell one odd b
  by_cases lane : x%16=a
  · have fits : a≤x := lane ▸ Nat.mod_le x 16
    let t:=(x-a)/16
    have decomp : x=a+16*t := by dsimp [t]; omega
    have pe : (((N:ℤ)*i)^2)=(a:ℤ)+16*(t:ℤ) := by exact_mod_cast decomp
    have chooseEval : (grid a 16 r).eval (((N:ℤ)*i)^2) =
        16^r*r.factorial*(t.choose r:ℤ) := by
      rw [pe,eval_grid,DifferenceLane.basis_on_lane,Ring.choose_natCast]
    obtain ⟨d,⟨v,hv⟩,hd⟩ := odd_diagonal r
    change 2*mask b i*(grid a 16 r).eval _ ≡ _ [ZMOD _]
    rw [chooseEval,hd,hv]
    have casesM : mask b i=2 ∨ mask b i= -2 := by simpa [x,a,lane] using maskv
    have sel : gate a r N i=(if Odd (t.choose r) then 1 else 0) := by simp [gate,←lane,t,x,a]
    rw [sel]
    by_cases yes : Odd (t.choose r)
    · rw [if_pos yes,Nat.cast_one]
      obtain ⟨u,hu⟩ := yes
      have qe : (t.choose r:ℤ)=2*(u:ℤ)+1 := by exact_mod_cast hu
      rw [qe,Int.modEq_iff_dvd]
      rcases casesM with h|h <;> rw [h]
      · exact ⟨-(2*v*u+v+u),by push_cast; ring⟩
      · exact ⟨2*v*u+v+u+1,by push_cast; ring⟩
    · rw [if_neg yes,Nat.cast_zero,mul_zero]
      obtain ⟨u,hu⟩:=Nat.not_odd_iff_even.mp yes
      have qe : (t.choose r:ℤ)=(u:ℤ)+u := by exact_mod_cast hu
      rw [qe,Int.modEq_iff_dvd]
      rcases casesM with h|h <;> rw [h]
      · exact ⟨-(2*v+1)*u,by push_cast; ring⟩
      · exact ⟨(2*v+1)*u,by push_cast; ring⟩
  · have wrong : (N*i)^2%16≠offset b := lane
    simp [wrong,gate] at maskv ⊢
    simp [maskv]

private noncomputable def momentRow (N k : ℕ) (P : ℤ[X]) (c : ℕ → ℤ) :=
  ∑ t∈range (2^(k-2)), let i := 2*t+1
    2*c i*P.eval (((N:ℤ)*i)^2)*orderedPrefix N (2^k) i

private theorem shift_half {N k : ℕ} (P : ℤ[X]) (c : ℕ → ℤ) (F : ℕ → ℚ)
    (near : ∀ v, F v-2*(N:ℚ)^(2*v)*(halfSum N k v c:ℚ)∈multiples k) :
    shifted P F 0-(momentRow N k P c:ℚ)∈multiples k := by
  have atRow (v : ℕ) :
      (2*(N:ℤ)^(2*v)*halfSum N k v c)=
        ∑ t∈range (2^(k-2)), let i := 2*t+1
          2*c i*(((N:ℤ)*i)^2)^v*orderedPrefix N (2^k) i := by
    unfold halfSum
    rw [mul_sum]
    apply sum_congr rfl
    intro t _
    dsimp only
    rw [←pow_mul,mul_pow]
    ring
  have h : (∑ v∈P.support,(P.coeff v:ℚ)*(F v-(2*(N:ℤ)^(2*v)*halfSum N k v c:ℤ)))∈multiples k := by
    apply (multiples k).sum_mem
    intro v _
    simpa only [zsmul_eq_mul,Int.cast_mul,Int.cast_ofNat,Int.cast_pow,Int.cast_natCast]
      using (multiples k).zsmul_mem (near v) (P.coeff v)
  simp only [mul_sub,sum_sub_distrib] at h
  change ((∑ v∈P.support,(P.coeff v:ℚ)*F (0+v))-_ :ℚ) ∈ _
  simp only [Nat.zero_add]
  convert h using 2
  simp only [atRow, momentRow, Int.cast_sum, Int.cast_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  simp only [eval_eq_sum,Polynomial.sum,Int.cast_sum,sum_mul,mul_sum]
  apply sum_congr rfl
  intro v _
  push_cast
  ring

private theorem mask_row {N k : ℕ} (one : N%8=1) (ns : ¬IsSquare N) (prec : 3≤k)
    (P : ℤ[X]) (b : Bool) :
    shifted P (signed b (values 4 N c4) (values 8 N c8)) 0 -
      (momentRow N k P (mask b):ℚ)∈multiples k := by
  have four := shift_half P c4 (values 4 N c4) (fun v => (half_native one ns prec v).1)
  have eight := shift_half P c8 (values 8 N c8) (fun v => (half_native one ns prec v).2)
  cases b
  · have split : momentRow N k P (mask false)=momentRow N k P c4-momentRow N k P c8 := by
      simp only [momentRow,mask,Bool.false_eq_true,if_false,mul_sub,sub_mul,sum_sub_distrib]
    rw [signed,if_neg (by decide),shifted_sub,split,Int.cast_sub]
    convert (multiples k).sub_mem four eight using 1
    ring
  · have split : momentRow N k P (mask true)=momentRow N k P c4+momentRow N k P c8 := by
      simp only [momentRow,mask,if_true,mul_add,add_mul,sum_add_distrib]
    rw [signed,if_pos rfl,shifted_add,split,Int.cast_add]
    convert (multiples k).add_mem four eight using 1
    ring


private theorem row_floor_at {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (one : p*q%8=1) (r k : ℕ) (prec : 3≤k) (b : Bool) :
    let N:=p*q; let e:=bits 4 r; let U:=2^k
    momentRow N k (grid (offset b) 16 r) (mask b) ≡
      (2:ℤ)^(e+2)*(floorSum (offset b) r U p q:ℤ) [ZMOD 2^(e+3)] := by
  let e:=bits 4 r
  let U:=2^k
  let N:=p*q
  have odd : Odd N := Nat.odd_iff.mpr (by dsimp [N]; omega)
  have size : U=4*2^(k-2) := by
    have hk : k=2+(k-2) := by omega
    dsimp only [U]
    conv_lhs => rw [hk,pow_add]
    rfl
  have count : U/4=2^(k-2) := by rw [size,Nat.mul_div_cancel_left _ (by decide)]
  dsimp only
  change momentRow N k _ _ ≡ (2:ℤ)^(e+2)*(floorSum _ r U p q:ℤ) [ZMOD 2^(e+3)]
  rw [momentRow,floorSum,count]
  push_cast
  rw [mul_sum,Int.modEq_iff_dvd,←sum_sub_distrib]
  apply dvd_sum
  intro t ht
  let i:=2*t+1
  have oi : Odd i := ⟨t,rfl⟩
  have hi : i<U := by have cap := mem_range.mp ht; dsimp [i]; omega
  have ev : 2∣U := by rw [size]; exact dvd_mul_of_dvd_left (by decide) _
  let s:=orderedPrefix N U i
  let f:ℤ:=(i*N/U+i*p/U+i*q/U:ℕ)
  let g:ℤ:=gate (offset b) r N i
  have parity : s≡f [ZMOD 2] := prefix_bit pp qp ne odd oi ev hi
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp parity
  have h := (cell one oi r b).mul_right s
  have endcell : (2:ℤ)^(e+2)*g*s ≡ 2^(e+2)*(g*f) [ZMOD 2^(e+3)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨g*z,?_⟩
    rw [show e+3=(e+2)+1 by omega,pow_succ _ (e+2)]
    linear_combination (2:ℤ)^(e+2)*g*hz
  have result := Int.modEq_iff_dvd.mp (h.trans endcell)
  simpa only [s,f,g,N,i,U,Int.natCast_add,Int.natCast_mul] using result

/-- Refining the dyadic row period preserves the leading information at the
precision required by this degree. This allows one period to serve many degrees. -/
theorem native_row_digit_at {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (one : p*q%8=1) (ns : ¬IsSquare (p*q)) (r k : ℕ) (prec : bits 4 r+3≤k) (b : Bool) :
    let a : ℕ := if b then 1 else 9
    let e:=bits 4 r; let N:=p*q
    let F:=values 4 N c4; let G:=values 8 N c8
    shifted (grid a 16 r) (if b then F+G else F-G) 0 -
      (2:ℚ)^(e+2)*(floorSum a r (2^k) p q:ℚ) ∈ multiples (e+3) := by
  let e:=bits 4 r
  have analytical := mask_row one ns (by omega : 3≤k) (grid (offset b) 16 r) b
  have floorEq := row_floor_at pp qp ne one r k (by omega) b
  dsimp only at floorEq
  have fromFloor := of_dvd (Int.modEq_iff_dvd.mp floorEq.symm)
  convert (multiples (e+3)).add_mem (lower prec analytical) fromFloor using 1
  dsimp only [offset,signed,e]
  push_cast
  ring

/-- At arbitrary degree the lowest surviving digit of each native signed
Newton reading is determined by the corresponding floor-sum parity.
The precision parameter here can exceed the 32-bit word model. -/
theorem native_row_digit {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (one : p*q%8=1) (ns : ¬IsSquare (p*q)) (r : ℕ) (b : Bool) :
    let a : ℕ := if b then 1 else 9
    let e:=bits 4 r; let k:=e+3; let N:=p*q
    let F:=values 4 N c4; let G:=values 8 N c8
    shifted (grid a 16 r) (if b then F+G else F-G) 0 -
      (2:ℚ)^(e+2)*(floorSum a r (2^k) p q:ℚ) ∈ multiples k := native_row_digit_at pp qp ne one ns r _ (le_refl _) b

private noncomputable def digitWord (b : Bool) (w : Word) (r : Fin 7) : ℕ :=
  if b then (w.1 r).val else (w.2 r).val

private noncomputable def seed (b : Bool) (w : Word) := if b then seeds 1 w.1 else seeds 9 w.2

private theorem encoded_row {w : Word} {F G : ℕ → ℚ} (hw : Represents w F G)
    (r : Fin 7) (b : Bool) :
    row (offset b) (signed b F G) r - (2:ℚ)^(bits 4 r.val+2)*(digitWord b w r:ℚ)
      ∈ multiples 32 := by
  have near (t : ℕ) (ht : t≤r.val) : signed b F G t - 4*seed b w t ∈ multiples 32 := by
    obtain ⟨f,g⟩ := hw t (ht.trans_lt r.isLt)
    cases b
    · convert (multiples 32).sub_mem f g using 1
      simp only [signed,seed,Bool.false_eq_true,if_false,Pi.sub_apply]
      ring
    · convert (multiples 32).add_mem f g using 1
      simp only [signed,seed,if_true,Pi.add_apply]
      ring
  have h := PrimeFactors.PairedGridEncoding.row_near (Y:=fun t=>4*seed b w t) (offset b) near
  suffices eq : row (offset b) (fun t=>4*seed b w t) r =
      (2:ℚ)^(bits 4 r.val+2)*(digitWord b w r:ℚ) by rwa [eq] at h
  have scalar (a : ℤ) (X : ℕ → ℚ) :
      row a (fun t=>4*X t) r =4*row a X r := by
    simp only [row,shifted,mul_sum]
    apply sum_congr rfl
    intro _ _
    ring
  have lift {k : ℕ} (a : ℤ) (word : Words k) :
      row a (seeds a word) r=(2:ℚ)^(bits 4 r.val)*(word r).val := by
    rw [PrimeFactors.PairedGridEncoding.row_eq,PrimeFactors.PairedGridEncoding.seeds_eq a word r.isLt]
    ring
  rw [scalar,pow_add]
  cases b <;> simp [offset,seed,digitWord,lift] <;> ring

/-- At each of the seven indices, both least significant stored bits are
parities computed from the factor-floor sums. Any word representing these
native readings has the stated bits. -/
theorem word_digits {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (one : p*q%8=1) {w : Word}
    (hw : Represents w (values 4 (p*q) c4) (values 8 (p*q) c8)) (r : Fin 7) :
    let U:=2^(bits 4 r.val+3)
    (w.1 r).val%2 = floorSum 1 r U p q%2 ∧ (w.2 r).val%2 = floorSum 9 r U p q%2 := by
  let N:=p*q
  have sf := (Nat.squarefree_mul ((Nat.coprime_primes pp qp).mpr ne)).mpr ⟨pp.squarefree,qp.squarefree⟩
  have ns : ¬IsSquare N := by
    rintro ⟨a,eq⟩
    have unit := sf a (eq ▸ dvd_refl _)
    have au := Nat.isUnit_iff.mp unit
    have large : 1<N := pp.one_lt.trans_le (Nat.le_mul_of_pos_right p qp.pos)
    simp [au] at eq
    omega
  let e:=bits 4 r.val
  let k:=e+3
  have enough : k≤32 := by
    have bound : ∀ j : Fin 7, bits 4 j.val+3 ≤ 32 := by
      intro j
      simp only [bits,DifferenceLane.factorial_bits]
      fin_cases j <;> norm_num [Nat.digits_of_two_le_of_pos]
    exact bound r
  have each (b : Bool) : digitWord b w r%2=floorSum (offset b) r (2^k) p q%2 := by
    let B:=digitWord b w r
    let D:=floorSum (offset b) r (2^k) p q
    have enc := lower enough (encoded_row hw r b)
    have fromFloor := native_row_digit pp qp ne one ns r b
    have both := (multiples k).sub_mem fromFloor enc
    have member : (((2:ℤ)^(e+2)*((B:ℤ)-D):ℤ):ℚ)∈multiples k := by
      convert both using 1
      dsimp only [row] at *
      push_cast
      cases b <;> simp only [B,D,e,k,N,offset,signed,if_true,Bool.false_eq_true,if_false,
        Nat.cast_ofNat] <;> ring
    have dvd : (2:ℤ)^k ∣ 2^(e+2)*((B:ℤ)-D) := by
      have h := (NegativeEightSquareReading.delta_int (k:=k) (a:=2^(e+2)*((B:ℤ)-D)) (b:=0)).mp
        (by simpa [multiples] using member)
      simpa using h
    obtain ⟨z,hz⟩ := dvd
    rw [show k=(e+2)+1 by rfl,pow_succ _ (e+2),mul_assoc] at hz
    have eq := mul_left_cancel₀ (show (2:ℤ)^(e+2)≠0 by positivity) hz
    have modEq : (D:ℤ)≡(B:ℤ) [ZMOD 2] := Int.modEq_iff_dvd.mpr ⟨z,eq⟩
    exact (Int.natCast_modEq_iff.mp modEq).symm
  exact ⟨each true,each false⟩


end
end PrimeFactors.PrimeProductGridDigits
