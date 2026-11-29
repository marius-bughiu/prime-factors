import PrimeFactors.DivisorPrefixModThree
import PrimeFactors.OrderDivisorSumBits

/-! Product-dependent moduli for the two proper-divisor prefix readings.
A free ternary class or a ternary lift supplies a factor of three in all cases.
A known extra dyadic digit reduces the required readout again on some products. -/

namespace PrimeFactors.AdaptivePrefixModulus

open ModularDivisorPrefix

/-- A tighter rational upper bound for the excess of the factor sum above twice
the integer square root, under the common bit-width promise. -/
theorem window {L p q : ℕ} (bottom : L≤p) (ord : p≤q) (top : q<2*L) :
    2*(p*q).sqrt ≤ p+q ∧ 64*(p+q)<128*((p*q).sqrt+1)+11*L := by
  refine ⟨(ModularDivisorPrefix.window bottom ord top).1,?_⟩
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le ord
  let H := (p*(p+g)).sqrt
  have gL : g<L := by omega
  have gp : g≤p := by omega
  have gg := Nat.mul_le_mul_right g gp
  have us := Nat.lt_succ_sqrt (p*(p+g))
  change _ < (H+1)*(H+1) at us
  have near : 128*p+53*g < 128*(H+1) := by
    by_contra! bad
    have square := Nat.mul_self_le_mul_self bad
    nlinarith only [square,us,gg,Nat.zero_le (p*g)]
  change 64*(p+(p+g))<128*(H+1)+11*L
  omega

def stride (N : ℕ) := if N%4=3 then 8 else 4

/-- Choose a known dyadic and ternary test on proposed sums. -/
def gate (N s : ℕ) : Bool :=
  (s % stride N == (N+1) % stride N) &&
    (if N%3=1 then ((s%3==2) && (s%9==(N+1)%9)) ||
                    ((s%3==1) && ((s+(N+1))%9==0))
     else s%3==0)

private theorem gate_spec (N s : ℕ) : gate N s=true ↔
    s % stride N = (N+1) % stride N ∧
    (if N%3=1 then (s%3=2 ∧ s%9=(N+1)%9) ∨ (s%3=1 ∧ (s+(N+1))%9=0)
     else s%3=0) := by
  by_cases t : N%3=1 <;> simp [gate,t]

/-- On the ternary equal-factor branch, the odd modulus contains 3 exactly
once. Otherwise the modulus is coprime to 3 and the product supplies that class. -/
def modulusAt (bits N : ℕ) : ℕ :=
  if N%4=3 then (if N%3=1 then 2^(bits-1)-1 else 2^(bits-1)-3)
  else (if N%3=1 then 2^bits-5 else 2^bits-1)

def modulusFor := modulusAt 1017

theorem modulus_size (N : ℕ) :
    let m := modulusFor N
    0<m ∧ m<2^1017 ∧ (N%4=3 → m<2^1016) ∧
    11*2^1023+128 ≤ 64*(stride N*(3*m)) := by
  by_cases d : N%4=3 <;> by_cases t : N%3=1 <;>
    simp only [modulusFor,modulusAt,stride,d,t,if_true,if_false,not_false_eq_true,IsEmpty.forall_iff,true_implies]
    <;> decide +kernel

private theorem gate_actual {p q : ℕ} (podd : Odd p) (qodd : Odd q)
    (pu : p%3≠0) (qu : q%3≠0) : gate (p*q) (p+q)=true := by
  have dy : Nat.ModEq (stride (p*q)) (p+q) (p*q+1) := by
    unfold stride
    split
    · rename_i d; exact OrderDivisorSumBits.sum_of_three_mod_four podd qodd d
    · exact SumIntervalExclusion.sum_congruence (Nat.odd_iff.mp (podd.mul qodd))
  have table : ∀ a b : Fin 9, a.val%3≠0 → b.val%3≠0 →
      (if (a.val*b.val)%3=1 then
        ((a.val+b.val)%3=2 ∧ (a.val+b.val)%9=(a.val*b.val+1)%9) ∨
        ((a.val+b.val)%3=1 ∧ ((a.val+b.val)+(a.val*b.val+1))%9=0)
      else (a.val+b.val)%3=0) := by decide +kernel
  let a : Fin 9 := ⟨p%9,Nat.mod_lt _ (by decide)⟩
  let b : Fin 9 := ⟨q%9,Nat.mod_lt _ (by decide)⟩
  have pp : p ≡ a.val [MOD 9] := (Nat.mod_modEq ..).symm
  have qq : q ≡ b.val [MOD 9] := (Nat.mod_modEq ..).symm
  have s9 := pp.add qq
  have n9 := (pp.mul qq).add_right 1
  have b9 := s9.add n9
  have n3 := (pp.mul qq).of_dvd (by decide : 3∣9)
  have s3 := s9.of_dvd (by decide : 3∣9)
  have p3 := pp.of_dvd (by decide : 3∣9)
  have q3 := qq.of_dvd (by decide : 3∣9)
  simp only [Nat.ModEq] at *
  simp only [gate_spec]
  rw [s3,s9,n9,b9,n3]
  exact ⟨dy,table a b (p3 ▸ pu) (q3 ▸ qu)⟩

/-- Equal readings and two accepted public tests force the larger congruence. -/
theorem separate {N s v : ℕ} (ss : Nat.ModEq (modulusFor N) s v)
    (sp : gate N s=true) (vp : gate N v=true) :
    Nat.ModEq (stride N*(3*modulusFor N)) s v := by
  simp only [gate_spec] at sp vp
  have dy : Nat.ModEq (stride N) s v := sp.1.trans vp.1.symm
  have cop : (stride N).Coprime (3*modulusFor N) := by
    by_cases d : N%4=3 <;> by_cases t : N%3=1 <;> simp only [stride,modulusFor,modulusAt,d,t,if_true,if_false] <;> decide +kernel
  apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
  refine ⟨dy,?_⟩
  by_cases t : N%3=1
  · have numeric : 3∣modulusFor N ∧ Nat.Coprime 9 (modulusFor N/3) ∧
        9*(modulusFor N/3)=3*modulusFor N ∧ modulusFor N/3∣modulusFor N := by
      by_cases d : N%4=3 <;> simp only [modulusFor,modulusAt,d,t,if_true,if_false] <;> decide +kernel
    have third := ss.of_dvd numeric.1
    have h := sp.2
    have k := vp.2
    simp only [t,if_true] at h k
    have nine : s%9=v%9 := by
      change s%3=v%3 at third
      rcases h with h|h <;> rcases k with k|k <;> omega
    rw [←numeric.2.2.1]
    exact (Nat.modEq_and_modEq_iff_modEq_mul numeric.2.1).mp ⟨nine,ss.of_dvd numeric.2.2.2⟩
  · have tc : Nat.Coprime 3 (modulusFor N) := by
      by_cases d : N%4=3 <;> simp only [modulusFor,modulusAt,d,t,if_true,if_false] <;> decide +kernel
    have sr := sp.2
    have vr := vp.2
    simp only [t,if_false] at sr vr
    exact (Nat.modEq_and_modEq_iff_modEq_mul tc).mp ⟨sr.trans vr.symm,ss⟩

/-- Inspect the bounded candidates, starting with the largest index. -/
def scan (N m first : ℕ) : ℕ → Option ℕ
  | 0 => none
  | k+1 => if gate N (first+m*k) then some (first+m*k) else scan N m first k

private theorem scan_sound {N m first x : ℕ} (n : ℕ) (eq : scan N m first n=some x) :
    ∃ k<n, first+m*k=x ∧ gate N x=true := by
  induction n with
  | zero => simp [scan] at eq
  | succ n ih =>
    simp only [scan] at eq
    split at eq
    · rename_i good
      have same := Option.some.inj eq
      exact ⟨n,Nat.lt_succ_self n,same,same ▸ good⟩
    · obtain ⟨k,h,e,g⟩ := ih eq
      exact ⟨k,h.trans (Nat.lt_succ_self _),e,g⟩

private theorem scan_hit {N m first j : ℕ} (n : ℕ) (inside : j<n)
    (hit : gate N (first+m*j)=true) : ∃ x, scan N m first n=some x := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [scan]
    split
    · exact ⟨_,rfl⟩
    · rename_i no
      apply ih
      by_contra! bad
      have eq : j=n := by omega
      exact no (eq ▸ hit)

/-- Scan at most 24 candidates above the public square-root anchor. -/
def decodeUsing (N m upper lower : ℕ) : Option ℕ :=
  let B := 2*N.sqrt
  let r := difference m upper (lower+B)
  scan N m (B+r) (3*stride N)

def decode (N upper lower : ℕ) := decodeUsing N (modulusFor N) upper lower

private theorem select {N m B S r count : ℕ}
    (mp : 0<m) (low : B≤S) (high : S<B+count*m)
    (rem : (S-B)%m=r) (good : gate N S=true)
    (unique : ∀ a b, Nat.ModEq m a b → gate N a=true → gate N b=true → Nat.ModEq (count*m) a b) :
    scan N m (B+r) count=some S := by
  let j := (S-B)/m
  have rlt : r<m := rem ▸ Nat.mod_lt _ mp
  have decomp := Nat.mod_add_div (S-B) m
  rw [rem] at decomp
  have hj : j<count := (Nat.div_lt_iff_lt_mul mp).mpr (by omega)
  have hs : B+r+m*j=S := by dsimp [j]; omega
  obtain ⟨x,found⟩ := scan_hit count hj (hs ▸ good)
  obtain ⟨k,hk,hv,hit⟩ := scan_sound count found
  have cong (k : ℕ) : Nat.ModEq m (B+r+m*k) (B+r) := by simp [Nat.ModEq]
  have localEq := (cong k).trans (cong j).symm
  rw [hv,hs] at localEq
  have same := unique x S localEq hit good
  have fits (i : ℕ) (below : i<count) : r+m*i<count*m := by
    have upper := Nat.mul_le_mul_left m (show i+1≤count by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm m count] at upper
    omega
  rw [←hv,←hs,Nat.add_assoc,Nat.add_assoc] at same
  have matched := (Nat.ModEq.add_left_cancel' B same).eq_of_lt_of_lt (fits k hk) (fits j hj)
  exact (show x=S by omega) ▸ found

/-- Exact sum recovery for every product of two distinct 1,024-bit primes.
The published readings require at most 1017 bits, or 1016 when N≡3 mod 4. -/
theorem full_size {p q upper lower : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p<q)
    (bottom : 2^1023≤p) (top : q<2^1024)
    (hu : Nat.ModEq (modulusFor (p*q)) upper (prefixValue (p*q)))
    (hl : Nat.ModEq (modulusFor (p*q)) lower (prefixValue (p*q-1))) :
    decode (p*q) upper lower=some (p+q) := by
  let N := p*q
  let B := 2*N.sqrt
  let m := modulusFor N
  have spec := modulus_size N
  obtain ⟨low,near⟩ := window bottom ord.le (top.trans_le (by decide +kernel : 2^1024≤2*2^1023))
  change B≤p+q at low
  change 64*(p+q)<128*(N.sqrt+1)+11*2^1023 at near
  let count := 3*stride N
  have same : count*m=stride N*(3*m) := by dsimp [count]; ring
  have hi : p+q<B+count*m := by
    rw [same]
    dsimp [B]
    have width := spec.2.2.2
    change 11*2^1023+128 ≤ 64*(stride N*(3*m)) at width
    omega
  have eq : B+(p+q-B)=p+q := Nat.add_sub_of_le low
  have read : Nat.ModEq m upper ((lower+B)+(p+q-B)) := by
    rw [Nat.add_assoc,eq]
    rw [jump hp hq ord] at hu
    exact hu.trans (hl.symm.add_right _)
  have r := difference_correct spec.1 read
  have canon : difference m upper (lower+B)<m := Nat.mod_lt _ spec.1
  change (p+q-B)%m=(difference m upper (lower+B))%m at r
  rw [Nat.mod_eq_of_lt canon] at r
  have large (v : ℕ) (h : 2^1023≤v) : 3<v :=
    (by decide +kernel : 3<2^1023).trans_le h
  have units (v : ℕ) (prime : v.Prime) (size : 2^1023≤v) : Odd v ∧ v%3≠0 := by
    have three := large v size
    refine ⟨prime.odd_of_ne_two (by omega),?_⟩
    intro zero
    exact three.ne ((prime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero zero)).resolve_left (by decide))
  obtain ⟨po,pu⟩ := units p hp bottom
  obtain ⟨qo,qu⟩ := units q hq (bottom.trans ord.le)
  apply select spec.1 low hi r (gate_actual po qo pu qu)
  intro a b congr ga gb
  rw [same]
  exact separate congr ga gb

/-- The final quadratic reconstruction uses the same public input and readings. -/
def factors (N upper lower : ℕ) : Option (ℕ × ℕ) :=
  (decode N upper lower).map (fun s => recoverFromSigma N (N+1+s))

theorem recover_factors {p q upper lower : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p<q)
    (bottom : 2^1023≤p) (top : q<2^1024)
    (hu : Nat.ModEq (modulusFor (p*q)) upper (prefixValue (p*q)))
    (hl : Nat.ModEq (modulusFor (p*q)) lower (prefixValue (p*q-1))) :
    factors (p*q) upper lower=some (p,q) := by
  rw [factors,full_size hp hq ord bottom top hu hl]
  change some (recoverFromSigma (p*q) (p*q+1+(p+q)))=some (p,q)
  have sig := sigma_semiprime hp hq ord.ne
  rw [show p*q+1+(p+q)=ArithmeticFunction.sigma 1 (p*q) by omega]
  exact congrArg some (recoverFromSigma_correct hp hq ord)

/-- Four synthetic controls use the same choice rule at nine-bit scale.
Their actual prefix residues are independently replayed by the registered census. -/
theorem decoder_controls :
    decodeUsing 2332810189 (modulusAt 9 2332810189) 374 484 = some 97234 ∧
    decodeUsing 3612592637 (modulusAt 9 3612592637) 118 72 = some 120642 ∧
    decodeUsing 3380437747 (modulusAt 9 3380437747) 212 199 = some 116548 ∧
    decodeUsing 3981917279 (modulusAt 9 3981917279) 13 20 = some 126240 := by
  have h0 : Nat.sqrt 2332810189 = 48299 := (Nat.eq_sqrt.mpr (by decide +kernel)).symm
  have h1 : Nat.sqrt 3612592637 = 60104 := (Nat.eq_sqrt.mpr (by decide +kernel)).symm
  have h2 : Nat.sqrt 3380437747 = 58141 := (Nat.eq_sqrt.mpr (by decide +kernel)).symm
  have h3 : Nat.sqrt 3981917279 = 63102 := (Nat.eq_sqrt.mpr (by decide +kernel)).symm
  simp only [decodeUsing,h0,h1,h2,h3]
  decide +kernel

end PrimeFactors.AdaptivePrefixModulus
