import PrimeFactors.TripledDyadicPrefix

/-! # Six ordinary and tripled dyadic prefixes at modulus 256

Among the eligible product classes, exactly four joint product/word
combinations remain ambiguous. Both possible oriented sums on each of those
combinations occur at genuine prime products. -/

namespace PrimeFactors.JointDyadicSumClasses

open JacobiEighthParity TripledDyadicPrefix
open private PrimeFactors.TripledDyadicPrefix.signed PrimeFactors.TripledDyadicPrefix.equal_low
  from PrimeFactors.TripledDyadicPrefix

/-- Least to most significant: 1/8, 1/32, 1/64, 1/128, 3/32, 3/64. -/
def pack (bit : ℕ → ℕ → ℕ) : ℕ :=
  bit 1 8 + 2*bit 1 32 + 4*bit 1 64 + 8*bit 1 128 + 16*bit 3 32 + 32*bit 3 64

/-- Six binary observations of actual inclusive Jacobi sums. -/
noncomputable def measured (N : ℕ) : ℕ := pack fun t d =>
  ((characterSum N (t*N/d) : ZMod 2)).val

/-- Exact finite word used to certify the supplied-reading decoder. -/
def word (p q : ℕ) : ℕ := pack fun t d => raw t d p q

theorem actual_word {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) :
    measured (p*q) = word p q := by
  have slot {t d : ℕ} (proper : t<d) :
      ((characterSum (p*q) (t*(p*q)/d):ZMod 2)).val = raw t d p q := by
    rw [actual pp qp ne proper, ZMod.val_natCast]
    simp only [raw,Nat.mod_mod]
  simp only [measured,word,pack,slot (by decide : 1<8),slot (by decide : 1<32),
    slot (by decide : 1<64),slot (by decide : 1<128),slot (by decide : 3<32),
    slot (by decide : 3<64)]

/-- These four product-remainder/word combinations each support two distinct answers. -/
def ambiguous (n w : ℕ) : Prop := (n%256=49 ∨ n%256=177) ∧ (w=17 ∨ w=25)

noncomputable instance (n w : ℕ) : Decidable (ambiguous n w) := by unfold ambiguous; infer_instance

-- Five bits at offset 5*w encode (s−2)/8. Entries outside the attained words
-- have no decoding guarantee. At the four exceptions we store the smaller answer.
private noncomputable def rows : Fin 32 → ℕ := ![
  0x340003400000000340000005000000000500000000002000000000200000000500000000050000,
  0xf8000000000000000000003e13800004400380000000000000000000000000000383e104400383e1,
  0x9a00280000000028000000068000000006800000000009a002800009a00002000020000000002,
  0x130001300013000034802000000480200800000000000000000000020480030000048003,
  0x1000031c001000f0000f000000000f00000100003000001c00300000000000040000000004,
  0x9800000000980000000000000002600000000000000009800000000d8000dd40505400dd405,
  0x78000000600000000060001e00100000000010000000078060000007806,
  0x17a80000001700000002a000000002a000000a801700000a8017e8000e800700000e8007,
  0x2040000400204000000000080000000008900000000000000000000400000000000000000090008,
  0x38000000003800000000064e900000064e9780000000000000000000000006400000e00640078009,
  0x18200380001820000000000008000000000000003800000200380001800000a000000000a0000a,
  0x1b0001b0001b000000000b000000000b88120480000000048000000000012000000001208800b,
  0x52c000000052c00300030000300003000000000032c000000032c0050000000000000000000000c,
  0xd8000000000000000360000000036000000d800000000d8000000001f4001f4001f4000000d,
  0x180000000018000000e000060000000006002000000001800000000000e,
  0xe80000001fe80000000000000003a0000000000000000e801f00000000002800028000280000000f,
  0x414000140000000014000010d000000000d00000000006000000000600000000d001000000d0010,
  0x78000000000000000000001f1b800000400b80000000000000000000000000000b81f100400b81f1,
  0x28a00080000000008000000028000000002800000000028a000800028a00012000120000000012,
  0x3000030000300013c822000000c82208800000000000000000000220c801300000c8013,
  0x5000073c005000700007000000000700000500007000003c00700000000000140000000014,
  0x180000000018000000000000000060000000000000000180000000058000594150140059415,
  0x38000001600000000160000e00100000000010000000038160000003816,
  0x7280000000700000000a000000000a00000028007000002800768000680170000068017,
  0x6240002400624000000000180000000018100000000000000000000000000000000000000010018,
  0xb800000000b800000000026f900000026f9f80000000000000000000000002400002e002400f8019,
  0x39200180003920000000000048000000000000001800001200180003800001a000000001a0001a,
  0xb0000b0000b000000001b000000001b08320c800000000c8000000000032000000003200801b,
  0x10c000000010c007000b0000b0000b000000000070c000000070c0010000000000000000000001c,
  0x58000000000000000160000000016000000580000000058000000009b4009b4009b4000001d,
  0x580000000058000001e000160020000016000000000005800000000001e,
  0x680000000f680000000000000001a00000000000000006800f0000000000a8000a8000a80000001f]

/-- The row is selected by the low product byte. The supplied word selects one five-bit entry. -/
noncomputable def decode (n w : ℕ) : ℕ :=
  2+8*((rows ⟨(n%256)/8,by have := Nat.mod_lt n (by decide : 0<256); omega⟩ >>> (5*w))%32)

/-- The set of possible sums reported for an attained observation. -/
noncomputable def answers (N w : ℕ) : Finset ℕ :=
  if ambiguous N w then {66,194} else {decode N w}

private theorem table : ∀ (i : Fin 128) (v : Fin 32),
    let p := 2*i.val+1
    let q := p%8+8*v.val
    oriented (p+q) ∈ answers ((p*q)%256) (word p q) := by
  decide +kernel

private theorem word_reduce (p q : ℕ) : word p q = word (p%256) (q%256) := by
  have slot {d : ℕ} (div : d*2∣256) (t : ℕ) : raw t d p q=raw t d (p%256) (q%256) := by
    have term {x y : ℕ} (h : x≡y [MOD 256]) : t*x/d≡t*y/d [MOD 2] := by
      have eq := congrArg (· /d) ((h.of_dvd div).mul_left t : (t*x)%(d*2)=(t*y)%(d*2))
      simpa only [Nat.mod_mul_right_div_self] using eq
    have a := (Nat.mod_modEq p 256).symm
    have b := (Nat.mod_modEq q 256).symm
    exact ((term (a.mul b)).add (term a)).add (term b)
  simp only [word,pack,slot (by decide : 8*2∣256),slot (by decide : 32*2∣256),
    slot (by decide : 64*2∣256),slot (by decide : 128*2∣256)]

private theorem orient_reduce (p q : ℕ) : oriented (p+q) = oriented (p%256+q%256) := by
  have sum := Nat.add_mod p q 256
  have eq := Int.natCast_modEq_iff.mpr (show p+q ≡ p%256+q%256 [MOD 256] from sum)
  unfold oriented PrimeFactors.TripledDyadicPrefix.signed
  rw [show (p+q)%8=(p%256+q%256)%8 by omega]
  split
  · exact congrArg Int.toNat eq
  · exact congrArg Int.toNat eq.neg

/-- Every genuine prime pair attains an answer of the lookup for its public remainder
and six actual prefix bits. Off the four exceptional observations the answer is unique. -/
theorem recover {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q) (one : (p*q)%8=1) :
    oriented (p+q) ∈ answers ((p*q)%256) (measured (p*q)) := by
  let i : Fin 128 := ⟨p%256/2,by have := Nat.mod_lt p (by decide : 0<256); omega⟩
  let v : Fin 32 := ⟨q%256/8,by have := Nat.mod_lt q (by decide : 0<256); omega⟩
  have odd : p%2=1 := by
    have rem := Nat.mul_mod p q 2
    have h := Nat.mod_two_eq_zero_or_one p
    rcases h with h|h <;> simp_all
    omega
  have a : 2*i.val+1=p%256 := by dsimp [i]; omega
  have same := PrimeFactors.TripledDyadicPrefix.equal_low p q one
  have b : (p%256)%8+8*v.val=q%256 := by dsimp [v]; omega
  have check := table i v
  dsimp only at check
  rw [a,b] at check
  rw [orient_reduce,actual_word hp hq ne,word_reduce,Nat.mul_mod]
  exact check

theorem unique {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q) (one : (p*q)%8=1)
    (good : ¬ ambiguous ((p*q)%256) (measured (p*q))) :
    oriented (p+q) = decode ((p*q)%256) (measured (p*q)) := by
  simpa only [answers,if_neg good,Finset.mem_singleton] using recover hp hq ne one

private def witnesses (n w : ℕ) : (ℕ×ℕ) × (ℕ×ℕ) :=
  if n=49 then (if w=17 then ((5,61),(19,43)) else ((3,443),(13,181)))
  else (if w=17 then ((11,179),(5,701)) else ((13,53),(3,59)))

/-- Each exceptional public word occurs with both oriented sums, for distinct actual primes. -/
theorem exceptions (n w : ℕ) (panel : n=49 ∨ n=177) (code : w=17 ∨ w=25) :
    ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ a.Prime ∧ b.Prime ∧ a≠b ∧
      (p*q)%256=n ∧ (a*b)%256=n ∧ measured (p*q)=w ∧ measured (a*b)=w ∧
      oriented (p+q)=66 ∧ oriented (a+b)=194 := by
  generalize vars : witnesses n w = W
  rcases W with ⟨⟨r,t⟩,s,u⟩
  have cert : r.Prime ∧ t.Prime ∧ r≠t ∧ s.Prime ∧ u.Prime ∧ s≠u ∧
      (r*t)%256=n ∧ (s*u)%256=n ∧ word r t=w ∧ word s u=w ∧
      oriented (r+t)=66 ∧ oriented (s+u)=194 := by
    rcases panel with rfl|rfl <;> rcases code with rfl|rfl <;>
      simp [witnesses] at vars <;> obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := vars <;> decide +kernel
  obtain ⟨rp,tp,rt,sp,up,su,more⟩ := cert
  refine ⟨r,t,s,u,rp,tp,rt,sp,up,su,?_⟩
  simpa only [actual_word rp tp rt,actual_word sp up su] using more

/-- A real pair realizing an observation and a proposed oriented answer. -/
def Attains (n w s : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧
    (p*q)%256=n%256 ∧ measured (p*q)=w ∧ oriented (p+q)=s

/-- On every observation attainable by a prime pair, the table gives exactly
the set of attainable signed sums, including both options at each exception. -/
theorem exact_answers {n w s : ℕ} (one : n%8=1) (seen : ∃ t, Attains n w t) :
    Attains n w s ↔ s ∈ answers (n%256) w := by
  constructor
  · rintro ⟨p,q,pp,qp,ne,panel,wordEq,rfl⟩
    have valid := recover pp qp ne (by omega)
    simpa only [panel,wordEq] using valid
  · intro member
    by_cases bad : ambiguous (n%256) w
    · rw [answers,if_pos bad,Finset.mem_insert,Finset.mem_singleton] at member
      obtain ⟨panel,code⟩ := bad
      simp only [Nat.mod_mod] at panel
      obtain ⟨p,q,a,b,pp,qp,pq,ap,bp,ab,pn,an,pw,aw,ps,as⟩ := exceptions (n%256) w panel code
      rcases member with rfl|rfl
      · exact ⟨p,q,pp,qp,pq,pn,pw,ps⟩
      · exact ⟨a,b,ap,bp,ab,an,aw,as⟩
    · obtain ⟨t,p,q,pp,qp,ne,panel,wordEq,ts⟩ := seen
      rw [answers,if_neg bad,Finset.mem_singleton] at member
      refine ⟨p,q,pp,qp,ne,panel,wordEq,?_⟩
      have known := unique pp qp ne (by omega) (by simpa only [panel,wordEq] using bad)
      simpa only [panel,wordEq,←member] using known

end PrimeFactors.JointDyadicSumClasses
