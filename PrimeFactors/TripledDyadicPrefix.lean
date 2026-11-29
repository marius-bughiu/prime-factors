import PrimeFactors.DyadicPrefixSignedSum
import PrimeFactors.FiniteRationalPrefixAmbiguity

/-! # A third dyadic numerator and the signed sum modulo 256

The eighth, sixteenth, and three-thirty-seconds prefix parities determine
the sum oriented to two modulo eight precisely on two of the four eligible
product classes modulo 32. All operands here are finite remainders. -/

namespace PrimeFactors.TripledDyadicPrefix

open JacobiEighthParity

/-- The three floor terms giving a proper prefix parity at numerator `b`. -/
def raw (b m p q : ℕ) : ℕ := (b*(p*q)/m+b*p/m+b*q/m)%2

theorem actual {p q b m : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (proper : b<m) :
    (characterSum (p*q) (b*(p*q)/m):ZMod 2)=(raw b m p q:ℕ) := by
  rw [FiniteRationalPrefixAmbiguity.raw_four_floors pp qp ne, Nat.div_eq_of_lt proper]
  simp [raw,Nat.cast_add,CharTwo.sub_eq_add]

abbrev Triple := ℕ × ℕ × ℕ

def readings (p q : ℕ) : Triple := (raw 1 8 p q,raw 1 16 p q,raw 3 32 p q)

private def signed (s : ℕ) : ℤ := if s%8=2 then s else -(s:ℤ)

def oriented (s : ℕ) : ℕ := (signed s % 256).toNat

def correction (n : ℕ) (t : Triple) : ℕ :=
  if t.1≠n/8%2 then (if t.2.2=n/32%2 then 9 else 1)
  else if t.2.1≠n/16%2 then 4 else 0

/-- The difference between the oriented sum and product at the low six
product bits. The polynomial is twice a square root modulo 256. -/
private def offset (low : ℕ) (t : Triple) : ℤ :=
  let h : ℤ:=((low+16*correction low t)%256)/8
  2+8*h-16*h^2+64*h^3-64*h^4-low

def value (n : ℕ) (t : Triple) : ℕ := (((n:ℤ)+offset (n%64) t)%256).toNat

private theorem table : ∀ (a : Fin 64) (v : Fin 8),
    let b:=a.val%8+8*v.val
    let n:=a.val*b
    n%32=1 ∨ n%32=25 → signed (a.val+b)-(n:ℤ)≡offset (n%64) (readings a.val b) [ZMOD 256] := by
  decide +kernel

private theorem equal_low (p q : ℕ) (one : (p*q)%8=1) : p%8=q%8 := by
  have test : ∀ a b : Fin 8,(a.val*b.val)%8=1 → a.val=b.val := by decide +kernel
  exact test ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩ ((Nat.mul_mod p q 8).symm.trans one)

private theorem raw_reduce {m : ℕ} (div : m*2∣64) (b p q : ℕ) :
    raw b m p q=raw b m (p%64) (q%64) := by
  have term {x y : ℕ} (e : x≡y [MOD 64]) : b*x/m ≡ b*y/m [MOD 2] := by
    have eq:=congrArg (· / m) ((e.of_dvd div).mul_left b : (b*x)%(m*2)=(b*y)%(m*2))
    simpa only [Nat.mod_mul_right_div_self] using eq
  have p':=(Nat.mod_modEq p 64).symm
  have q':=(Nat.mod_modEq q 64).symm
  exact ((term (p'.mul q')).add (term p')).add (term q')

private theorem residual (p q : ℕ) (one : (p*q)%8=1) :
    signed (p+q)-(p*q:ℕ) ≡ signed (p%64+q%64)-((p%64)*(q%64):ℕ) [ZMOD 256] := by
  let a:=p%64
  let b:=q%64
  let e : ℤ:=if (p+q)%8=2 then 1 else -1
  have lo := equal_low p q one
  have odds:=Nat.odd_mul.mp (Nat.odd_iff.mpr (show (p*q)%2=1 by omega))
  have po:=Nat.odd_iff.mp odds.1
  have rem : (a+b)%8=(p+q)%8 := by dsimp [a,b]; omega
  have pe : signed (p+q)=e*(p+q:ℕ) := by simp only [signed,e]; split_ifs <;> simp
  have ae : signed (a+b)=e*(a+b:ℕ) := by simp only [signed,rem,e]; split_ifs <;> simp
  have ep : e≡(a:ℤ) [ZMOD 4] := by
    dsimp [e,a,Int.ModEq]; split_ifs <;> omega
  have eq : e≡(q:ℤ) [ZMOD 4] := by
    dsimp [e,Int.ModEq]; split_ifs <;> omega
  have pa:=Int.natCast_modEq_iff.mpr (Nat.mod_modEq p 64)
  have qb:=Int.natCast_modEq_iff.mpr (Nat.mod_modEq q 64)
  change signed (p+q)-(p*q:ℕ)≡signed (a+b)-(a*b:ℕ) [ZMOD 256]
  rw [pe,ae,Int.modEq_iff_dvd]
  have sum := dvd_add (mul_dvd_mul pa.dvd eq.dvd) (mul_dvd_mul qb.dvd ep.dvd)
  push_cast
  convert sum using 1
  dsimp only [a,b]; ring

/-- The decoder requires the product modulo 256 and just three supplied
parities. Both permitted classes include arbitrary lifts of the factors. -/
theorem recover (p q : ℕ) (good : (p*q)%32=1 ∨ (p*q)%32=25) :
    oriented (p+q)=value ((p*q)%256) (readings p q) := by
  let a : Fin 64 := ⟨p%64,Nat.mod_lt _ (by decide)⟩
  let b:=q%64
  let v : Fin 8 := ⟨b/8,by dsimp [b]; omega⟩
  have one : (p*q)%8=1 := by omega
  have same:=equal_low p q one
  have eq : a.val%8+8*v.val=b := by dsimp [a,b,v]; omega
  have t:=table a v
  dsimp only at t
  rw [eq] at t
  have prod : (p*q)%64=(a.val*b)%64 := Nat.mul_mod ..
  have data : readings p q=readings a.val b := Prod.ext (raw_reduce (by decide) ..)
    (Prod.ext (raw_reduce (by decide) ..) (raw_reduce (by decide) ..))
  have hz:=(residual p q one).trans (t (by omega))
  have prod256:=Int.natCast_modEq_iff.mpr (Nat.mod_modEq (p*q) 256)
  have result:=hz.add prod256.symm
  rw [sub_add_cancel,add_comm (offset _ _),←data,←prod] at result
  change (signed (p+q)%256).toNat=_
  unfold value
  rw [Nat.mod_mod_of_dvd _ (by decide : 64∣256)]
  exact congrArg Int.toNat result

/-- Three public inclusive Jacobi-sum parities, each represented by zero or one. -/
noncomputable def measured (N : ℕ) : Triple :=
  let bit (b m : ℕ) := (characterSum N (b*N/m):ZMod 2).val
  (bit 1 8,bit 1 16,bit 3 32)

/-- The actual three Jacobi-prefix readings and eight product bits determine
the oriented prime sum on the two admitted classes. -/
theorem recover_measured {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (good : (p*q)%32=1 ∨ (p*q)%32=25) :
    oriented (p+q)=value ((p*q)%256) (measured (p*q)) := by
  have bit (b m : ℕ) (proper : b<m) :
      (characterSum (p*q) (b*(p*q)/m):ZMod 2).val=raw b m p q := by
    rw [actual pp qp ne proper,ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0<2))
  rw [recover p q good]
  simp only [measured,readings,bit 1 8 (by decide),bit 1 16 (by decide),bit 3 32 (by decide)]

private def collision (n : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if n%32=9 then (1,n,7,(183*n)%256) else (5,(205*n)%256,11,(163*n)%256)

private theorem table_collision : ∀ n : Fin 256, n.val%32=9 ∨ n.val%32=17 →
    let (a,b,c,d):=collision n.val
    (a*b)%256=n.val ∧ (c*d)%256=n.val ∧ readings a b=readings c d ∧
      (oriented (a+b)+128)%256=oriented (c+d) := by decide +kernel

/-- On every remaining eligible public residue two modular pairs agree on
all three observations while their sums differ by exactly 128. -/
theorem ambiguity (n : ℕ) (bad : n%32=9 ∨ n%32=17) :
    ∃ a b c d : ℕ, (a*b)%256=n%256 ∧ (c*d)%256=n%256 ∧ readings a b=readings c d ∧
      (oriented (a+b)+128)%256=oriented (c+d) := by
  let n' : Fin 256 := ⟨n%256,Nat.mod_lt _ (by decide)⟩
  have h:=table_collision n' (by dsimp [n']; omega)
  rcases e:collision n'.val with ⟨a,b,c,d⟩
  rw [e] at h
  exact ⟨a,b,c,d,h⟩

/-- Complete classification for the finite low-residue model. -/
theorem exact_classes (n : ℕ) (one : n%8=1) :
    (∀ p q a b : ℕ, (p*q)%256=n%256 → (a*b)%256=n%256 → readings p q=readings a b →
      oriented (p+q)=oriented (a+b)) ↔ n%32=1 ∨ n%32=25 := by
  constructor
  · intro all
    by_contra h
    obtain ⟨p,q,a,b,pn,an,rd,out⟩:=ambiguity n (by omega)
    have eq:=all _ _ _ _ pn an rd
    omega
  · intro good p q a b pn an rd
    rw [recover p q (by omega),recover a b (by omega),pn,an,rd]

/-- Small distinct-prime pairs for which only the third supplied bit changes. -/
theorem separating_example : (13*37)%256=(11*67)%256 ∧
    readings 13 37=(1,0,1) ∧ readings 11 67=(1,0,0) ∧
      oriented (13+37)=50 ∧ oriented (11+67)=178 := by decide +kernel

end PrimeFactors.TripledDyadicPrefix
