import PrimeFactors.JointDyadicSumClasses

/-! # All the extra sum information from a ten-site panel fits in one more parity

Start with the six-site word and compare it with the parity through 3N/128.
The three remaining observations in the ten-site panel add no possible-sum
distinctions once these seven readings are supplied. -/

namespace PrimeFactors.SeventhDyadicReading

open JacobiEighthParity TripledDyadicPrefix
open private PrimeFactors.JointDyadicSumClasses.word_reduce PrimeFactors.JointDyadicSumClasses.orient_reduce
  PrimeFactors.JointDyadicSumClasses.witnesses from PrimeFactors.JointDyadicSumClasses
open private PrimeFactors.TripledDyadicPrefix.equal_low from PrimeFactors.TripledDyadicPrefix

/-- The low bit is the new 3/128 query. The others are 1/16, 3/8 and 3/16. -/
def packExtra (f : ℕ → ℕ → ℕ) := f 3 128+2*(f 1 16+2*(f 3 8+2*f 3 16))
def extra (p q : ℕ) := packExtra fun t d=>raw t d p q
noncomputable def measurement (N : ℕ) := packExtra fun t d=>
  ((characterSum N (t*N/d):ZMod 2)).val

theorem observed {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) :
    measurement (p*q)=extra p q := by
  have slot {t d : ℕ} (proper : t<d) :
      ((characterSum (p*q) (t*(p*q)/d):ZMod 2)).val=raw t d p q := by
    rw [actual pp qp ne proper,ZMod.val_natCast]
    simp [raw]
  simp only [measurement,extra,packExtra,slot (by decide : 3<128),slot (by decide : 1<16),
    slot (by decide : 3<8),slot (by decide : 3<16)]

private theorem extra_reduce (p q : ℕ) : extra p q=extra (p%256) (q%256) := by
  have slot {d : ℕ} (div : d*2∣256) (t : ℕ) : raw t d p q=raw t d (p%256) (q%256) := by
    have term {x y : ℕ} (h : x≡y [MOD 256]) : t*x/d≡t*y/d [MOD 2] := by
      have eq:=congrArg (· /d) ((h.of_dvd div).mul_left t : (t*x)%(d*2)=(t*y)%(d*2))
      simpa only [Nat.mod_mul_right_div_self] using eq
    have a:=(Nat.mod_modEq p 256).symm
    have b:=(Nat.mod_modEq q 256).symm
    exact ((term (a.mul b)).add (term a)).add (term b)
  simp only [extra,packExtra,slot (by decide : 128*2∣256),slot (by decide : 16*2∣256),slot (by decide : 8*2∣256)]

/-- The only two seven-reading patterns which keep both old answers. -/
def keeps (w bit : ℕ) : Prop := (w=17 ∧ bit=0) ∨ (w=25 ∧ bit=1)
noncomputable instance (w bit : ℕ) : Decidable (keeps w bit) := by unfold keeps; infer_instance

/-- Failure as a property of the first factor class and the known product. -/
noncomputable def losing (p q : ℕ) : Bool := (p*q)%128==49 &&
    [3,5,11,13,19,21,43,45,51,53,59,61].contains (p%64)

private def Refined (p q : ℕ) : Prop :=
  let n:=(p*q)%256
  let w:=JointDyadicSumClasses.word p q
  let e:=extra p q
  (losing p q=true ↔ JointDyadicSumClasses.ambiguous n w ∧ keeps w (e%2)) ∧
  (JointDyadicSumClasses.ambiguous n w → e/2=2 ∧
    (¬keeps w (e%2) → oriented (p+q)=(if n=49 then 66 else 194)))
private noncomputable instance (p q : ℕ) : Decidable (Refined p q) := by unfold Refined; infer_instance

private theorem table : ∀ (i : Fin 128) (v : Fin 32), Refined (2*i.val+1) ((2*i.val+1)%8+8*v.val) := by
  decide +kernel

private theorem refined (p q : ℕ) (one : (p*q)%8=1) : Refined p q := by
  let i : Fin 128:=⟨p%256/2,by have:=Nat.mod_lt p (by decide : 0<256); omega⟩
  let v : Fin 32:=⟨q%256/8,by have:=Nat.mod_lt q (by decide : 0<256); omega⟩
  have odd:=(Nat.odd_mul.mp (Nat.odd_iff.mpr (by omega : (p*q)%2=1))).1
  have a : 2*i.val+1=p%256 := by dsimp [i]; have:=Nat.odd_iff.mp odd; omega
  have same:=PrimeFactors.TripledDyadicPrefix.equal_low p q one
  have b : p%256%8+8*v.val=q%256 := by dsimp [v]; omega
  have h:=table i v
  rw [a,b] at h
  unfold Refined at h ⊢
  rw [PrimeFactors.JointDyadicSumClasses.word_reduce,extra_reduce,PrimeFactors.JointDyadicSumClasses.orient_reduce,
    Nat.mul_mod p q 256]
  have lf : losing p q=losing (p%256) (q%256) := by
    simp only [losing,Nat.mod_mod_of_dvd _ (by decide : 64∣256)]
    have eq:=Nat.mul_mod p q 256
    rw [show (p*q)%128=(p%256*(q%256))%128 by omega]
  rw [lf]; exact h

/-- Compare all ten actual readings, or just the first seven, on attainable
observations. The three unused bits are forced on every ambiguous old word. -/
theorem refine_measured {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (one : (p*q)%8=1) :
    let n:=(p*q)%256
    let w:=JointDyadicSumClasses.measured (p*q)
    let e:=measurement (p*q)
    (losing p q=true ↔ JointDyadicSumClasses.ambiguous n w ∧ keeps w (e%2)) ∧
    (JointDyadicSumClasses.ambiguous n w → e/2=2 ∧
      (¬keeps w (e%2) → oriented (p+q)=(if n=49 then 66 else 194))) := by
  dsimp only
  rw [JointDyadicSumClasses.actual_word pp qp ne,observed pp qp ne]
  exact refined p q one

/-- Each surviving ambiguity is realized for both answers at exactly the
same complete set of ten readings. -/
theorem exceptions (n w : ℕ) (panel : n=49 ∨ n=177) (code : w=17 ∨ w=25) :
    ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ a.Prime ∧ b.Prime ∧ a≠b ∧
      (p*q)%256=n ∧ (a*b)%256=n ∧ JointDyadicSumClasses.measured (p*q)=w ∧
      JointDyadicSumClasses.measured (a*b)=w ∧ measurement (p*q)=(if w=17 then 4 else 5) ∧
      measurement (a*b)=(if w=17 then 4 else 5) ∧ oriented (p+q)=66 ∧ oriented (a+b)=194 := by
  generalize vars : PrimeFactors.JointDyadicSumClasses.witnesses n w=W
  rcases W with ⟨⟨r,t⟩,s,u⟩
  have cert : r.Prime ∧ t.Prime ∧ r≠t ∧ s.Prime ∧ u.Prime ∧ s≠u ∧ (r*t)%256=n ∧ (s*u)%256=n ∧
      JointDyadicSumClasses.word r t=w ∧ JointDyadicSumClasses.word s u=w ∧
      extra r t=(if w=17 then 4 else 5) ∧ extra s u=(if w=17 then 4 else 5) ∧
      oriented (r+t)=66 ∧ oriented (s+u)=194 := by
    rcases panel with rfl|rfl <;> rcases code with rfl|rfl <;>
      simp [PrimeFactors.JointDyadicSumClasses.witnesses] at vars <;> obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩:=vars <;> decide +kernel
  obtain ⟨rp,tp,rt,sp,up,su,more⟩:=cert
  refine ⟨r,t,s,u,rp,tp,rt,sp,up,su,?_⟩
  simpa only [JointDyadicSumClasses.actual_word rp tp rt,JointDyadicSumClasses.actual_word sp up su,
    observed rp tp rt,observed sp up su] using more

end PrimeFactors.SeventhDyadicReading
