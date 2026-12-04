import PrimeFactors.PascalPrefixMoments

/-! A necessary and sufficient condition, independent of the row parameter,
for every weighted polynomial prefix to collapse modulo that parameter. -/
namespace PrimeFactors.PascalWeightCriterion

open Finset Polynomial PascalHarmonicLifts
open scoped Polynomial

noncomputable def mass (w : ℕ → ℤ) (L : ℕ) := ∑ k ∈ range L, w k

noncomputable def discrepancy (w : ℕ → ℤ) (G : ℤ[X]) (N L : ℕ) :=
  (∑ k ∈ range L, w k*G.eval (signed N k))-mass w L*G.eval (signed N L)

private theorem next (w : ℕ → ℤ) (G : ℤ[X]) (N k : ℕ) :
    discrepancy w G N (k+1)=discrepancy w G N k+
      mass w (k+1)*(G.eval (signed N k)-G.eval (signed N (k+1))) := by
  simp only [discrepancy,mass,sum_range_succ]
  ring

/-- The divisibility of each prefix mass by its length, after scaling, is sufficient. -/
theorem sufficient (w : ℕ → ℤ) (t : ℤ) (G : ℤ[X]) {N : ℕ} (pos : 0<N) (L : ℕ)
    (condition : ∀ k<L, ((k+1:ℕ):ℤ) ∣ t*mass w (k+1)) :
    (N:ℤ) ∣ t*discrepancy w G N L := by
  induction L with
  | zero => simp [discrepancy,mass]
  | succ k ih =>
    rw [next,mul_add]
    apply dvd_add (ih (fun i hi=>condition i (by omega)))
    obtain ⟨a,ha⟩:=condition k (by omega)
    obtain ⟨b,hb⟩:=Polynomial.sub_dvd_eval_sub (signed N k) (signed N (k+1)) G
    have row:=recurrence pos k
    refine ⟨a*b*signed N k,?_⟩
    rw [←mul_assoc,ha,hb]
    linear_combination -(a*b)*row

/-- An artificial row that forces a unit in the test modulus m. Each j
through m divides m!, so every signed coefficient before m is 1 modulo m. -/
private theorem artificial_unit (m : ℕ) (pos : 0<m) (k : ℕ) (small : k<m) :
    (signed (m*m.factorial) k : ZMod m)=1 := by
  induction k with
  | zero => simp [signed]
  | succ i ih =>
    have step:=recurrence (Nat.mul_pos pos (Nat.factorial_pos m)) i
    obtain ⟨a,ha⟩:=Nat.dvd_factorial (Nat.succ_pos i) (show i+1≤m by omega)
    have scalar : signed (m*m.factorial) (i+1)-signed (m*m.factorial) i =
        -(m:ℤ)*(a:ℤ)*signed (m*m.factorial) i := by
      apply mul_left_cancel₀ (show ((i+1:ℕ):ℤ)≠0 by positivity)
      rw [Nat.cast_mul,ha,Nat.cast_mul] at step
      simpa only [ha] using (by linear_combination step :
        ((i+1:ℕ):ℤ)*(signed (m*((i+1)*a)) (i+1)-signed (m*((i+1)*a)) i)=
        ((i+1:ℕ):ℤ)*(-(m:ℤ)*(a:ℤ)*signed (m*((i+1)*a)) i))
    have modded := congrArg (Int.castRingHom (ZMod m)) scalar
    simpa only [map_sub,map_mul,map_neg,Int.coe_castRingHom,Int.cast_natCast,
      ZMod.natCast_self,neg_zero,zero_mul,sub_eq_zero,ih (by omega)] using modded

/-- The linear observation on one constructed row per length forces the same
condition. This is a converse for universal identities, independent of any
hypothesis about the prime factors of a particular row parameter. -/
theorem necessary_at (w : ℕ → ℤ) (t : ℤ) (k : ℕ)
    (all : ∀ (N : ℕ), 0<N → ∀ L≤k+1, (N:ℤ) ∣ t*discrepancy w X N L) :
    ((k+1:ℕ):ℤ) ∣ t*mass w (k+1) := by
  let m:=k+1
  let n:=m*m.factorial
  have mp : 0<m := Nat.succ_pos k
  have fp:=Nat.factorial_pos m
  have np : 0<n := Nat.mul_pos mp fp
  have cur:=all n np k (by omega)
  have after:=all n np (k+1) le_rfl
  rw [next,mul_add] at after
  have diff:=(dvd_add_right cur).mp after
  simp only [eval_X] at diff
  have step:=recurrence np k
  have edge : signed n k-signed n (k+1)=(m.factorial:ℤ)*signed n k := by
    apply mul_left_cancel₀ (show (m:ℤ)≠0 by exact_mod_cast mp.ne')
    change (m:ℤ)*(signed n (k+1)-signed n k)=-(n:ℤ)*signed n k at step
    change (m:ℤ)*(signed n (k+1)-signed n k)=-((m*m.factorial:ℕ):ℤ)*signed n k at step
    rw [Nat.cast_mul] at step
    linear_combination -step
  rw [edge] at diff
  obtain ⟨b,hb⟩:=diff
  change _=((m*m.factorial:ℕ):ℤ)*b at hb
  rw [Nat.cast_mul] at hb
  have cancel : t*mass w (k+1)*signed n k=(m:ℤ)*b := by
    apply mul_left_cancel₀ (show (m.factorial:ℤ)≠0 by exact_mod_cast fp.ne')
    linear_combination hb
  have eq:=congrArg (Int.castRingHom (ZMod m)) cancel
  have unit := artificial_unit m mp k (Nat.lt_succ_self k)
  change ((signed n k:ℤ):ZMod m)=1 at unit
  simp only [map_mul,Int.coe_castRingHom,Int.cast_natCast,ZMod.natCast_self,zero_mul,
    unit,mul_one] at eq
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  simpa only [Int.cast_mul] using eq

theorem universal (w : ℕ → ℤ) (t : ℤ) :
    (∀ (N : ℕ), 0<N → ∀ (G : ℤ[X]) L, (N:ℤ) ∣ t*discrepancy w G N L) ↔
      ∀ k, ((k+1:ℕ):ℤ) ∣ t*mass w (k+1) :=
  ⟨fun h k=>necessary_at w t k (fun N pos L _=>h N pos X L),
   fun h _N pos G L=>sufficient w t G pos L (fun k _=>h k)⟩

/-- The same criterion is exact when only prefixes through B are available. -/
theorem finite (w : ℕ → ℤ) (t : ℤ) (B : ℕ) :
    (∀ (N : ℕ), 0<N → ∀ (G : ℤ[X]), ∀ L≤B, (N:ℤ) ∣ t*discrepancy w G N L) ↔
      ∀ k<B, ((k+1:ℕ):ℤ) ∣ t*mass w (k+1) :=
  ⟨fun h k hk=>necessary_at w t k (fun N pos L hl=>h N pos X L (by omega)),
   fun h _N pos G L hl=>sufficient w t G pos L (fun k hk=>h k (by omega))⟩

private theorem hockey (j L : ℕ) : mass (fun k : ℕ=>(k.choose j:ℤ)) L=(L.choose (j+1):ℤ) := by
  induction L with
  | zero => simp [mass]
  | succ L ih =>
    simp only [mass,sum_range_succ,Nat.choose_succ_succ,Nat.cast_add] at ih ⊢
    rw [ih,add_comm]

/-- Every part of the denominator j+1 is necessary in the universal
binomial-weight identity, including repeated prime factors. -/
theorem binomial_multiplier (j : ℕ) (t : ℤ) :
    (∀ (N : ℕ), 0<N → ∀ (G : ℤ[X]) L, (N:ℤ) ∣ t*PascalPrefixMoments.error G N j L) ↔
      ((j+1:ℕ):ℤ) ∣ t := by
  constructor
  · intro h
    let w (k : ℕ) : ℤ := k.choose j
    have force := necessary_at w t j (fun N pos L _=>by
      simpa only [discrepancy,w,hockey,PascalPrefixMoments.error] using h N pos X L)
    simpa only [w,hockey,Nat.choose_self,Nat.cast_one,mul_one] using force
  · rintro ⟨a,rfl⟩ N pos G L
    obtain ⟨b,hb⟩:=PascalPrefixMoments.annihilates G pos j L
    exact ⟨a*b,by linear_combination a*hb⟩

private theorem initial {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p≤q) (small : k<p) :
    (signed (p*q) k : ZMod (p*q))=1 := by
  have units (i : ℕ) (_ : 0 ≤ i) (hi : i<k) : (i+1).Coprime (p*q) :=
    Nat.coprime_mul_iff_right.mpr ⟨(hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm,
      (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm⟩
  have diff := (PascalHarmonicLifts.interval (Nat.mul_pos hp.pos hq.pos) (Nat.zero_le k) units).1
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr diff
  simpa only [Int.cast_sub,signed,pow_zero,Nat.choose_zero_right,Nat.cast_one,one_mul,
    Int.cast_one,sub_eq_zero] using eq

/-- At the first prime index the discrepancy records the total weight times
the other factor. Locating this index directly already uses the first prime. -/
theorem first_prime (w : ℕ → ℤ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p≤q) :
    (discrepancy w X (p*q) p : ZMod (p*q))=(mass w p:ZMod (p*q))*q := by
  have before:=initial hp hq ord (Nat.sub_lt hp.pos Nat.one_pos)
  have changeAt:=PascalPrefixMoments.boundary hp hq ord
  have edge:=PascalPrefixMoments.edge (p*q) (p-1)
  rw [Nat.sub_add_cancel hp.one_lt.le] at edge
  rw [edge,Int.cast_sub,before] at changeAt
  have sum : (∑ k ∈ range p, (w k:ZMod (p*q))*(signed (p*q) k:ZMod (p*q)))=
      (mass w p:ZMod (p*q)) := by
    rw [mass,Int.cast_sum]
    exact sum_congr rfl fun k hk=>by rw [initial hp hq ord (mem_range.mp hk),mul_one]
  simp only [discrepancy,eval_X,Int.cast_sub,Int.cast_sum,Int.cast_mul,sum]
  linear_combination (mass w p:ZMod (p*q))*changeAt

end PrimeFactors.PascalWeightCriterion
