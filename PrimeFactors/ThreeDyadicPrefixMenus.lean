import PrimeFactors.NinthPrefixRefinement

/-! # Reading five signed-sum bits below one ninth on two fixed grids

All input products are one modulo eight and prime to three. Four readings
at width 96, or seven readings at width 384, suffice. Each finite table is
checked on the entire residue domain in the kernel. -/

namespace PrimeFactors.ThreeDyadicPrefixMenus

open JacobiEighthParity NinthPrefixRefinement

def denominator (fine : Bool) : ℕ := if fine then 384 else 96

def sites (fine : Bool) : List ℕ :=
  if fine then [4,8,15,17,20,24,35] else [2,3,6,9]

private def pack (f : ℕ → ℕ) (js : List ℕ) := js.foldr (fun j w => f j+2*w) 0

private theorem pack_congr {f g : ℕ → ℕ} (js : List ℕ) (same : ∀ j∈js,f j=g j) :
    pack f js=pack g js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change f j+2*pack f js=g j+2*pack g js
    rw [same j (by simp),ih (fun t ht=>same t (List.mem_cons_of_mem j ht))]

private def word (fine : Bool) (p q : ℕ) := pack (raw (denominator fine) p q) (sites fine)

/-- Pack the parities of actual Jacobi sums at the indicated proper fractions. -/
noncomputable def measured (fine : Bool) (N : ℕ) := pack
  (fun j => ((characterSum N (j*N/denominator fine):ZMod 2)).val) (sites fine)

private def masks (fine : Bool) : List ℕ := if fine then [
    0x40562000000000044112044, 0x0, 0x8088000002120000008000000023,
    0x2021000000000000200101, 0x0, 0x44004400000004444000000000000404,
    0x8800440000001020800004000000103, 0x0, 0xaea4000000000000a2460000,
    0x110000004008080001011144400080, 0x0, 0x100000110000000011001111,
    0x10440600000000001056020, 0x0, 0x8088000032000000800000002101,
    0x21310000000002200211, 0x0, 0x4000000040404440400400004044,
    0x80804040000001100800004000000223, 0x0, 0xaa26000000000000a8460000,
    0x11001110040408080110010004000880, 0x0, 0x11101110000000000001111,
    0x454002220000000010100244, 0x0, 0x8088000032300000808800000001,
    0x22002110000000000200131, 0x0, 0x4040400000044000400000400004400,
    0x800040000002208080444000000131, 0x0, 0x6824000000000000228a0000,
    0x10000010004080800110001144008000, 0x0, 0x101011010000000000100111,
    0x51144400000000004402620, 0x0, 0x88000002000000008800000303,
    0x20002120000000002201131, 0x0, 0x4040040000000000044040400004444,
    0x8800040000022108080440000002031, 0x0, 0xa4a00000000000060620000,
    0x101044000880101010000400808, 0x0, 0x100011110000000001101111] else [
    0x30c, 0x0, 0x2081,
    0x101, 0x0, 0x882,
    0x2081, 0x0, 0x30c,
    0x842, 0x0, 0x101]

/-- A row for each public product residue and one bit per attained packed word. -/
noncomputable def decode (fine : Bool) (panel observation : ℕ) : ℕ :=
  (panel+1)%16+16*(((masks fine).getD (panel/8) 0 >>> observation)%2)

private def Table (fine : Bool) : Prop :=
  ∀ (i : Fin (denominator fine/2)) (v : Fin (denominator fine/8)),
    let p:=2*i.val+1
    let q:=p%8+8*v.val
    p*q%3≠0 → oriented (p+q)=decode fine (p*q%denominator fine) (word fine p q)
private noncomputable instance (fine : Bool) : Decidable (Table fine) := by unfold Table; infer_instance

private theorem tables (fine : Bool) : Table fine := by cases fine <;> decide +kernel

/-- The low product residue and the supplied readings give the signed sum modulo 32. -/
theorem recover (fine : Bool) {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (one : (p*q)%8=1) (unit3 : (p*q)%3≠0) :
    oriented (p+q)=decode fine ((p*q)%denominator fine) (measured fine (p*q)) := by
  let H:=denominator fine
  have bounds : H=96 ∨ H=384 := by cases fine <;> simp [H,denominator]
  have hp : 0<H := by omega
  have dm : 32∣H := by rcases bounds with e|e <;> rw [e] <;> decide
  have dt : 3∣H := by rcases bounds with e|e <;> rw [e] <;> decide
  obtain ⟨po,qo⟩:=Nat.odd_mul.mp (Nat.odd_iff.mpr (show (p*q)%2=1 by omega))
  have eight : 8∣H := (by decide : 8∣32).trans dm
  have two : 2∣H := (by decide : 2∣32).trans dm
  have pl := Nat.mod_lt p hp
  have ql := Nat.mod_lt q hp
  let i : Fin (H/2) := ⟨p%H/2,by rcases bounds with e|e <;> omega⟩
  let v : Fin (H/8) := ⟨q%H/8,by rcases bounds with e|e <;> omega⟩
  have op := (Nat.mod_mod_of_dvd p two).trans (Nat.odd_iff.mp po)
  have l : 2*i.val+1=p%H := by dsimp [i]; omega
  have r : (p%H)%8+8*v.val=q%H := by
    have ee : p%8=q%8 := by
      have test : ∀ a b : Fin 8, (a.val*b.val)%8=1 → a.val=b.val := by decide +kernel
      exact test ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩ ((Nat.mul_mod ..).symm.trans one)
    rw [Nat.mod_mod_of_dvd _ eight,ee,←Nat.mod_mod_of_dvd q eight]
    dsimp [v]; omega
  have prod := ((Nat.mod_modEq p H).mul (Nat.mod_modEq q H))
  have good := tables fine i v
  dsimp only at good
  rw [l,r] at good
  have mod3 : (p%H*(q%H))%3=(p*q)%3 := prod.of_dvd dt
  have cert := good (by rwa [mod3])
  have ori := ((Nat.mod_modEq p H).add (Nat.mod_modEq q H)).of_dvd dm
  have ori8 := ori.of_dvd (by decide : 8∣32)
  change (p%H+q%H)%8=(p+q)%8 at ori8
  change (p%H+q%H)%32=(p+q)%32 at ori
  have m : measured fine (p*q)=word fine (p%H) (q%H) := by
    apply pack_congr
    intro j hj
    have limit : j<denominator fine := by
      cases fine <;> simp [sites] at hj <;> simp only [denominator,if_false,if_true,Bool.false_eq_true] <;> omega
    rw [TripledDyadicPrefix.actual pp qp ne limit,ZMod.val_natCast]
    change ((j*(p*q)/H+j*p/H+j*q/H)%2)%2=raw H (p%H) (q%H) j
    rw [Nat.mod_mod]
    exact DyadicParityLaneCollapse.reduce_factors hp two po qo j
  rw [m]
  change oriented (p+q)=decode fine ((p*q)%H) _
  rw [←prod]
  convert cert using 1
  simp only [oriented,ori,ori8]

/-- If the public product is divisible by three, the low product class alone
gives the signed sum. Each grid width is divisible by 3·32. -/
theorem divisible_by_three (fine : Bool) {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (hit : (p*q)%3=0) : oriented (p+q)=oriented (3+((p*q)%denominator fine)/3) := by
  have three : Nat.Prime 3 := by decide
  rcases three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hit) with hp|hq
  · have eq := (Nat.prime_dvd_prime_iff_eq three pp).mp hp
    subst p
    cases fine <;> simp only [denominator,if_false,if_true,Bool.false_eq_true,oriented] <;>
      split <;> split <;> omega
  · have eq := (Nat.prime_dvd_prime_iff_eq three qp).mp hq
    subst q
    cases fine <;> simp only [denominator,if_false,if_true,Bool.false_eq_true,oriented] <;>
      split <;> split <;> omega

end PrimeFactors.ThreeDyadicPrefixMenus
