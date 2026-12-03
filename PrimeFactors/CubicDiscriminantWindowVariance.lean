import PrimeFactors.CubicDiscriminantWindow
import Mathlib.Algebra.BigOperators.Expect

/-! Exact mean and least constant-prediction squared error for one uniformly
translated window of the trace-three cubic. -/
namespace PrimeFactors.CubicDiscriminantWindowVariance

open Finset CubicDiscriminantWindow
open scoped Classical BigOperators
variable {p q H : ℕ} [Fact p.Prime] [Fact q.Prime]

noncomputable def mean (p q H : ℕ) : ℚ := 2*H*((p:ℚ)+q-2)/((p:ℚ)*q)

private theorem grouped (cap : ∀ t,(window p q H t).card≤2) (f : ℕ→ℚ) :
    (∑t : ZMod (p*q),f (window p q H t).card)=
      (population p q H 0).card*f 0+(population p q H 1).card*f 1+(population p q H 2).card*f 2 := by
  let value:=fun t=>(window p q H t).card
  have maps : ∀t∈(univ:Finset (ZMod (p*q))),value t∈range 3:=fun t _=>mem_range.mpr (Nat.lt_succ_of_le (cap t))
  calc _ = ∑i∈range 3,∑t∈population p q H i,f (value t):=(sum_fiberwise_of_maps_to maps _).symm
       _ = ∑i∈range 3, (population p q H i).card*f i:=by
          apply sum_congr rfl;intro i _
          calc _ = ∑_t∈population p q H i,f i:=sum_congr rfl fun t ht=>congrArg f (mem_filter.mp ht).2
               _ = _:=by simp
       _ = _:=by simp [sum_range_succ]

/-- Every constant prediction c has its own squared bias added to the variance.
The right-hand side at c=mean is consequently the best attainable by a constant. -/
theorem moments (co : p.Coprime q) (rp : 4*(H-1)+27<p) (rq : 4*(H-1)+27<q) :
    let μ:=mean p q H
    (𝔼 t : ZMod (p*q),((window p q H t).card:ℚ))=μ ∧
    ∀c:ℚ,(𝔼 t : ZMod (p*q),(((window p q H t).card:ℚ)-c)^2)=
      μ+8*(H:ℚ)*(H-1)/((p:ℚ)*q)-μ^2+(c-μ)^2 := by
  obtain ⟨cap,zero,two⟩:=law co rp rq
  let a:ℚ:=(population p q H 0).card
  let b:ℚ:=(population p q H 1).card
  let d:ℚ:=(population p q H 2).card
  let N:ℚ:=(p:ℚ)*q
  have pos : N≠0:=by
    have pp:0<(p:ℚ):=by exact_mod_cast (Fact.out : p.Prime).pos
    have qq:0<(q:ℚ):=by exact_mod_cast (Fact.out : q.Prime).pos
    exact (mul_pos pp qq).ne'
  have total : N=a+b+d:=by
    simpa [N,a,b,d,ZMod.card] using grouped cap (fun _=>1)
  have shortP : 2*H≤p:=by omega
  have shortQ : 2*H≤q:=by omega
  have A : a=((p:ℚ)-2*H)*(q-2*H):=by
    dsimp only [a];rw [zero,Nat.cast_mul,Nat.cast_sub shortP,Nat.cast_sub shortQ];push_cast;rfl
  have D : d=4*(H:ℚ)*(H-1):=by
    dsimp only [d];rw [two];by_cases hp:0<H
    · rw [Nat.cast_mul,Nat.cast_sub hp];push_cast;ring
    · have eq : H=0:=by omega
      simp [eq]
  let M:=2*(H:ℚ)*((p:ℚ)+q-2)
  have raw : b+2*d=M:=by
    dsimp only [M,N] at *;linear_combination -total-A+D
  dsimp only
  constructor
  · rw [Fintype.expect_eq_sum_div_card,ZMod.card,grouped cap (fun i=>(i:ℚ)),Nat.cast_mul]
    change (a*(0:ℚ)+b*1+d*2)/N=M/N
    congr 1;linear_combination raw
  · intro c
    rw [Fintype.expect_eq_sum_div_card,ZMod.card,grouped cap (fun i=>(i-c)^2),Nat.cast_mul]
    change (a*(0-c)^2+b*(1-c)^2+d*(2-c)^2)/N=
      M/N+8*H*(H-1)/N-(M/N)^2+(c-M/N)^2
    have norm : a*(0-c)^2+b*(1-c)^2+d*(2-c)^2 =
        M+8*H*(H-1)-2*c*M+c^2*N := by
      linear_combination -c^2*total+(1-2*c)*raw+2*D
    rw [norm]
    field_simp
    ring

end PrimeFactors.CubicDiscriminantWindowVariance
