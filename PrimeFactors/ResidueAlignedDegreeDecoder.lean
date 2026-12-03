import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! A bounded loss of m−1 degree positions leaves only one possible gap
on each quadratic branch when both primes are 1 modulo m. -/
namespace PrimeFactors.ResidueAlignedDegreeDecoder

def aligned (m D r : ℕ) := D+(r+m-D%m)%m

private theorem next {m D g r : ℕ} (pos : 0<m) (lo:D≤g) (near:g<D+m)
    (label:g≡r [MOD m]) : aligned m D r=g := by
  let j:=g-D
  have short : j<m:=by dsimp [j];omega
  have total : D+j=g := by dsimp [j];omega
  have part := Nat.mod_lt D pos
  have z : D%m+(r+m-D%m)=r+m := by omega
  have add : D%m+j≡r [MOD m] :=
    (((Nat.mod_modEq D m).add_right j).trans (total ▸ label))
  have wrap : D%m+(r+m-D%m)≡r [MOD m] := by simp [z,Nat.ModEq]
  have congr := wrap.trans add.symm
  have jEq : (r+m-D%m)%m=j :=
    (show (r+m-D%m)%m=j%m from Nat.ModEq.add_left_cancel' _ congr).trans (Nat.mod_eq_of_lt short)
  rw [aligned,jEq,total]

def ordinary (N g : ℕ) := (Nat.sqrt (g^2+4*N)-g)/2
def weighted (N g : ℕ) := (Nat.sqrt (g^2+8*N)-g)/2

noncomputable def candidates (m N D : ℕ) : Finset ℕ :=
  {m*D+1,ordinary N (aligned m D 0),weighted N (aligned m D 1)}

theorem card (m N D : ℕ) : (candidates m N D).card≤3 := Finset.card_le_three

private theorem gap_mod {p q m a b : ℕ} (pa:p=m*a+1) (qb:q=m*b+1) :
    (p<q → q-p≡0 [MOD m]) ∧ (p<2*q → 2*q-p≡1 [MOD m]) := by
  have pc : p≡1 [MOD m] := by rw [pa];simp [Nat.ModEq,Nat.add_mod]
  have qc : q≡1 [MOD m] := by rw [qb];simp [Nat.ModEq,Nat.add_mod]
  constructor
  · intro order
    apply pc.add_left_cancel
    simpa [Nat.add_sub_of_le order.le] using qc
  · intro band
    apply pc.add_left_cancel
    rw [show p+(2*q-p)=2*q by omega]
    simpa [two_mul] using qc.add qc

/-- Arithmetic decoder. The endpoint must be exact when the half-width
branch wins. In the carry branch a loss strictly less than m suffices. -/
theorem inverse {p q h k m D : ℕ} (pos : 0<m) (pa:p=m*h+1) (qb:q=m*k+1)
    (diff:p≠q) (band:p<2*q)
    (low:D≤min h (q-1-(p-1)%q)) (near:min h (q-1-(p-1)%q)<D+m)
    (terminal:min h (q-1-(p-1)%q)=h → D=h) :
    p∈candidates m (p*q) D := by
  simp only [candidates,Finset.mem_insert,Finset.mem_singleton]
  by_cases full : min h (q-1-(p-1)%q)=h
  · rw [terminal full];exact Or.inl pa
  have cut : min h (q-1-(p-1)%q)=q-1-(p-1)%q := by omega
  rw [cut] at low near
  obtain ⟨straight,double⟩:=gap_mod pa qb
  by_cases order : p<q
  · have eq : q-1-(p-1)%q=q-p := by rw [Nat.mod_eq_of_lt (by omega)];omega
    rw [eq] at low near
    rw [next pos low near (straight order)]
    have add : q=p+(q-p) := by omega
    have sq : (q-p)^2+4*(p*q)=(p+q)^2 := by
      generalize q-p=g at add ⊢
      rw [add];ring
    right;left;rw [ordinary,sq,Nat.sqrt_eq'];omega
  · have eq : q-1-(p-1)%q=2*q-p := by rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)];omega
    rw [eq] at low near
    rw [next pos low near (double band)]
    have add : 2*q=p+(2*q-p) := by omega
    have sq : (2*q-p)^2+8*(p*q)=(2*q+p)^2 := by
      generalize 2*q-p=g at add ⊢
      nlinarith only [congrArg (·^2) add,congrArg (p*·) add]
    right;right;rw [weighted,sq,Nat.sqrt_eq'];omega

end PrimeFactors.ResidueAlignedDegreeDecoder
