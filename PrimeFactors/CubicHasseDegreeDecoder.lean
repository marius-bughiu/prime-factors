import PrimeFactors.CubicHasseUnitTwistDegree
import PrimeFactors.CubicHasseSeparation
import PrimeFactors.IntegerLaneWindowWork

/-! The highest nonzero finite difference of a mixed cubic reading is
an observable order with a three-candidate inverse for the primes. -/
noncomputable section
namespace PrimeFactors.CubicHasseDegreeDecoder
open Polynomial CubicHasseCoefficient CubicHasseSeparation CubicHasseSextic Function
open scoped Polynomial
open private local_read from PrimeFactors.CubicHasseSeparation
open private choose_unit from PrimeFactors.TranslatedHasse
open private compressed_size from PrimeFactors.CubicHasseUnitTwists

def order (p q : ℕ) := 2+3*min ((p-5)/6) ((q-3-(p-1)%q)/3)

def observation (n r : ℕ) (c : ℤ) := (fwdDiff (1:ℤ))^[r] (reading (model 1) n) c

private theorem transport {l : ℕ} (f : ℤ→ℤ) (g : ZMod l→ZMod l)
    (eq : ∀c : ℤ,(f c:ZMod l)=g (c:ZMod l)) (r : ℕ) (c : ℤ) :
    (((fwdDiff (1:ℤ))^[r] f c:ℤ):ZMod l)=(fwdDiff (1:ZMod l))^[r] g (c:ZMod l) := by
  induction r generalizing c with
  | zero => exact eq c
  | succ r ih => simp only [iterate_succ_apply',fwdDiff,Int.cast_sub,ih,Int.cast_add,Int.cast_one]

private theorem partner_degree {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p=6*a+5)
    (split : q%3=1) (band : 3*a+2<q) :
    (shift (model (1:ZMod q)) (3*a+2)).natDegree=order p q := by
  rw [(compressed_size hp split band).2,CubicHasseUnitTwistDegree.degree_exact hp split band,order,
    show (p-5)/6=a by omega]

/-- The nonzero top difference persists at every integer starting point.
Every higher difference vanishes. -/
theorem peak {p q a k : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p=6*a+5)
    (hq : q=2*k+1) (split : q%3=1) (band : 3*a+2<q) (c : ℤ) :
    (observation (p*q) (order p q) c:ZMod (p*q))≠0 ∧
      ∀r>order p q,(observation (p*q) r c:ZMod (p*q))=0 := by
  have half : p=2*(3*a+2)+1:=by omega
  let F:=model (1:ℤ)
  have dg : F.natDegree≤3:=by unfold F model;compute_degree
  have red (l : ℕ) : reduction F l=model (1:ZMod l):=by simp [F,model,reduction]
  let G:=shift (model (1:ZMod q)) (3*a+2)
  let A:=((model (1:ZMod q))^k).coeff (2*k)
  let P:=C A*G
  have anz : A≠0:=by
    dsimp only [A];rw [coefficient,if_pos (by omega : 3∣2*k),one_pow,one_mul]
    exact choose_unit (by omega) (by omega)
  have deg : P.natDegree=order p q:=by
    rw [show P=C A*G from rfl,natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr anz)]
    exact partner_degree hp split band
  have small : order p q<q:=by unfold order;omega
  have above : 0<order p q:=by unfold order;omega
  have co:=(Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr (by omega)
  let e:=ZMod.chineseRemainder co
  have inert (z : ℤ) : (reading F (p*q) z:ZMod p)=0 := by
    rw [local_read half hq dg,red,coefficient,if_neg (by omega : ¬3∣2*(3*a+2)),zero_mul]
  have atq (z : ℤ) : (reading F (p*q) z:ZMod q)=P.eval (z:ZMod q) := by
    rw [Nat.mul_comm p q,local_read hq half dg,red,show P=C A*G from rfl,eval_mul,eval_C]
  have atp (r : ℕ) : (observation (p*q) r c:ZMod p)=0 := by
    change (((fwdDiff (1:ℤ))^[r] (reading F (p*q)) c:ℤ):ZMod p)=_
    rw [transport _ (fun x=>(0:(ZMod p)[X]).eval x) (by simpa only [eval_zero] using inert)]
    by_cases zero : r=0
    · simp [zero]
    rw [IntegerLaneWindowWork.top_difference (by simp : (0:(ZMod p)[X]).natDegree≤r)]
    simp
  have atQr {r : ℕ} (le : order p q≤r) : (observation (p*q) r c:ZMod q)=(r.factorial:ZMod q)*P.coeff r := by
    change (((fwdDiff (1:ℤ))^[r] (reading F (p*q)) c:ℤ):ZMod q)=_
    rw [transport _ (fun x : ZMod q=>P.eval x) atq,IntegerLaneWindowWork.top_difference (deg.le.trans le),one_pow,mul_one]
  have equiv (v : ℤ) : (v:ZMod (p*q))=0 ↔ (v:ZMod p)=0 ∧ (v:ZMod q)=0 := by
    rw [←e.injective.eq_iff,map_intCast,map_zero,Prod.ext_iff];rfl
  constructor
  · intro zero
    have van:=(equiv _).mp zero
    have non : ((order p q).factorial:ZMod q)≠0:=by
      rw [ne_eq,ZMod.natCast_zmod_eq_zero_iff_dvd,(Fact.out : q.Prime).dvd_factorial];omega
    have cne : P.coeff (order p q)≠0:=by
      rw [←deg,coeff_natDegree,leadingCoeff_ne_zero];intro no;rw [no,natDegree_zero] at deg;omega
    exact (mul_ne_zero non cne) ((atQr le_rfl).symm.trans van.2)
  · intro r gt
    exact (equiv _).mpr ⟨atp r,(atQr gt.le).trans (by rw [coeff_eq_zero_of_natDegree_lt (deg.trans_lt gt),mul_zero])⟩

/-- Each of the two branches is a minimum of two linear expressions in
the primes. The floor in the binomial carry formula is accounted for. -/
theorem piecewise {p q a : ℕ} (hp : p=6*a+5) (split : q%6=1) (band : p<2*q) :
    order p q=if p<q then min ((p-1)/2) (q-p) else min ((p-1)/2) (2*q-p-1) := by
  unfold order
  rw [show (p-5)/6=a by omega]
  split
  · rename_i lt;rw [Nat.mod_eq_of_lt (by omega : p-1<q)]
    omega
  · rename_i ge;rw [Nat.mod_eq_sub_mod (by omega : q≤p-1),Nat.mod_eq_of_lt (by omega : p-1-q<q)]
    omega

theorem alternatives {p q a : ℕ} (hp : p=6*a+5) (split : q%6=1) (band : p<2*q) :
    let d:=order p q
    p=2*d+1 ∨ q=p+d ∨ 2*q=p+(d+1) := by
  dsimp only
  have eq:=piecewise hp split band
  split at eq <;> omega

noncomputable def candidates (N D : ℕ) : Finset ℕ := {2*D+1,((D^2+4*N).sqrt-D)/2,(((D+1)^2+8*N).sqrt-(D+1))/2}

/-- Given the observable order, two integer square roots and a linear
candidate suffice to recover the prime that is two modulo three. -/
theorem decode {p q a : ℕ} (hp : p=6*a+5) (split : q%6=1) (band : p<2*q) :
    p∈candidates (p*q) (order p q) := by
  let d:=order p q
  have form:=alternatives hp split band
  change p∈candidates (p*q) d
  simp only [candidates,Finset.mem_insert,Finset.mem_singleton]
  rcases form with eq|eq|eq
  · exact Or.inl eq
  · right;left
    have sq : d^2+4*(p*q)=(p+q)^2:=by rw [eq];ring
    rw [sq,Nat.sqrt_eq'];omega
  · right;right
    have sq : (d+1)^2+8*(p*q)=(2*q+p)^2:=by nlinarith [congrArg (·^2) eq,congrArg (p*·) eq]
    rw [sq,Nat.sqrt_eq'];omega

end PrimeFactors.CubicHasseDegreeDecoder
