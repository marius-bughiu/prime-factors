import PrimeFactors.CubicFixedSpectra
import PrimeFactors.CubicSingleTwinTrace
import PrimeFactors.CubicRootOrderSharpness

/-! Powering a norm-one root triple acts on the entire two-dimensional
coefficient plane. The two actual recurrence readings implement this map,
including all rows with repeated roots. -/
namespace PrimeFactors.CubicPowerPermutation

open CubicIrreducibleFamily CubicFixedSpectra CubicPartnerReadings
open private pairs from PrimeFactors.CubicRootPermutation

variable {p : ℕ} [Fact p.Prime]

noncomputable def powerRow (j : ℕ) (r : Row p) : Row p :=
  (CubicSingleTwinTrace.read r j,CubicSingleTwinTrace.read r.swap j)

theorem spectrum_power (r : Row p) (j : ℕ) :
    spectrum (powerRow j r)=(spectrum r).map (·^j) := by
  let f:=algebraMap (ZMod p) (Ext p)
  obtain ⟨a,b,c,h,A,B,one⟩:=CubicFixedSpectra.triple r
  obtain ⟨x,y,z,act,X,Y,norm⟩:=CubicFixedSpectra.triple (powerRow j r)
  have atBase (s : ZMod p) : ((s.val:ℤ):Ext p)=f s:=by
    rw [Int.cast_natCast,←map_natCast f s.val,ZMod.natCast_zmod_val]
  have aa:= (atBase _).trans A
  have bb:= (atBase _).trans (B.trans (pairs one))
  have pos:=from_roots a b c r.1.val r.2.val aa bb one j
  have neg:=CubicPartnerExamples.inverse_moment a b c r.1.val r.2.val aa bb one j
  have powone : a^j*b^j*c^j=1:=by rw [←mul_pow,←mul_pow,one,one_pow]
  simp only [powerRow,CubicSingleTwinTrace.read,Prod.snd_swap,Prod.fst_swap,map_intCast] at X Y
  rw [h,act]
  simp only [CubicRootPermutation.roots,Multiset.map_add,Multiset.map_singleton]
  apply (CubicRootPermutation.coefficients_iff powone norm).mp
  exact ⟨X.symm.trans pos,by simpa only [inv_pow] using Y.symm.trans neg⟩

theorem power_comp (r : Row p) (a b : ℕ) :
    powerRow b (powerRow a r)=powerRow (a*b) r := by
  apply spectrum_injective
  simp only [spectrum_power,Multiset.map_map,pow_mul,Function.comp_def]

theorem power_one (r : Row p) : powerRow 1 r=r := by
  apply spectrum_injective;simp [spectrum_power]

theorem power_prime (r : Row p) : powerRow p r=r := by
  apply spectrum_injective;rw [spectrum_power];exact own_fixed r

/-- Powering by the product p*q has the same two local recurrence values
at p as powering by the partner q. -/
theorem product_index (r : Row p) (q : ℕ) : powerRow (p*q) r=powerRow q r := by
  rw [←power_comp,power_prime]

theorem support_order (r : Row p) {x : Ext p} (mem : x∈spectrum r) :
    orderOf x∣CubicRootOrderSharpness.envelope p := by
  obtain ⟨a,b,c,h,_,_,one⟩:=CubicFixedSpectra.triple r
  have fix:=own_fixed r;rw [h,fixed_iff one] at fix
  exact CubicRootOrderSharpness.order_dvd (Fact.out : p.Prime).pos ⟨one,fix⟩ (h ▸ mem)

theorem congruent (r : Row p) {i j : ℕ} (h : i ≡ j [MOD CubicRootOrderSharpness.envelope p]) :
    powerRow i r=powerRow j r := by
  apply spectrum_injective;rw [spectrum_power,spectrum_power]
  apply Multiset.map_congr rfl
  intro x mem
  have eq:=Nat.ModEq.of_dvd (support_order r mem) h
  exact (pow_mod_orderOf x i).symm.trans ((congrArg (fun t=>x^t) eq).trans (pow_mod_orderOf x j))

private theorem envelope_gt : 1<CubicRootOrderSharpness.envelope p := by
  have pp:=(Fact.out : p.Prime).two_le
  have z : 0<CubicRootOrderSharpness.envelope p:=
    Nat.lcm_pos (by have n : 4≤p^2:=Nat.pow_le_pow_left pp 2;omega : 0<p^2-1) (by omega)
  have l:=Nat.le_of_dvd z (Nat.dvd_lcm_right (p^2-1) (p^2+p+1));omega

/-- One inverse exponent works simultaneously on every spectrum at p. -/
theorem bijective_of_coprime {j : ℕ} (cop : j.Coprime (CubicRootOrderSharpness.envelope p)) :
    Function.Bijective (powerRow (p:=p) j) := by
  obtain ⟨v,hv⟩:=Nat.exists_mul_emod_eq_one_of_coprime cop (envelope_gt (p:=p))
  have eq : j*v ≡ 1 [MOD CubicRootOrderSharpness.envelope p]:=
    hv.trans (Nat.mod_eq_of_lt envelope_gt).symm
  have left : Function.LeftInverse (powerRow (p:=p) v) (powerRow j) := by
    intro r;rw [power_comp,congruent r eq,power_one]
  have right : Function.RightInverse (powerRow (p:=p) v) (powerRow j) := by
    intro r;rw [power_comp,Nat.mul_comm,congruent r eq,power_one]
  exact ⟨left.injective,right.surjective⟩

end PrimeFactors.CubicPowerPermutation
