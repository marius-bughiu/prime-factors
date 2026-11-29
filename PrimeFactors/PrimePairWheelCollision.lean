import PrimeFactors.WideResiduePrimeSupply
import PrimeFactors.WheelCoreCollision
import PrimeFactors.FactorSum

/-! Two disjoint bands of 1,024-bit primes below the public square root.
The analytic inputs are the four endpoint estimates of Ernvall-Hytönen and
Palojärvi, Corollary 2 (Dirichlet GRH). The counting deduction is finite. -/

namespace PrimeFactors.PrimePairWheelCollision
open Finset WideResiduePrimeSupply WheelCoreCollision
set_option exponentiation.threshold 8192

abbrev width : ℕ := 2^1017
abbrev left (N : ℕ) := N.sqrt - 4 * width
abbrev right (N : ℕ) := N.sqrt - 2 * width

private theorem endpoints {N : ℕ} (lo : 2^2047 ≤ N) (hi : N < 2^2048) :
    80 * width ≤ N.sqrt ∧ N.sqrt < B ∧ 2^1023 ≤ left N ∧
      left N + width < right N ∧ right N + width < N.sqrt := by
  have low : 80 * width ≤ N.sqrt := Nat.le_sqrt.mpr
    ((by decide +kernel : 80 * width * (80 * width) ≤ 2^2047).trans lo)
  have high : N.sqrt < B := Nat.sqrt_lt.mpr (by
    rwa [show B * B = 2^2048 by decide +kernel])
  have scale : 2^1023 = 64 * width := by decide +kernel
  dsimp only [left,right]
  omega

private theorem prime_count {m r A : ℕ} (low : 3 ≤ m) (cap : m ≤ 2^480)
    (lo : 2^1023 ≤ A) (hi : A + width ≤ B) {c : ℝ}
    (bounds : BandEndpoints m r A width c) :
    2^526 + 2 < (inBand m r A width).card := by
  have domain := cap.trans ((by decide +kernel : 2^480 ≤ 2^1023).trans lo)
  have bound := band_lower low domain lo hi bounds
  have ph : 0 < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < m)
  have maximum : (m.totient : ℝ) ≤ 2^480 := by exact_mod_cast (Nat.totient_le m).trans cap
  have main : (width : ℝ) / (710 * 2^480) ≤ (width : ℝ) / (710 * m.totient) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left maximum (by norm_num))
  have margin : (2:ℝ)^526+2 < (width:ℝ)/(710*2^480) - 26400*2^512 := by norm_num [width]
  exact_mod_cast (margin.trans_le (sub_le_sub_right main _)).trans_le bound

/-- The factor bands use only N. Up to two primes may be excluded from both
bands, for instance both factors of the target. Every surviving product has
the same full wheel column at every period dividing m. -/
theorem population {N m : ℕ} (lo : 2^2047 ≤ N) (hi : N < 2^2048)
    (low : 3 ≤ m) (cap : m ≤ 2^480) (exclude : Finset ℕ) (few : exclude.card ≤ 2)
    {c d : ℝ} (first : BandEndpoints m 1 (left N) width c)
    (second : BandEndpoints m (N % m) (right N) width d) :
    ∃ X : Finset ℕ, 2^1052 ≤ X.card ∧ ∀ x ∈ X,
      4*N < 5*x ∧ x < N ∧ (∃ r s : ℕ, r.Prime ∧ s.Prime ∧
        2^1023 < r ∧ r < s ∧ s < 2^1024 ∧ r ∉ exclude ∧ s ∉ exclude ∧ x = r*s) ∧
      ∀ M, M ∣ m → ∀ w : ℕ → ℂ, column N M x w = column N M N w := by
  classical
  obtain ⟨base,rootUpper,bl,gap,last⟩ := endpoints lo hi
  let P := inBand m 1 (left N) width \ exclude
  let Q := inBand m (N % m) (right N) width \ exclude
  have pr := prime_count low cap bl (by omega : left N + width ≤ B) first
  have qr := prime_count low cap (by omega : 2^1023 ≤ right N)
    (by omega : right N + width ≤ B) second
  have pcap : 2^526 ≤ P.card := by
    have h := card_le_card_sdiff_add_card (s := inBand m 1 (left N) width) (t := exclude)
    dsimp only [P]; omega
  have qcap : 2^526 ≤ Q.card := by
    have h := card_le_card_sdiff_add_card (s := inBand m (N%m) (right N) width) (t := exclude)
    dsimp only [Q]; omega
  let X := (P ×ˢ Q).image (fun (t : ℕ × ℕ) => t.1*t.2)
  have primes {r s : ℕ} (hp : r ∈ P) (hq : s ∈ Q) :
      r.Prime ∧ s.Prime ∧ r < s := by
    have a := mem_band.mp (mem_sdiff.mp hp).1
    have b := mem_band.mp (mem_sdiff.mp hq).1
    exact ⟨a.1,b.1,by omega⟩
  refine ⟨X,?_,?_⟩
  · have inj : Set.InjOn (fun (t : ℕ × ℕ) => t.1*t.2) ↑(P ×ˢ Q) := by
      rintro ⟨r,s⟩ hp ⟨u,v⟩ hq heq
      obtain ⟨rp,sp,rs⟩ := primes (mem_product.mp hp).1 (mem_product.mp hp).2
      obtain ⟨up,_,uv⟩ := primes (mem_product.mp hq).1 (mem_product.mp hq).2
      obtain ⟨h1,h2⟩ := ordered_semiprime_pair_unique rp sp rs.le uv.le up.one_lt heq.symm
      exact Prod.ext h1.symm h2.symm
    dsimp only [X]
    rw [card_image_of_injOn inj, card_product]
    exact (show 2^1052 = 2^526 * 2^526 by decide +kernel) ▸ Nat.mul_le_mul pcap qcap
  intro x hx
  obtain ⟨⟨r,s⟩,pair,rfl⟩ := mem_image.mp hx
  obtain ⟨rp,sp,rs⟩ := primes (mem_product.mp pair).1 (mem_product.mp pair).2
  obtain ⟨memr,notr⟩ := mem_sdiff.mp (mem_product.mp pair).1
  obtain ⟨mems,nots⟩ := mem_sdiff.mp (mem_product.mp pair).2
  obtain ⟨_,re,rl,ru⟩ := mem_band.mp memr
  obtain ⟨_,se,sl,su⟩ := mem_band.mp mems
  have hN := Nat.lt_succ_sqrt N
  have rootN := Nat.sqrt_le N
  have big : 9*(N.sqrt+1) < 10*r := by dsimp only [left] at rl; omega
  have big2 : 9*(N.sqrt+1) < 10*s := by omega
  have inside : 4*N < 5*(r*s) := by
    nlinarith only [Nat.mul_lt_mul_of_lt_of_le big big2.le (by omega : 0 < 10*s),hN]
  have above : r*s < N :=
    (Nat.mul_lt_mul_of_lt_of_le (rs.trans (su.trans_lt last))
      (su.trans_lt last).le (sp.pos.trans (su.trans_lt last))).trans_le rootN
  have eqr : Nat.ModEq m r 1 := re.trans (Nat.mod_eq_of_lt (by omega)).symm
  have eqs : Nat.ModEq m s N := se
  have congr : Nat.ModEq m (r*s) N := by simpa using eqr.mul eqs
  exact ⟨inside,above,⟨r,s,rp,sp,bl.trans_lt rl,rs,(su.trans_lt last).trans rootUpper,notr,nots,rfl⟩,
    fun _ hm => equal_columns inside above.le (congr.of_dvd hm)⟩

/-- The small-period product is a permissible modulus in the published
analytic estimate. For a family with product one or two, six also works. -/
noncomputable def modulus (periods : Finset ℕ) : ℕ :=
  if 3 ≤ periods.prod id then periods.prod id else 6

theorem modulus_bounds (periods : Finset ℕ) (count : periods.card ≤ 12)
    (sizes : ∀ M ∈ periods, 0 < M ∧ M ≤ 2^40) :
    3 ≤ modulus periods ∧ modulus periods ≤ 2^480 ∧
      ∀ M ∈ periods, M ∣ modulus periods := by
  have pp : 0 < periods.prod id := prod_pos (fun m hm => (sizes m hm).1)
  have cap : periods.prod id ≤ (2^40)^periods.card :=
    prod_le_pow_card _ _ _ (fun m hm => (sizes m hm).2)
  have upper := cap.trans (Nat.pow_le_pow_right (by decide : 0 < 2^40) count)
  unfold modulus
  split_ifs with big
  · refine ⟨big,upper.trans_eq (by decide +kernel),?_⟩
    exact fun M hM => dvd_prod_of_mem id hM
  · refine ⟨by decide,by decide +kernel,?_⟩
    intro M hM
    have small := Nat.le_of_dvd pp (dvd_prod_of_mem id hM)
    have pos := (sizes M hM).1
    change M ≤ _ at small
    have : M = 1 ∨ M = 2 := by omega
    rcases this with rfl | rfl <;> decide

/-- At a balanced semiprime the prescribed second residue is a reduced class,
as required by the analytic input. -/
theorem reduced {p q m : ℕ} (pp : p.Prime) (qp : q.Prime)
    (pl : 2^1023 ≤ p) (ql : 2^1023 ≤ q) (mp : 0 < m) (cap : m ≤ 2^480) :
    ((p*q)%m).Coprime m := by
  have lim := cap.trans_lt (by decide +kernel : 2^480 < 2^1023)
  have a := Nat.coprime_of_lt_prime mp (lim.trans_le pl) pp
  have b := Nat.coprime_of_lt_prime mp (lim.trans_le ql) qp
  exact (Nat.mod_modEq _ _).gcd_eq.trans (Nat.coprime_mul_iff_left.mpr ⟨a,b⟩)

/-- Conditional on the progression estimates at four explicit endpoints,
twelve grids simultaneously retain products of entirely different primes.
All those primes are themselves 1,024-bit. -/
theorem twelve_grids {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (lo : 2^2047 ≤ p*q) (hi : p*q < 2^2048)
    (periods : Finset ℕ) (count : periods.card ≤ 12)
    (sizes : ∀ M ∈ periods, 0 < M ∧ M ≤ 2^40)
    {c d : ℝ} (first : BandEndpoints (modulus periods) 1 (left (p*q)) width c)
    (second : BandEndpoints (modulus periods) ((p*q) % modulus periods)
      (right (p*q)) width d) :
    ∃ X : Finset ℕ, 2^1052 ≤ X.card ∧ ∀ x ∈ X,
      4*(p*q) < 5*x ∧ x < p*q ∧ x.Coprime (p*q) ∧
      (∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2^1023 < r ∧ r < s ∧ s < 2^1024 ∧ x = r*s) ∧
      ∀ M ∈ periods, ∀ w : ℕ → ℂ, column (p*q) M x w = column (p*q) M (p*q) w := by
  obtain ⟨ml,mu,mods⟩ := modulus_bounds periods count sizes
  have few : ({p,q} : Finset ℕ).card ≤ 2 := (card_insert_le ..).trans (by simp)
  obtain ⟨X,card,each⟩ := population lo hi ml mu {p,q} few first second
  refine ⟨X,card,?_⟩
  intro x hx
  obtain ⟨lb,ub,⟨r,s,rp,sp,rl,rs,su,rout,sout,rfl⟩,cols⟩ := each x hx
  simp only [mem_insert,mem_singleton,not_or] at rout sout
  have cop (t : ℕ) (prime : t.Prime) (hp : t ≠ p) (hq : t ≠ q) :
      t.Coprime (p*q) := Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_primes prime pp).mpr hp,(Nat.coprime_primes prime qp).mpr hq⟩
  exact ⟨lb,ub,Nat.coprime_mul_iff_left.mpr
    ⟨cop r rp rout.1 rout.2,cop s sp sout.1 sout.2⟩,
    ⟨r,s,rp,sp,rl,rs,su,rfl⟩,fun M hM => cols M (mods M hM)⟩

end PrimeFactors.PrimePairWheelCollision
