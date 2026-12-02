import PrimeFactors.MonicQuadraticPrimePowerMaximum
import PrimeFactors.RepeatedQuadraticRootCount

/-! # The exact largest root count of a monic quadratic at every modulus

For d=s²a, a squarefree, the maximum equals s times 2^ω(a).
The single polynomial x(x−s) attains it at all prime factors simultaneously. -/
namespace PrimeFactors.MonicQuadraticMaximum

open Finset MonicQuadraticRootCount

private def test (d x : ℕ) (b c : ℤ) := (d:ℤ)∣(x:ℤ)^2+b*x+c

private theorem mem {x d : ℕ} {b c : ℤ} : x∈roots d b c ↔ x<d ∧ test d x b c := by
  simp only [roots,mem_filter,mem_range,test]

private theorem stable {x y d : ℕ} (h : x≡y [MOD d]) (b c : ℤ) :
    test d x b c ↔ test d y b c := by
  simp only [test,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_mul,Int.cast_pow,
    Int.cast_natCast,(ZMod.natCast_eq_natCast_iff ..).mpr h]

private theorem split {m n : ℕ} (cop : m.Coprime n) (x : ℕ) (b c : ℤ) :
    test (m*n) x b c ↔ test m x b c ∧ test n x b c := by
  have cmp (d : ℕ) (v : ℤ) : (d:ℤ)∣v ↔ d∣v.natAbs :=
    Int.dvd_natAbs.symm.trans Int.natCast_dvd_natCast
  simp only [test,cmp]
  exact ⟨fun h=>⟨(dvd_mul_right ..).trans h,(dvd_mul_left ..).trans h⟩,
    fun ⟨h,k⟩=>cop.mul_dvd_of_dvd_of_dvd h k⟩

/-- CRT multiplicativity of each fixed polynomial's exact count. -/
theorem product_count {m n : ℕ} (mp : 0<m) (np : 0<n) (cop : m.Coprime n) (b c : ℤ) :
    (roots (m*n) b c).card=(roots m b c).card*(roots n b c).card := by
  rw [←card_product]
  apply card_bij (s:=roots (m*n) b c) (t:=(roots m b c) ×ˢ (roots n b c)) (fun z _=>(z%m,z%n))
  · intro z hz
    obtain ⟨a,e⟩:=(split cop z b c).mp (mem.mp hz).2
    exact mem_product.mpr ⟨mem.mpr ⟨Nat.mod_lt _ mp,(stable (Nat.mod_modEq z m) b c).mpr a⟩,
      mem.mpr ⟨Nat.mod_lt _ np,(stable (Nat.mod_modEq z n) b c).mpr e⟩⟩
  · intro x hx y hy eq
    obtain ⟨l,r⟩:=Prod.mk.inj eq
    exact ((Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨l,r⟩).eq_of_lt_of_lt (mem.mp hx).1 (mem.mp hy).1
  · intro z hz
    obtain ⟨hl,hr⟩:=mem_product.mp hz
    let x:=Nat.chineseRemainder cop z.1 z.2
    refine ⟨x.val,mem.mpr ⟨Nat.chineseRemainder_lt_mul cop _ _ mp.ne' np.ne',?_⟩,?_⟩
    · exact (split cop _ b c).mpr ⟨(stable x.prop.1 b c).mpr (mem.mp hl).2,
        (stable x.prop.2 b c).mpr (mem.mp hr).2⟩
    · exact Prod.ext (Eq.trans x.prop.1 (Nat.mod_eq_of_lt (mem.mp hl).1))
        (Eq.trans x.prop.2 (Nat.mod_eq_of_lt (mem.mp hr).1))

private theorem congruence_one (b c : ℤ) : (roots 1 b c).card=1 := by
  have eq : roots 1 b c=range 1:=by ext x; simp [mem,test]
  rw [eq,card_range]

private theorem idempotent_prime {p : ℕ} (hp : p.Prime) : (roots p (-1) 0).card=2 := by
  letI : Fact p.Prime:=⟨hp⟩
  have eq : roots p (-1) 0={0,1} := by
    ext x; simp only [mem,mem_insert,mem_singleton]
    constructor
    · rintro ⟨low,h⟩
      have z:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
      have factor : (x:ZMod p)*((x:ZMod p)-1)=0 := by
        push_cast at z; linear_combination z
      rcases mul_eq_zero.mp factor with z|z
      · exact Or.inl (((ZMod.natCast_eq_natCast_iff x 0 p).mp (by simpa using z)).eq_of_lt_of_lt low hp.pos)
      · exact Or.inr (((ZMod.natCast_eq_natCast_iff x 1 p).mp (by simpa using sub_eq_zero.mp z)).eq_of_lt_of_lt low hp.one_lt)
    · rintro (rfl|rfl)
      · exact ⟨hp.pos,by simp [test]⟩
      · exact ⟨hp.one_lt,by simp [test]⟩
  rw [eq]; decide

/-- The idempotents of a squarefree ring are independent choices of zero
or one at each prime, including the trivial ring of modulus one. -/
theorem idempotents {a : ℕ} (ap : 0<a) (sf : Squarefree a) :
    (roots a (-1) 0).card=2^a.primeFactors.card := by
  revert ap sf
  induction a using Nat.recOnPosPrimePosCoprime with
  | h0=>omega
  | h1=>intros; simp [congruence_one]
  | hp p k hp kp=>
    intro _ sf
    have e:=(Nat.squarefree_pow_iff hp.ne_one kp.ne').mp sf |>.2
    subst k; simp [hp.primeFactors,idempotent_prime hp]
  | h m n mp np cop ih ih'=>
    intro _ sf
    obtain ⟨l,r⟩:=(Nat.squarefree_mul cop).mp sf
    rw [product_count (by omega) (by omega) cop,ih (by omega) l,ih' (by omega) r,
      Nat.primeFactors_mul (by omega) (by omega),card_union_of_disjoint cop.disjoint_primeFactors,pow_add]

private theorem lower {s a : ℕ} (sp : 0<s) (ap : 0<a) (sf : Squarefree a) :
    s*2^a.primeFactors.card≤(roots (s^2*a) (-(s:ℤ)) 0).card := by
  rw [←idempotents ap sf]
  conv_lhs => lhs; rw [←card_range s]
  rw [←card_product]
  apply card_le_card_of_injOn (s:=(range s) ×ˢ (roots a (-1) 0))
    (t:=roots (s^2*a) (-(s:ℤ)) 0) (fun z=>s*(a*z.1+z.2))
  · intro z hz
    obtain ⟨i,y⟩:=mem_product.mp hz
    have small:=mem_range.mp i
    obtain ⟨ylo,root⟩:=mem.mp y
    have wlo : a*z.1+z.2<a*s := calc
      _ < a*z.1+a := by omega
      _ = a*(z.1+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ small
    refine mem.mpr ⟨(Nat.mul_lt_mul_of_pos_left wlo sp).trans_eq (by ring),?_⟩
    have same : a*z.1+z.2≡z.2 [MOD a]:=by simp [Nat.ModEq,Nat.add_mod]
    obtain ⟨v,hv⟩:=(stable same (-1) 0).mpr root
    use v
    push_cast at hv ⊢
    linear_combination (s:ℤ)^2*hv
  · intro z hz w hw h
    obtain ⟨_,lz⟩:=mem_product.mp hz
    obtain ⟨_,lw⟩:=mem_product.mp hw
    have eq:=Nat.eq_of_mul_eq_mul_left sp h
    have rem := congrArg (·%a) eq
    simp only [Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod,
      Nat.mod_eq_of_lt (mem.mp lz).1,Nat.mod_eq_of_lt (mem.mp lw).1] at rem
    change z.2=w.2 at rem
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left ap (Nat.add_right_cancel (rem ▸ eq))) rem

private theorem unique {s t a e : ℕ} (sp : 0<s) (tp : 0<t) (ap : 0<a) (ep : 0<e)
    (sf : Squarefree a) (ef : Squarefree e) (same : s^2*a=t^2*e) : s=t ∧ a=e := by
  have eq : s=t:=Nat.dvd_antisymm
    (RepeatedQuadraticRootCount.largest tp ep ef (by rw [←same]; exact dvd_mul_right ..))
    (RepeatedQuadraticRootCount.largest sp ap sf (by rw [same]; exact dvd_mul_right ..))
  exact ⟨eq,Nat.eq_of_mul_eq_mul_left (pow_pos tp _) (eq ▸ same)⟩

private theorem exists_upper (d : ℕ) (dp : 0<d) :
    ∃ s a : ℕ, 0<s ∧ 0<a ∧ Squarefree a ∧ d=s^2*a ∧
      ∀ b c : ℤ,(roots d b c).card≤s*2^a.primeFactors.card := by
  revert dp
  induction d using Nat.recOnPosPrimePosCoprime with
  | h0=>omega
  | h1=>intro _; exact ⟨1,1,by decide,by decide,squarefree_one,by decide,by simp [congruence_one]⟩
  | hp p k hp kp=>
    intro _
    let j:=k/2
    by_cases par : k%2=0
    · have h : k=2*j:=by dsimp [j]; omega
      refine ⟨p^j,1,pow_pos hp.pos _,by decide,squarefree_one,?_,?_⟩
      · rw [mul_one,←pow_mul]; congr 1; omega
      · intro b c; simpa only [h,Nat.primeFactors_one,card_empty,pow_zero,mul_one] using
          MonicQuadraticPrimePowerMaximum.even hp j b c
    · have h : k=2*j+1:=by dsimp [j]; omega
      refine ⟨p^j,p,pow_pos hp.pos _,hp.pos,hp.squarefree,?_,?_⟩
      · rw [←pow_mul,←pow_succ]; congr 1; omega
      · intro b c; rw [h,hp.primeFactors,card_singleton,pow_one,Nat.mul_comm (p^j) 2]
        exact MonicQuadraticPrimePowerMaximum.odd hp j b c
  | h m n mp np cop ih ih'=>
    intro _
    obtain ⟨s,a,sp,ap,sf,mv,mBound⟩:=ih (by omega)
    obtain ⟨t,e,tp,ep,ef,nv,nBound⟩:=ih' (by omega)
    have ad : a∣m:=mv ▸ dvd_mul_left ..
    have ed : e∣n:=nv ▸ dvd_mul_left ..
    have co:=cop.of_dvd_left ad |>.of_dvd_right ed
    refine ⟨s*t,a*e,Nat.mul_pos sp tp,Nat.mul_pos ap ep,(Nat.squarefree_mul co).mpr ⟨sf,ef⟩,
      by rw [mv,nv]; ring,?_⟩
    intro b c
    rw [product_count (by omega) (by omega) cop,Nat.primeFactors_mul ap.ne' ep.ne',
      card_union_of_disjoint co.disjoint_primeFactors,pow_add]
    exact (Nat.mul_le_mul (mBound b c) (nBound b c)).trans_eq (by ring)

/-- Exact extremum, including an explicit maximizing signed monic quadratic. -/
theorem maximum {s a : ℕ} (sp : 0<s) (ap : 0<a) (sf : Squarefree a) :
    (∀ b c : ℤ,(roots (s^2*a) b c).card≤s*2^a.primeFactors.card) ∧
    (roots (s^2*a) (-(s:ℤ)) 0).card=s*2^a.primeFactors.card := by
  obtain ⟨t,e,tp,ep,ef,same,hi⟩:=exists_upper _ (Nat.mul_pos (pow_pos sp _) ap)
  obtain ⟨rfl,rfl⟩:=unique sp tp ap ep sf ef same
  exact ⟨hi,(hi _ _).antisymm (lower sp ap sf)⟩

private theorem support_ratio {a : ℕ} (sf : Squarefree a) :
    3*4^a.primeFactors.card≤8*a := by
  let S:=a.primeFactors
  let L:=S.erase 2 |>.erase 3
  have large (p : ℕ) (h : p∈L) : 4≤p := by
    obtain ⟨ne3,h2⟩:=mem_erase.mp h
    obtain ⟨ne2,prime⟩:=mem_erase.mp h2
    have := (Nat.prime_of_mem_primeFactors prime).two_le
    omega
  have lb : 4^L.card≤∏ p∈L,p := by
    simpa only [prod_const] using (Finset.prod_le_prod' (s:=L) (f:=fun _=>4) (g:=id) large)
  conv_rhs => rw [←Nat.prod_primeFactors_of_squarefree sf]
  change 3*4^S.card≤8*∏ p∈S,p
  by_cases two : 2∈S <;> by_cases three : 3∈S
  · have eq : S=insert 2 (insert 3 L) := by
      rw [show insert 3 L=S.erase 2 from insert_erase (mem_erase.mpr ⟨by decide,three⟩),insert_erase two]
    have n3 : 3∉L:=not_mem_erase 3 (S.erase 2)
    have n2 : 2∉insert 3 L:=by simp [L]
    rw [eq,card_insert_of_not_mem n2,card_insert_of_not_mem n3,prod_insert n2,prod_insert n3,
      pow_succ,pow_succ]; omega
  · have eq : S=insert 2 L := by
      rw [show L=S.erase 2 from erase_eq_of_not_mem (fun h=>three (mem_of_mem_erase h)),insert_erase two]
    have n2 : 2∉L:=by simp [L]
    rw [eq,card_insert_of_not_mem n2,prod_insert n2,pow_succ]; omega
  · have eq : S=insert 3 L := by
      simp only [L,erase_eq_of_not_mem two,insert_erase three]
    have n3 : 3∉L:=not_mem_erase 3 (S.erase 2)
    rw [eq,card_insert_of_not_mem n3,prod_insert n3,pow_succ]; omega
  · have eq : S=L:=by simp [L,erase_eq_of_not_mem two,erase_eq_of_not_mem three]
    rw [eq]; omega

/-- Every monic quadratic has R roots with 3 R² ≤ 8d, uniformly in its
coefficients. The bound is attained for the infinite family d=6s². -/
theorem square_bound {d : ℕ} (dp : 0<d) (b c : ℤ) :
    3*(roots d b c).card^2≤8*d := by
  obtain ⟨a,s,ap,sp,dec,sf⟩:=Nat.sq_mul_squarefree_of_pos dp
  rw [←dec]
  have h:=Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left ((maximum sp ap sf).1 b c) 2)
  have f : (2^a.primeFactors.card)^2=4^a.primeFactors.card:=by rw [←pow_mul,Nat.mul_comm, pow_mul]; rfl
  rw [mul_pow,f] at h
  have cap:=Nat.mul_le_mul_left (s^2) (support_ratio sf)
  nlinarith only [h,cap]

theorem square_bound_attained {s : ℕ} (sp : 0<s) :
    3*(roots (s^2*6) (-(s:ℤ)) 0).card^2=8*(s^2*6) := by
  have sf : Squarefree 6 :=
    (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr ⟨Nat.prime_two.squarefree,Nat.prime_three.squarefree⟩
  have count : (6:ℕ).primeFactors.card=2 := by
    rw [show 6=2*3 by decide,Nat.primeFactors_mul (by decide) (by decide),Nat.prime_two.primeFactors,
      Nat.prime_three.primeFactors]; decide
  rw [(maximum sp (by decide : 0<6) sf).2,count]
  ring

end PrimeFactors.MonicQuadraticMaximum
