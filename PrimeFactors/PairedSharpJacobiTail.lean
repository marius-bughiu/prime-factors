import PrimeFactors.SharpJacobiAbsoluteTail

/-! # A single sharp Fourier tail after pairing conjugate frequencies -/

namespace PrimeFactors.PairedSharpJacobiTail
open Finset BoxSmoothedJacobiPrefix JacobiPrefixFourierBudget
open private PrimeFactors.SharpJacobiAbsoluteTail.chord_bound
  PrimeFactors.SharpJacobiAbsoluteTail.interval_lower PrimeFactors.SharpJacobiAbsoluteTail.gauss_norm
  from PrimeFactors.SharpJacobiAbsoluteTail

open private PrimeFactors.BoxSmoothedJacobiPrefix.char_reflect from PrimeFactors.BoxSmoothedJacobiPrefix

private theorem symmetry {N : ℕ} [NeZero N] :
    ∃s : ℂ, (s=1 ∨ s= -1) ∧ ∀k : ZMod N,
      ZMod.dft (fun x=>(jacobi N x:ℂ)) k=s*ZMod.dft (fun x=>(jacobi N x:ℂ)) (-k) := by
  let s:ℤ:=jacobiSym (-1) N
  refine ⟨s,?_,?_⟩
  · rcases jacobiSym.eq_one_or_neg_one (a:= -1) (b:=N) (by simp) with plus|minus
    · exact Or.inl (by dsimp [s]; rw [plus,Int.cast_one])
    · exact Or.inr (by dsimp [s]; rw [minus,Int.cast_neg,Int.cast_one])
  · have sym (x : ZMod N) : jacobi N (-x)=s*jacobi N x := by
      have cast : (((-x).val:ℤ):ZMod N)=((-((x.val:ℕ):ℤ)):ZMod N) := by push_cast; simp
      unfold jacobi
      rw [jacobiSym.mod_left' ((ZMod.intCast_eq_intCast_iff ((-x).val:ℤ) (-((x.val:ℕ):ℤ)) N).mp (by simpa only [Int.cast_neg] using cast)),neg_eq_neg_one_mul,jacobiSym.mul_left]
    intro k
    simp only [ZMod.dft_apply,smul_eq_mul,mul_neg,neg_neg,mul_sum]
    rw [←Equiv.sum_comp (Equiv.neg (ZMod N)) (fun j=>ZMod.stdAddChar (-(j*k))*(jacobi N j:ℂ))]
    apply sum_congr rfl
    intro x _
    simp [sym,neg_mul]
    ring

private theorem interval_reflect {N L : ℕ} [NeZero N] (le : L≤N) (k : ZMod N) :
    ZMod.dft (interval L) (-k) = ZMod.stdAddChar ((↑(L-1:ℕ):ZMod N)*k)*ZMod.dft (interval L) k := by
  simp only [interval_dft le,neg_neg,←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_neg,mul_sum,
    ←AddChar.map_add_eq_mul]
  rw [←sum_range_reflect (fun j:ℕ=>ZMod.stdAddChar ((j:ZMod N)*k)) L]
  apply sum_congr rfl
  intro j hj
  have jo:=mem_range.mp hj
  rw [Nat.cast_sub (by omega : j≤L-1),sub_mul,sub_eq_add_neg]

/-- Add the opposite-frequency terms exactly before taking absolute values. -/
noncomputable def pairTerm {N : ℕ} [NeZero N] (L : ℕ) (k : ZMod N) : ℂ :=
  ZMod.dft (fun x=>(jacobi N x:ℂ)) (-k)*ZMod.dft (interval L) k +
  ZMod.dft (fun x=>(jacobi N x:ℂ)) k*ZMod.dft (interval L) (-k)

private theorem paired_chord {N : ℕ} [NeZero N] (x : ZMod N) {s : ℂ} (sign : s=1 ∨ s= -1) :
    2*(SharpJacobiAbsoluteTail.radius (2*x):ℝ)/(N:ℝ)≤‖1+s*ZMod.stdAddChar x‖ := by
  let z:=ZMod.stdAddChar x
  have capP : ‖1+z‖ ≤ 2 := by simpa [z,ZMod.stdAddChar_apply,one_add_one_eq_two] using norm_add_le (1:ℂ) z
  have capM : ‖1-z‖ ≤ 2 := by simpa [z,ZMod.stdAddChar_apply,one_add_one_eq_two] using norm_sub_le (1:ℂ) z
  have ident : ‖1-ZMod.stdAddChar (2*x)‖=‖1-z‖*‖1+z‖ := by
    rw [two_mul,AddChar.map_add_eq_mul,←norm_mul]
    congr 1
    dsimp [z]
    ring
  have h:=PrimeFactors.SharpJacobiAbsoluteTail.chord_bound (2*x)
  rw [PrimeFactors.BoxSmoothedJacobiPrefix.char_reflect,norm_sub_rev,ident] at h
  rcases sign with rfl|rfl
  · rw [one_mul]
    nlinarith only [h,mul_le_mul_of_nonneg_right capM (norm_nonneg (1+z)),
      show (4*(SharpJacobiAbsoluteTail.radius (2*x):ℝ)/(N:ℝ))=2*(2*(SharpJacobiAbsoluteTail.radius (2*x):ℝ)/(N:ℝ)) by ring]
  · rw [neg_one_mul,←sub_eq_add_neg]
    nlinarith only [h,mul_le_mul_of_nonneg_left capP (norm_nonneg (1-z)),
      show (4*(SharpJacobiAbsoluteTail.radius (2*x):ℝ)/(N:ℝ))=2*(2*(SharpJacobiAbsoluteTail.radius (2*x):ℝ)/(N:ℝ)) by ring]

private theorem two_ranks {A : Type*} [DecidableEq A] (T : Finset A) (u v : A → ℕ)
    (left : ∀s,(T.filter (fun x=>u x≤s)).card ≤ 2*s)
    (right : ∀s,(T.filter (fun x=>v x≤s)).card ≤ 2*s) :
    T.card^3≤128*∑x∈T,u x*v x := by
  classical
  let m:=T.card
  let s:=(m-1)/8
  let A:=T.filter (fun x=>u x≤s)
  let B:=T.filter (fun x=>v x≤s)
  let F:=T \ (A∪B)
  have ul : A.card≤2*s := left s
  have vl : B.card≤2*s := right s
  have count : m≤F.card+(A.card+B.card) := by
    have incl : T⊆F∪(A∪B) := by
      intro x hx
      by_cases good : x∈A∪B
      · exact mem_union_right _ good
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,good⟩)
    exact (card_le_card incl).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _))
  have side : m≤2*F.card := by dsimp [s] at ul vl; omega
  have edge : m≤8*(s+1) := by dsimp [s]; omega
  have weight : F.card*(s+1)^2≤∑x∈T,u x*v x := by
    calc
      _ = ∑_x∈F,(s+1)^2 := by simp
      _ ≤ ∑x∈F,u x*v x := by
        apply sum_le_sum
        intro x hx
        obtain ⟨xt,good⟩:=mem_sdiff.mp hx
        change x∉A∪B at good
        simp only [A,B,mem_union,mem_filter,xt,true_and,not_or,not_le] at good
        exact (pow_two (s+1)).symm ▸ Nat.mul_le_mul good.1 good.2
      _ ≤ _ := sum_le_sum_of_subset (fun x hx=>(mem_sdiff.mp hx).1)
  have h:=Nat.mul_le_mul (Nat.pow_le_pow_left edge 2) side
  change m^3≤_
  nlinarith only [h,weight]

private theorem pair_lower {p q L : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [NeZero (p*q)]
    (ne : p≠q) (op : p≠2) (oq : q≠2) (le : L≤p*q) (k : ZMod (p*q)) (unit : IsUnit k) :
    let N:=p*q
    let r:=SharpJacobiAbsoluteTail.radius ((L:ZMod N)*k)
    let s:=SharpJacobiAbsoluteTail.radius ((2*(↑(L-1:ℕ):ZMod N))*k)
    Real.sqrt (N:ℝ)*(2*(r:ℝ)/(N:ℝ))*(2*(s:ℝ)/(N:ℝ)) ≤ ‖pairTerm L k‖ := by
  obtain ⟨s,sign,sym⟩:=symmetry (N:=p*q)
  let z:=ZMod.stdAddChar ((↑(L-1:ℕ):ZMod (p*q))*k)
  let G:=ZMod.dft (fun x=>(jacobi (p*q) x:ℂ)) (-k)
  let I:=ZMod.dft (interval L) k
  have eq : pairTerm L k=G*I*(1+s*z) := by
    unfold pairTerm
    rw [sym k,interval_reflect le]
    dsimp [G,I,z]
    ring
  dsimp only
  rw [eq,norm_mul,norm_mul]
  have mag : ‖G‖=Real.sqrt ((p*q:ℕ):ℝ) := by
    simpa only [G,Nat.cast_mul] using PrimeFactors.SharpJacobiAbsoluteTail.gauss_norm ne op oq k unit
  rw [mag]
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left (PrimeFactors.SharpJacobiAbsoluteTail.interval_lower le k) (Real.sqrt_nonneg _)
  · simpa only [mul_assoc,z] using paired_chord ((↑(L-1:ℕ):ZMod (p*q))*k) sign
  · positivity
  · positivity

/-- Normalized absolute tail after combining the two terms in each conjugate
pair. Use one representative per omitted pair. -/
noncomputable def pairedTail {N : ℕ} [NeZero N] (L : ℕ) (T : Finset (ZMod N)) : ℝ :=
  (∑k∈T,‖pairTerm L k‖)/(N:ℝ)

/-- Only O(N^(5/6)) unit pairs can be omitted from this absolute-tail
certificate, even after the opposite-frequency terms cancel exactly. -/
theorem omitted {p q L : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [NeZero (p*q)]
    (ne : p≠q) (op : p≠2) (oq : q≠2) (le : L≤p*q) (first : L.Coprime (p*q))
    (second : (2*(L-1)).Coprime (p*q))
    (T : Finset (ZMod (p*q))) (units : ∀k∈T,IsUnit k) (round : pairedTail L T<1/2) :
    (T.card:ℝ)^3 < 16*((p:ℝ)*q)^2*Real.sqrt (p*q) := by
  let N:=p*q
  let B:ℝ:=N
  let X:=Real.sqrt B
  have bp : 0<B := by dsimp [B,N]; exact_mod_cast Nat.mul_pos hp.out.pos hq.out.pos
  have xp : 0<X := Real.sqrt_pos.mpr bp
  have xs : X^2=B := Real.sq_sqrt bp.le
  have big : 1<p*q := by nlinarith [hp.out.two_le,hq.out.two_le]
  haveI : Nontrivial (ZMod (p*q)) := ZMod.nontrivial_iff.mpr (Nat.ne_of_gt big)
  let u:=ZMod.unitOfCoprime L first
  let v:=ZMod.unitOfCoprime (2*(L-1)) second
  let x (k : ZMod N):=SharpJacobiAbsoluteTail.radius (u.val*k)
  let y (k : ZMod N):=SharpJacobiAbsoluteTail.radius (v.val*k)
  have pos (k : ZMod N) (hk:k∈T) := (units k hk).ne_zero
  have ranks:=(two_ranks T x y (SharpJacobiAbsoluteTail.radius_count T pos u) (SharpJacobiAbsoluteTail.radius_count T pos v))
  have rank' : (T.card:ℝ)^3≤128*(∑k∈T,(x k:ℝ)*(y k:ℝ)) := by exact_mod_cast ranks
  have sum : ∀k∈T,(4*(x k:ℝ)*(y k:ℝ))*X/B^2≤‖pairTerm L k‖ := by
    intro k hk
    have h:=pair_lower ne op oq le k (units k hk)
    change X*(2*(x k:ℝ)/B)*(2*(SharpJacobiAbsoluteTail.radius ((2*(↑(L-1:ℕ):ZMod N))*k):ℝ)/B)≤_ at h
    have yy : y k=SharpJacobiAbsoluteTail.radius ((2*(↑(L-1:ℕ):ZMod N))*k) := by
      simp only [y,v,ZMod.coe_unitOfCoprime,Nat.cast_mul,Nat.cast_ofNat]
    rw [←yy] at h
    convert h using 1
    ring
  have total:=sum_le_sum sum
  simp only [←sum_div,←sum_mul,mul_assoc,←mul_sum] at total
  change (∑k∈T,_)/B<1/2 at round
  rw [div_lt_iff₀ bp] at round
  have w:=total.trans_lt round
  rw [div_lt_iff₀ (sq_pos_of_pos bp)] at w
  simp_rw [←mul_assoc (↑(x _):ℝ) _ X] at w
  rw [←sum_mul] at w
  have out : (T.card:ℝ)^3 < 16*B^2*X := by
    apply lt_of_mul_lt_mul_right (a:=X) _ xp.le
    nlinarith only [w,mul_le_mul_of_nonneg_right rank' xp.le,congrArg (fun t=>16*B^2*t) xs]
  simpa only [N,B,X,Nat.cast_mul] using out

end PrimeFactors.PairedSharpJacobiTail
