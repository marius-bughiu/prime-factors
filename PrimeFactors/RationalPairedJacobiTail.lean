import PrimeFactors.PairedSharpJacobiTail

/-! # Phase constraints at a single rational Jacobi endpoint -/

namespace PrimeFactors.RationalPairedJacobiTail
open Finset BoxSmoothedJacobiPrefix JacobiPrefixFourierBudget SharpJacobiAbsoluteTail PairedSharpJacobiTail
open private PrimeFactors.BoxSmoothedJacobiPrefix.char_reflect from PrimeFactors.BoxSmoothedJacobiPrefix
open private PrimeFactors.PairedSharpJacobiTail.symmetry PrimeFactors.PairedSharpJacobiTail.interval_reflect
  PrimeFactors.PairedSharpJacobiTail.paired_chord from PrimeFactors.PairedSharpJacobiTail
open private PrimeFactors.SharpJacobiAbsoluteTail.gauss_norm from PrimeFactors.SharpJacobiAbsoluteTail

private theorem product_chord (x y : ℂ) (hx : ‖x‖=1) :
    ‖1-x*y‖≤‖1-x‖+‖1-y‖ := by
  calc
    _ = ‖(1-x)+x*(1-y)‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le ..).trans_eq (by rw [norm_mul,hx,one_mul])

private theorem power_chord (z : ℂ) (hz : ‖z‖=1) (m : ℕ) :
    ‖1-z^m‖≤m*‖1-z‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have b:=product_chord (z^m) z (by simp [hz])
    push_cast
    linarith

private theorem phase {d r : ℕ} (dd : 2≤d) (rd : r≤d) (ro : Odd r)
    (u v z s : ℂ) (hu : ‖u‖=1) (hv : ‖v‖=1) (hz : ‖z‖=1) (eq : z*v=u)
    (rel : u^(d-r)*v^r=1) (sign : s=1 ∨ s= -1) :
    ‖1-z‖ ≤ d*max ‖1-u‖ ‖1+s*v‖ := by
  rcases sign with rfl|rfl
  · rw [one_mul]
    have neg : u^(d-r)*(-v)^r= -1 := by rw [ro.neg_pow, mul_neg,rel]
    have chord:=product_chord (u^(d-r)) ((-v)^r) (by simp [hu])
    rw [neg] at chord
    norm_num at chord
    have ph:=power_chord u hu (d-r)
    have pv:=power_chord (-v) (by simp [hv]) r
    rw [sub_neg_eq_add] at pv
    have size : 2≤(d:ℝ)*max ‖1-u‖ ‖1+v‖ := by
      have hl:=mul_le_mul_of_nonneg_left (le_max_left ‖1-u‖ ‖1+v‖) (by positivity : 0≤((d-r:ℕ):ℝ))
      have hr:=mul_le_mul_of_nonneg_left (le_max_right ‖1-u‖ ‖1+v‖) (by positivity : 0≤(r:ℝ))
      rw [Nat.cast_sub rd] at hl ph
      nlinarith only [hl,hr,chord,ph,pv]
    exact (show ‖1-z‖≤2 by simpa [hz,one_add_one_eq_two] using norm_sub_le (1:ℂ) z).trans size
  · rw [neg_one_mul,←sub_eq_add_neg]
    have dist : ‖1-z‖=‖v-u‖ := by
      calc
        _ = ‖(1-z)*v‖ := by rw [norm_mul,hv,mul_one]
        _ = _ := by rw [←eq]; congr 1; ring
    rw [dist]
    calc
      _ ≤ ‖v-1‖+‖1-u‖ := dist_triangle v 1 u
      _ ≤ 2*max ‖1-u‖ ‖1-v‖ := by rw [norm_sub_rev v]; linarith [le_max_left ‖1-u‖ ‖1-v‖,le_max_right ‖1-u‖ ‖1-v‖]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast dd) (le_trans (norm_nonneg _) (le_max_left ..))

private theorem local_bound {N L d r : ℕ} [NeZero N] (le : L≤N) (lp : 0<L) (dd : 2≤d)
    (rd : r≤d) (ro : Odd r) (rel : (d:ZMod N)*L=r) (k : ZMod N) (nz : k≠0)
    (s : ℂ) (sign : s=1 ∨ s= -1) :
    let R:=min (radius ((2*(L:ZMod N))*k)) (radius ((2*(↑(L-1:ℕ):ZMod N))*k))
    2*(R:ℝ)/(N:ℝ) ≤ d*‖ZMod.dft (interval L) k‖*‖1+s*ZMod.stdAddChar ((↑(L-1:ℕ):ZMod N)*k)‖ := by
  let z:=ZMod.stdAddChar k
  let u:=ZMod.stdAddChar ((L:ZMod N)*k)
  let v:=ZMod.stdAddChar ((↑(L-1:ℕ):ZMod N)*k)
  let I:=‖ZMod.dft (interval L) k‖
  let U:=‖1-u‖
  let V:=‖1+s*v‖
  let Z:=‖1-z‖
  have cap : Z≤(d:ℝ)*max U V := by
    apply phase dd rd ro u v z s (by simp [u,ZMod.stdAddChar_apply]) (by simp [v,ZMod.stdAddChar_apply])
      (by simp [z,ZMod.stdAddChar_apply]) _ _ sign
    · simp only [u,v,z,←AddChar.map_add_eq_mul,Nat.cast_sub (show 1≤L from lp),Nat.cast_one]
      congr 1
      ring
    · simp only [←AddChar.map_nsmul_eq_pow,←AddChar.map_add_eq_mul,u,v,nsmul_eq_mul,Nat.cast_sub rd,
        Nat.cast_sub (show 1≤L from lp),Nat.cast_one]
      rw [show ((d:ZMod N)-r)*((L:ZMod N)*k)+r*(((L:ZMod N)-1)*k)=((d:ZMod N)*L-r)*k by ring,
        rel,sub_self,zero_mul,AddChar.map_zero_eq_one]
  have geom : I*Z=U := by
    dsimp [I,Z,U,u,z]
    rw [norm_sub_rev 1 (ZMod.stdAddChar k),←PrimeFactors.BoxSmoothedJacobiPrefix.char_reflect k,
      interval_dft le,←norm_mul,geom_sum_mul,←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_neg,
      PrimeFactors.BoxSmoothedJacobiPrefix.char_reflect,norm_sub_rev]
  have low : 2*(↑(min (radius ((2*(L:ZMod N))*k)) (radius ((2*(↑(L-1:ℕ):ZMod N))*k))):ℝ)/N ≤ min U V := by
    apply le_min
    · apply le_trans _ (show 2*(radius ((2*(L:ZMod N))*k):ℝ)/N≤U from ?_)
      · gcongr
        exact min_le_left _ _
      · simpa only [U,u,mul_assoc,neg_one_mul,←sub_eq_add_neg] using
          PrimeFactors.PairedSharpJacobiTail.paired_chord ((L:ZMod N)*k) (s:= -1) (Or.inr rfl)
    · apply le_trans _ (show 2*(radius ((2*(↑(L-1:ℕ):ZMod N))*k):ℝ)/N≤V from ?_)
      · gcongr
        exact min_le_right _ _
      · simpa only [V,v,mul_assoc] using
          PrimeFactors.PairedSharpJacobiTail.paired_chord ((↑(L-1:ℕ):ZMod N)*k) sign
  have zp : 0<Z := by
    apply norm_pos_iff.mpr
    apply sub_ne_zero.mpr
    intro eq
    exact nz (ZMod.injective_stdAddChar ((AddChar.map_zero_eq_one _).trans eq).symm)
  have both : min U V*max U V=U*V := by rcases le_total U V with h|h <;> simp [h,mul_comm]
  have non : 0≤min U V := le_min (norm_nonneg _) (norm_nonneg _)
  apply low.trans
  apply le_of_mul_le_mul_right (a:=Z) _ zp
  nlinarith only [mul_le_mul_of_nonneg_left cap non,congrArg (fun t=>(d:ℝ)*t) both,
    congrArg (fun t=>(d:ℝ)*t*V) geom]

open private PrimeFactors.SharpJacobiAbsoluteTail.rank_cost from PrimeFactors.SharpJacobiAbsoluteTail

private theorem min_ranks {A : Type*} [DecidableEq A] (T : Finset A) (u v : A → ℕ)
    (left : ∀s,(T.filter (fun x=>u x≤s)).card ≤ 2*s)
    (right : ∀s,(T.filter (fun x=>v x≤s)).card ≤ 2*s) :
    T.card^2≤8*∑x∈T,min (u x) (v x) := by
  classical
  let R (x : A):=min (u x) (v x)
  have cut (s : ℕ) : (T.filter (fun x=>R x≤s)).card ≤ 4*s := by
    have parts : T.filter (fun x=>R x≤s)=(T.filter (fun x=>u x≤s))∪(T.filter (fun x=>v x≤s)) := by
      ext x
      simp only [mem_filter,mem_union,R,min_le_iff,and_or_left]
    rw [parts]
    have h:=(card_union_le ..).trans (Nat.add_le_add (left s) (right s))
    omega
  have rank:=PrimeFactors.SharpJacobiAbsoluteTail.rank_cost T (fun x=>2*R x) (by
    intro x _
    simpa [←Nat.mul_assoc] using cut (R x))
  rw [←mul_sum] at rank
  change T.card^2≤8*∑x∈T,R x
  omega

private theorem val_count {N : ℕ} [NeZero N] (T : Finset (ZMod N)) (a : ZMod N)
    (nz : ∀k∈T,a*k≠0) (s : ℕ) : (T.filter (fun k=>(a*k).val≤s)).card ≤ s := by
  let g:=N.gcd a.val
  let m:=N/g
  let b:=a.val/g
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ (NeZero.pos _)
  have size : g*m=N := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have am : g*b=a.val := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have mp : 0<m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) (Nat.gcd_dvd_left ..)) gp
  have cop : m.Coprime b := Nat.coprime_div_gcd_div_gcd gp
  let index (k : ZMod N) := ((b*k.val)%m,k.val/m)
  have val (k : ZMod N) : (a*k).val=g*((b*k.val)%m) := by
    calc
      _ = ((a.val*k.val : ℕ):ZMod N).val := by simp
      _ = _ := by
        rw [ZMod.val_natCast]
        exact (congrArg₂ (·%·) (congrArg (·*k.val) am.symm) size.symm).trans
          (by dsimp only; rw [Nat.mul_assoc,Nat.mul_mod_mul_left])
  have code (k : ZMod N) (hk:k∈T.filter (fun k=>(a*k).val≤s)) :
      index k∈(Icc 1 (s/g))×ˢ(range g) := by
    obtain ⟨kt,ks⟩:=mem_filter.mp hk
    have non := Nat.pos_of_ne_zero ((ZMod.val_eq_zero _).not.mpr (nz k kt))
    rw [val] at non ks
    have pos : 0<(b*k.val)%m := Nat.pos_of_mul_pos_left non
    have hi : (b*k.val)%m≤s/g := (Nat.le_div_iff_mul_le gp).mpr (by simpa only [Nat.mul_comm] using ks)
    have digit : k.val/m<g := (Nat.div_lt_iff_lt_mul mp).mpr (k.val_lt.trans_eq size.symm)
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨pos,hi⟩,mem_range.mpr digit⟩
  have inj : Function.Injective index := by
    intro x y heq
    have low : b*x.val ≡ b*y.val [MOD m] := congrArg Prod.fst heq
    have res : x.val%m=y.val%m := low.cancel_left_of_coprime cop
    have high : x.val/m=y.val/m := congrArg Prod.snd heq
    apply ZMod.val_injective N
    exact (Nat.mod_add_div x.val m).symm.trans (by rw [res,high,Nat.mod_add_div])
  have card:=card_le_card_of_injOn index code (fun _ _ _ _ eq=>inj eq)
  simp only [card_product,Nat.card_Icc,Nat.add_sub_cancel,card_range] at card
  exact card.trans (Nat.div_mul_le_self ..)

/-- Dilation may have a nontrivial kernel. Its positive image residues are
multiples of the kernel size, which compensates exactly for the larger fibers. -/
theorem radius_count_nonzero {N : ℕ} [NeZero N] (T : Finset (ZMod N)) (a : ZMod N)
    (nz : ∀k∈T,a*k≠0) (s : ℕ) : (T.filter (fun k=>radius (a*k)≤s)).card ≤ 2*s := by
  have eq : T.filter (fun k=>radius (a*k)≤s) =
      (T.filter (fun k=>(a*k).val≤s))∪(T.filter (fun k=>(-a*k).val≤s)) := by
    ext k
    simp only [mem_filter,mem_union,radius,neg_mul,min_le_iff,and_or_left]
  rw [eq]
  have left:=val_count T a nz s
  have right:=val_count T (-a) (fun k hk=>by simpa only [neg_mul,ne_eq,neg_eq_zero] using nz k hk) s
  exact (card_union_le ..).trans (by omega)

/-- At a rational sharp length with odd residual numerator, genuine conjugate
pairing still allows only O(√d N^(3/4)) omitted unit pairs. -/
theorem omitted {p q L d r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [NeZero (p*q)]
    (ne : p≠q) (op : p≠2) (oq : q≠2) (le : L≤p*q) (lp : 0<L) (dd : 2≤d)
    (rd : r≤d) (ro : Odd r) (rel : (d:ZMod (p*q))*L=r)
    (first : (2*(L:ZMod (p*q)))≠0) (second : (2*(↑(L-1:ℕ):ZMod (p*q)))≠0)
    (T : Finset (ZMod (p*q))) (units : ∀k∈T,IsUnit k) (round : pairedTail L T<1/2) :
    (T.card:ℝ)^2 < 2*(d:ℝ)*((p:ℝ)*q)*Real.sqrt (p*q) := by
  let N:=p*q
  let B:ℝ:=N
  let X:=Real.sqrt B
  have bp : 0<B := by dsimp [B,N]; exact_mod_cast Nat.mul_pos hp.out.pos hq.out.pos
  have xp : 0<X := Real.sqrt_pos.mpr bp
  have xs : X^2=B := Real.sq_sqrt bp.le
  have big : 1<p*q := by nlinarith [hp.out.two_le,hq.out.two_le]
  haveI : Nontrivial (ZMod (p*q)) := ZMod.nontrivial_iff.mpr (Nat.ne_of_gt big)
  let a:ZMod N:=2*L
  let b:ZMod N:=2*↑(L-1:ℕ)
  let R (k : ZMod N):=min (radius (a*k)) (radius (b*k))
  have pos (k : ZMod N) (hk:k∈T) := (units k hk).ne_zero
  have an (k : ZMod N) (hk:k∈T) : a*k≠0 := (units k hk).mul_left_eq_zero.not.mpr first
  have bn (k : ZMod N) (hk:k∈T) : b*k≠0 := (units k hk).mul_left_eq_zero.not.mpr second
  have ranks:=(min_ranks T _ _ (radius_count_nonzero T a an) (radius_count_nonzero T b bn))
  have rank' : (T.card:ℝ)^2≤8*(∑k∈T,(R k:ℝ)) := by exact_mod_cast ranks
  obtain ⟨s,sign,sym⟩:=PrimeFactors.PairedSharpJacobiTail.symmetry (N:=N)
  have single (k : ZMod N) (hk : k∈T) : 2*(R k:ℝ)/B * X ≤ d*‖pairTerm L k‖ := by
    let v:=ZMod.stdAddChar ((↑(L-1:ℕ):ZMod N)*k)
    let G:=ZMod.dft (fun x=>(jacobi N x:ℂ)) (-k)
    let I:=ZMod.dft (interval L) k
    have eq : pairTerm L k=G*I*(1+s*v) := by
      unfold pairTerm
      rw [sym k,PrimeFactors.PairedSharpJacobiTail.interval_reflect le]
      dsimp [G,I,v]
      ring
    have mag : ‖G‖=X := by
      simpa only [X,B,N,G,Nat.cast_mul] using PrimeFactors.SharpJacobiAbsoluteTail.gauss_norm ne op oq k (units k hk)
    rw [eq,norm_mul,norm_mul,mag]
    have pointwise := local_bound le lp dd rd ro rel k (pos k hk) s sign
    change 2*(R k:ℝ)/B * X ≤ d*(X*‖I‖*‖1+s*v‖)
    have rr : 2*(R k:ℝ)/B ≤ d*‖I‖*‖1+s*v‖ := by
      simpa only [R,a,b,Nat.cast_mul,Nat.cast_ofNat,I,v,B,N] using pointwise
    nlinarith only [mul_le_mul_of_nonneg_right rr xp.le]
  have total:=sum_le_sum single
  simp only [←sum_mul,←sum_div,←mul_sum] at total
  change (∑k∈T,_) / B < 1/2 at round
  rw [div_lt_iff₀ bp] at round
  have w:=total.trans_lt (mul_lt_mul_of_pos_left round (by exact_mod_cast (show 0<d by omega) : (0:ℝ)<d))
  rw [div_mul_eq_mul_div,div_lt_iff₀ bp] at w
  have out : (T.card:ℝ)^2 < 2*(d:ℝ)*B*X := by
    apply lt_of_mul_lt_mul_right (a:=X) _ xp.le
    nlinarith only [w,mul_le_mul_of_nonneg_right rank' xp.le,congrArg (fun t=>2*(d:ℝ)*B*t) xs]
  simpa only [N,B,X,Nat.cast_mul] using out

/-- The signed prefix through floor(N/8) has length L=floor(N/8)+1.
The residual 8L-N is odd for either parity of the Jacobi character. -/
theorem first_eighth {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [NeZero (p*q)]
    (ne : p≠q) (op : p≠2) (oq : q≠2)
    (T : Finset (ZMod (p*q))) (units : ∀k∈T,IsUnit k)
    (round : pairedTail (p*q/8+1) T<1/2) :
    (T.card:ℝ)^2 < 16*((p:ℝ)*q)*Real.sqrt (p*q) := by
  let N:=p*q
  let r:=8-N%8
  let L:=N/8+1
  have oddN : Odd N := (hp.out.odd_of_ne_two op).mul (hq.out.odd_of_ne_two oq)
  have big : 8<N := by
    dsimp [N]
    have p3 : 3≤p := by have := hp.out.two_le; omega
    have q3 : 3≤q := by have := hq.out.two_le; omega
    exact Nat.mul_le_mul p3 q3
  have natrel : 8*L=N+r := by dsimp [L,r]; omega
  have castrel : (8:ZMod N)*L=r := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,ZMod.natCast_self,zero_add] using
      congrArg (Nat.cast : ℕ→ZMod N) natrel
  have ro : Odd r := by
    obtain ⟨t,tv⟩:=oddN
    exact Nat.odd_iff.mpr (by omega)
  have non (x : ℕ) (xp : 0<x) (hi : x<N) : (x:ZMod N)≠0 := by
    intro h
    exact (not_le_of_gt hi) (Nat.le_of_dvd xp ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h))
  have first : (2*(L:ZMod N))≠0 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using non (2*L) (by dsimp [L]; omega) (by dsimp [L]; omega)
  have second : (2*(↑(L-1:ℕ):ZMod N))≠0 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using non (2*(L-1)) (by dsimp [L]; omega) (by dsimp [L]; omega)
  have bound:=omitted (L:=L) (d:=8) (r:=r) ne op oq (show L≤N by dsimp [L]; omega)
    (show 0<L by dsimp [L]; omega) (by decide) (show r≤8 by dsimp [r]; omega) ro castrel first second T units round
  norm_num only [Nat.cast_ofNat,show (2:ℝ)*8=16 by norm_num] at bound
  exact bound

set_option exponentiation.threshold 4096 in
/-- Below 2^2048, the first-eighth certificate omits fewer than 2^1538
unit conjugate pairs for every product of two distinct odd primes. -/
theorem full_width {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [NeZero (p*q)]
    (ne : p≠q) (op : p≠2) (oq : q≠2) (width : p*q<2^2048)
    (T : Finset (ZMod (p*q))) (units : ∀k∈T,IsUnit k)
    (round : pairedTail (p*q/8+1) T<1/2) : T.card<2^1538 := by
  have val:=first_eighth ne op oq T units round
  have w : (p:ℝ)*q < 2^2048 := by exact_mod_cast width
  have s : Real.sqrt ((p:ℝ)*q)<2^1024 := (Real.sqrt_lt' (by positivity)).mpr (by
    rw [←pow_mul]
    exact w)
  have prodpos : (0:ℝ)<(p:ℝ)*q := by exact_mod_cast Nat.mul_pos hp.out.pos hq.out.pos
  have bound := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left w (by norm_num : (0:ℝ)<16))
    (Real.sqrt_pos.mpr prodpos)
  have top := mul_lt_mul_of_pos_left s (by positivity : (0:ℝ)<16*2^2048)
  have power : (16:ℝ)*2^2048*2^1024=(2^1538)^2 := by
    rw [show (16:ℝ)=2^4 by norm_num,←pow_mul,←pow_add,←pow_add]
  have sq := (val.trans bound).trans top
  rw [power] at sq
  apply lt_of_not_ge
  intro h
  have mh : (2:ℝ)^1538≤T.card := by exact_mod_cast h
  exact (not_le_of_gt sq) (pow_le_pow_left₀ (by positivity) mh 2)

set_option exponentiation.threshold 4096 in
/-- For exact 2048-bit width, fewer than one in 2^507 of the φ(N)/2
unit conjugate pairs can be omitted from this certificate. -/
theorem full_width_fraction {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [NeZero (p*q)]
    (ne : p≠q) (op : p≠2) (oq : q≠2) (lo : 2^2047≤p*q) (hi : p*q<2^2048)
    (T : Finset (ZMod (p*q))) (units : ∀k∈T,IsUnit k)
    (round : pairedTail (p*q/8+1) T<1/2) : 2^507*T.card<(p*q).totient/2 := by
  have count:=full_width ne op oq hi T units round
  have lower_of {x y : ℕ} (a : 3≤x) (b : 4≤y) : x*y≤2*((x-1)*(y-1)) := by
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le a
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le b
    rw [show 3+i-1=2+i by omega,show 4+j-1=3+j by omega]
    nlinarith only [Nat.zero_le (i*j),Nat.zero_le i,Nat.zero_le j]
  have p3 : 3≤p := by have := hp.out.two_le; omega
  have q3 : 3≤q := by have := hq.out.two_le; omega
  have lower : p*q≤2*((p-1)*(q-1)) := by
    rcases (show 4≤q ∨ 4≤p by omega) with y|x
    · exact lower_of p3 y
    · simpa only [Nat.mul_comm q p,Nat.mul_comm (q-1) (p-1)] using lower_of q3 x
  rw [Nat.totient_mul ((Nat.coprime_primes hp.out hq.out).mpr ne),Nat.totient_prime hp.out,Nat.totient_prime hq.out]
  have pop : 2^2045≤(p-1)*(q-1)/2 := by omega
  apply lt_of_lt_of_le _ pop
  calc
    _ < 2^507*2^1538 := Nat.mul_lt_mul_of_pos_left count (by positivity)
    _ = 2^2045 := by rw [←pow_add]

/-- A bounded example at an inclusive first-eighth endpoint. With one
representative per omitted conjugate pair, at most 131,995 may be omitted. -/
theorem example_1058441 (T : Finset (ZMod (1009*1049))) (units : ∀k∈T, IsUnit k)
    (round : pairedTail (1009*1049/8+1) T<1/2) : T.card≤131995 := by
  letI : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
  letI : Fact (Nat.Prime 1049) := ⟨by norm_num⟩
  have bound:=first_eighth (p:=1009) (q:=1049) (by decide) (by decide) (by decide) T units round
  norm_num only [show (1009:ℝ)*1049=1058441 by norm_num] at bound
  have cap : Real.sqrt 1058441 < (131996:ℝ)^2/(16*1058441) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  by_contra! high
  have h : (131996:ℝ)≤T.card := by exact_mod_cast high
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤131996) h 2
  linarith

end PrimeFactors.RationalPairedJacobiTail
