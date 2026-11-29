import PrimeFactors.PlusGridAffineLifts

/-! # Affine relations on the projected grid bits

At each finer modulus the positive-square sites consist of the old
sites and their reflections. This recursively orders all coordinates.
A weighted parity constant on every pair in a fixed square product
class has zero coefficient at every site. -/

namespace PrimeFactors.PlusGridAffineSpan

open HalfIndicatorKernel JacobiResidueLift
open PlusGridAffineLifts DyadicParityLaneCollapse
open private PrimeFactors.JacobiResidueLift.odd_cast from PrimeFactors.JacobiResidueLift

abbrev width (d : ℕ) := 8*2^d

private theorem width_succ (d : ℕ) : width (d+1)=2*width d := by
  simp [width,pow_succ]; ring

private theorem four_width (d : ℕ) : 4∣width d := ⟨2*2^d, by dsimp [width]; ring⟩

/-- Weighted sum on the positive-square sites in the lower half period.
The two child positions of b at width 2h are b and h−b. -/
noncomputable def weighted : (d : ℕ) → (ℕ → Bit) → (ℕ → Bit) → Bit
  | 0, w, f => w 0*f 1
  | d+1, w, f => weighted d (fun i => w (2*i)) f +
      weighted d (fun i => w (2*i+1)) (fun b => f (width d-b))

private theorem congr_read (d : ℕ) (w : ℕ → Bit) {f g : ℕ → Bit}
    (eq : ∀ b, b<width d/2 → (b%8=1 ∨ b%8=7) → f b=g b) :
    weighted d w f=weighted d w g := by
  induction d generalizing w f g with
  | zero => simp only [weighted,eq 1 (by decide) (by decide)]
  | succ d ih =>
    have win:=width_succ d
    have pos : 0<2^d := by positivity
    have eight : width d%8=0 := by simp [width]
    simp only [weighted]
    congr 1
    · apply ih
      intro b bl sel
      exact eq b (by rw [win]; omega) sel
    · apply ih
      intro b bl sel
      apply eq
      · rw [win]; dsimp [width] at *; omega
      · dsimp [width] at *; omega

private theorem add_read (d : ℕ) (w f g : ℕ → Bit) :
    weighted d w (fun i=>f i+g i)=weighted d w f+weighted d w g := by
  induction d generalizing w f g with
  | zero => simp [weighted,mul_add]
  | succ d ih =>
    simp only [weighted,ih]
    abel

private theorem add_weight (d : ℕ) (w v f : ℕ → Bit) :
    weighted d (fun i=>w i+v i) f=weighted d w f+weighted d v f := by
  induction d generalizing w v f with
  | zero => simp [weighted,add_mul]
  | succ d ih =>
    simp only [weighted,ih]
    abel

private theorem zero_read (d : ℕ) (w : ℕ → Bit) : weighted d w (fun _=>0)=0 := by
  have h:=add_read d w (fun _=>0) (fun _=>0)
  simpa only [zero_add,CharTwo.add_self_eq_zero] using h

private theorem constant (d : ℕ) {w : ℕ → Bit} (zero : weighted d w (fun _=>1)=0)
    (s : Bit) : weighted d w (fun _=>s)=0 := by
  fin_cases s
  · exact zero_read ..
  · exact zero

private theorem same_weight (d : ℕ) {w v : ℕ → Bit} (eq : ∀ i<2^d,w i=v i) (f : ℕ → Bit) :
    weighted d w f=weighted d v f := by
  induction d generalizing w v f with
  | zero => simp only [weighted,eq 0 (by decide)]
  | succ d ih =>
    simp only [weighted]
    congr 1 <;> apply ih <;> intro i hi <;> apply eq <;> rw [pow_succ] <;> omega

private theorem fold_read {d p q : ℕ} (op : Odd p) (oq : Odd q) (w : ℕ → Bit) :
    weighted d w (fun b=>raw (2*width d) p q b+raw (2*width d) p q (width d-b)) =
    weighted d w (raw (width d) p q) := by
  apply congr_read
  intro b bl hit
  apply fold (by dsimp [width]; positivity) ((by decide : 2∣4).trans (four_width d)) op oq
    (Nat.odd_iff.mpr (by omega)) (by omega)

private theorem half_reflect {d x b : ℕ} (xo : Odd x) (bo : Odd b) (bl : b<width d/2) :
    half (width d) (width d-b) x=half (width d) b x := by
  simp only [half,Nat.mul_comm _ x]
  exact (complementary_halves (by dsimp [width]; positivity) (four_width d) xo bo
    (show b+(width d-b)=width d by omega)).symm


private theorem siblings (d : ℕ) (w f g v : ℕ → Bit)
    (eq : ∀ b, b<width d/2 → (b%8=1 ∨ b%8=7) →
      f b+g b=v b ∧ f (width d-b)+g (width d-b)=v b) :
    weighted (d+1) w f+weighted (d+1) w g =
      weighted d (fun i=>w (2*i)+w (2*i+1)) v := by
  let l:=fun i=>w (2*i)
  let r:=fun i=>w (2*i+1)
  have left:=congr_read d l (f:=fun b=>f b+g b) (g:=v) (fun b bl sel=>(eq b bl sel).1)
  have right:=congr_read d r (f:=fun b=>f (width d-b)+g (width d-b)) (g:=v)
    (fun b bl sel=>(eq b bl sel).2)
  rw [add_read] at left right
  rw [add_weight]
  simp only [weighted]
  dsimp [l,r] at left right
  linear_combination left+right

/-- A weighted parity is unchanged by the simultaneous one-bit lift. -/
def LiftInvariant (d n : ℕ) (w : ℕ → Bit) : Prop :=
  ∀ p q, Odd p → Odd q → p*q≡n [MOD width (d+1)] →
    weighted (d+1) w (raw (width (d+1)) (p+width d) (q+width d)) =
      weighted (d+1) w (raw (width (d+1)) p q)

private theorem invariant_of_constant {d n : ℕ} {w : ℕ → Bit} {c : Bit}
    (all : ∀ p q, Odd p → Odd q → p*q≡n [MOD width (d+1)] →
      weighted (d+1) w (raw (width (d+1)) p q)=c) : LiftInvariant d n w := by
  intro p q po qo prod
  have evenH : Even (width d):=even_iff_two_dvd.mpr ((by decide : 2∣4).trans (four_width d))
  have fine : (p+width d)*(q+width d)≡n [MOD width (d+1)] := by
    rw [width_succ] at prod ⊢
    exact (common_lift evenH po qo).trans prod
  exact (all _ _ (po.add_even evenH) (qo.add_even evenH) fine).trans (all p q po qo prod).symm

private theorem sibling_zero {d n : ℕ} {w : ℕ → Bit} (inv : LiftInvariant d n w)
    {p q : ℕ} (po : Odd p) (qo : Odd q) (prod : p*q≡n [MOD 2*width d]) :
    weighted d (fun i=>w (2*i)+w (2*i+1))
      (fun b=>(((p+q+width d)/2:ℕ):Bit)+(half (width d) b p:Bit)+(half (width d) b q:Bit))=0 := by
  let h:=width d
  have evenH : Even h:=even_iff_two_dvd.mpr ((by decide : 2∣4).trans (four_width d))
  have lp : 0<h:=by dsimp [h,width]; positivity
  have diff:=lift_difference lp evenH po qo
  unfold LiftInvariant at inv
  rw [width_succ] at inv
  have agree:=inv p q po qo prod
  have delta:=siblings d w (raw (2*h) (p+h) (q+h)) (raw (2*h) p q)
    (fun i=>(((p+q+h)/2:ℕ):Bit)+(half h i p:Bit)+(half h i q:Bit)) (by
      intro i il sel
      have io:=Nat.odd_iff.mpr (show i%2=1 by omega)
      have h8 : h%8=0:=by simp [h,width]
      have bound : i<h := by change i<h/2 at il; omega
      have ro:=Nat.odd_iff.mpr (show (h-i)%2=1 by omega)
      exact ⟨diff i io,by rw [diff (h-i) ro,half_reflect po io il,half_reflect qo io il]⟩)
  rw [←delta,agree,CharTwo.add_self_eq_zero]

private theorem siblings_of_coarse {d n : ℕ} (one : n%8=1) (w : ℕ → Bit) (inv : LiftInvariant d n w)
    (ih : ∀ (v : ℕ → Bit) (c : Bit), (∀ p q, Odd p → Odd q → p*q≡n [MOD width d] →
      weighted d v (raw (width d) p q)=c) → (∀ i<2^d,v i=0) ∧ c=0) :
    ∀ i<2^d, w (2*i)=w (2*i+1) := by
  let h:=width d
  let l:=fun i=>w (2*i)
  let r:=fun i=>w (2*i+1)
  let v:=fun i=>l i+r i
  let W:=weighted d v
  have lp : 0<h:=by dsimp [h,width]; positivity
  have four : 4∣h:=four_width d
  have two : 2∣h:=(by decide : 2∣4).trans four
  have fine : 2*h=2^(d+4) := by dsimp [h,width]; rw [pow_add]; ring
  obtain ⟨x,xx⟩:=root one (d+4)
  rw [←fine] at xx
  have xo : Odd x := by
    have := xx.of_dvd (two.trans (dvd_mul_left h 2))
    change (x*x)%2=n%2 at this
    rw [Nat.mul_mod] at this
    rw [Nat.odd_iff]
    rcases Nat.mod_two_eq_zero_or_one x with even | odd
    · rw [even] at this; omega
    · exact odd
  have erase : W (fun _=>1)=0 := by
    have z:=sibling_zero inv xo xo xx
    have odd : Odd ((x+x+h)/2) := by
      obtain ⟨k,hk⟩:=four
      have := Nat.odd_iff.mp xo
      rw [Nat.odd_iff,hk]; omega
    change weighted d v (fun b=>(((x+x+h)/2:ℕ):Bit)+(half h b x:Bit)+(half h b x:Bit))=0 at z
    simpa only [PrimeFactors.JacobiResidueLift.odd_cast odd,add_assoc (1:Bit),CharTwo.add_self_eq_zero,add_zero] using z
  have coarse (p q : ℕ) (po : Odd p) (qo : Odd q) (prod : p*q≡n [MOD h]) :
      W (raw h p q)=W (fun b=>(half h b (n%h):Bit)) := by
    obtain ⟨Q,refineQ,prodQ⟩:=lift_pair po prod
    have Qodd:=Nat.odd_iff.mpr (Eq.trans (refineQ.of_dvd two).symm (Nat.odd_iff.mp qo))
    have reduced (b : ℕ) : raw h p q b=raw h p Q b := by
      have u:=reduce_factors lp two po qo b
      have v':=reduce_factors lp two po Qodd b
      change q%h=Q%h at refineQ
      rw [refineQ] at u
      exact (ZMod.natCast_eq_natCast_iff ..).mpr (u.trans v'.symm)
    have zero:=sibling_zero inv po Qodd prodQ
    have cz:=constant d erase ((((p+Q+h)/2:ℕ):Bit))
    have z : weighted d v (fun b=>(half h b p:Bit)+(half h b Q:Bit))=0 := by
      change weighted d v (fun b=>(((p+Q+h)/2:ℕ):Bit)+(half h b p:Bit)+(half h b Q:Bit))=0 at zero
      rw [add_read,add_read,cz,zero_add] at zero
      rw [add_read]
      exact zero
    have PQ : (p*Q)%h=n%h:=prodQ.of_dvd (dvd_mul_left h 2)
    have eq:=congr_read d v (f:=raw h p q)
      (g:=fun b=>(half h b (n%h):Bit)+((p*Q/h:ℕ):Bit)+((half h b p:Bit)+(half h b Q:Bit)))
      (fun b _ sel=>by rw [reduced b,raw,PlusGridParityKernel.split_raw lp p Q b (Nat.odd_iff.mpr (by omega)),PQ]; abel)
    rw [add_read,add_read,constant d erase,z,add_zero,add_zero] at eq
    exact eq
  obtain ⟨weights,_⟩:=ih v _ coarse
  intro i hi
  apply sub_eq_zero.mp
  simpa only [CharTwo.sub_eq_add] using weights i hi

/-- No nonzero binary weighting of the recursively ordered raw parities is
constant across the entire fixed product panel. -/
theorem independent (d n : ℕ) (one : n%8=1) (w : ℕ → Bit) (c : Bit)
    (all : ∀ p q, Odd p → Odd q → p*q≡n [MOD width d] → weighted d w (raw (width d) p q)=c) :
    (∀ i<2^d, w i=0) ∧ c=0 := by
  induction d generalizing w c with
  | zero =>
    have a:=all 1 1 (by decide) (by decide) (by exact one.symm)
    have b:=all 5 5 (by decide) (by decide) (by exact one.symm)
    norm_num [weighted,raw,threeFloors,width] at a b
    simp only [show (3:Bit)=1 by decide,mul_one] at b
    exact ⟨fun i hi=>by rw [show i=0 by simpa using hi]; exact b.trans a.symm,a.symm⟩
  | succ d ih =>
    let h:=width d
    let l:=fun i=>w (2*i)
    let r:=fun i=>w (2*i+1)
    have lp : 0<h:=by dsimp [h,width]; positivity
    have two : 2∣h:=(by decide : 2∣4).trans (four_width d)
    have equal : ∀ i<2^d,l i=r i:=siblings_of_coarse one w (invariant_of_constant all) ih
    have second (p q : ℕ) (po : Odd p) (qo : Odd q) (prod : p*q≡n [MOD h]) :
        weighted d l (raw h p q)=c := by
      obtain ⟨Q,refineQ,prodQ⟩:=lift_pair po prod
      have Qodd:=Nat.odd_iff.mpr (Eq.trans (refineQ.of_dvd two).symm (Nat.odd_iff.mp qo))
      have orig:=all p Q po Qodd (width_succ d ▸ prodQ)
      change weighted d l _+weighted d r _=c at orig
      rw [←same_weight d equal,←add_read] at orig
      rw [width_succ,fold_read po Qodd] at orig
      refine (congr_read d l (fun b _ _=>?_)).trans orig
      have u:=reduce_factors lp two po qo b
      have v':=reduce_factors lp two po Qodd b
      change q%h=Q%h at refineQ
      rw [refineQ] at u
      exact (ZMod.natCast_eq_natCast_iff ..).mpr (u.trans v'.symm)
    obtain ⟨lw,cz⟩:=ih l c second
    refine ⟨?_,cz⟩
    intro i hi
    rw [pow_succ] at hi
    have small : i/2<2^d:=by omega
    rcases (show i=2*(i/2) ∨ i=2*(i/2)+1 by omega) with e|e
    · exact e ▸ lw (i/2) small
    · exact e ▸ ((equal _ small).symm.trans (lw _ small))

/-- A check invariant under every simultaneous lift has equal weights on
every pair of reflected numerator positions. -/
theorem equal_siblings {d n : ℕ} (one : n%8=1) (w : ℕ → Bit) (inv : LiftInvariant d n w) :
    ∀ i<2^d,w (2*i)=w (2*i+1) :=
  siblings_of_coarse one w inv (independent d n one)

end PrimeFactors.PlusGridAffineSpan
