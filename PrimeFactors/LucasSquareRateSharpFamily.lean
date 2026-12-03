import PrimeFactors.LucasSquareRateSharpObstructions

/-! The leading constant for the squared four-neighbor arithmetic mass
is sharp even on entire progressions on which the public menu misses. -/
namespace PrimeFactors.LucasSquareRateSharpFamily

open Finset LucasSquareRateSharpObstructions LucasNeighborConcentration LucasNeighborRateGap LucasRateSquareMenu

private def testPoly (L u v : ℕ) (plus : Bool) : Quadratic :=
  ⟨16*(u:ℤ)*v*L*(L+1),-8*(u:ℤ)*v,(if plus then (u:ℤ)+v else v-u)^2-4*(u:ℤ)*v⟩

private theorem nondeg {L u v : ℕ} (up : 0<u) (ul : u<L) (uv : u≤v) (vu : v≤2*u) (plus : Bool) :
    (testPoly L u v plus).a≠0 ∧ (testPoly L u v plus).disc≠0 := by
  have U : (0:ℤ)<u:=by exact_mod_cast up
  have V : (0:ℤ)<v:=by exact_mod_cast (up.trans_le uv)
  have LP : (0:ℤ)<L:=by exact_mod_cast (up.trans ul)
  have UV : (u:ℤ)≤v:=by exact_mod_cast uv
  have VU : (v:ℤ)≤2*u:=by exact_mod_cast vu
  refine ⟨by dsimp [testPoly];positivity,?_⟩
  let T:ℤ:=if plus then (u:ℤ)+v else v-u
  have calcD : (testPoly L u v plus).disc=
      64*(u:ℤ)*v*(u*v*(2*L+1)^2-L*(L+1)*T^2):=by
    simp only [Quadratic.disc,testPoly,T];ring
  rw [calcD];apply mul_ne_zero (by positivity)
  cases plus with
  | false =>
    change (u:ℤ)*v*(2*L+1)^2-L*(L+1)*(v-u)^2≠0
    have H : ((v:ℤ)-u)^2≤(u:ℤ)*v:=by
      calc _ ≤ (u:ℤ)^2:=pow_le_pow_left₀ (by omega) (by omega) 2
           _ ≤ _ :=by rw [sq];gcongr
    have gap : (L:ℤ)*(L+1)<(2*L+1)^2:=by nlinarith [sq_nonneg (L:ℤ)]
    exact ne_of_gt (sub_pos.mpr (calc (L:ℤ)*(L+1)*(v-u)^2 ≤ L*(L+1)*(u*v):=by gcongr
                                     _ < (u:ℤ)*v*(2*L+1)^2:=by nlinarith only [mul_lt_mul_of_pos_left gap (mul_pos U V)]))
  | true =>
    have diff : L*v≠(L+1)*u:=by
      intro eq
      have dv : L∣u:=by
        have d : L∣L*u+u:=by rw [←Nat.succ_mul,←eq];exact dvd_mul_right .. 
        exact (Nat.dvd_add_right (dvd_mul_right L u)).mp d
      exact (not_le_of_gt ul) (Nat.le_of_dvd up dv)
    have distinct : (L:ℤ)*v-(L+1)*u≠0:=sub_ne_zero.mpr (by exact_mod_cast diff)
    have pos : 0<(L+1:ℤ)*v-L*u:=by nlinarith only [mul_le_mul_of_nonneg_left UV LP.le,V]
    change (u:ℤ)*v*(2*L+1)^2-L*(L+1)*(u+v)^2≠0
    rw [show (u:ℤ)*v*(2*L+1)^2-L*(L+1)*(u+v)^2=
      -((L:ℤ)*v-(L+1)*u)*((L+1)*v-L*u) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr distinct) (ne_of_gt pos)

def left (L h : ℕ) := h*L-1
def right (L h : ℕ) := h*(L+1)
def product (L h : ℕ) := (2*left L h+1)*(2*right L h+1)

private theorem test_value {L h u v : ℕ} (Lp : 0<L) (hp : 0<h) (uv : u≤v) (plus : Bool) :
    (testPoly L u v plus).eval h= (4*u*v*product L h+(if plus then u+v else v-u)^2:ℕ) := by
  have pos : 1≤h*L:=Nat.mul_pos hp Lp
  cases plus <;> simp only [testPoly,Quadratic.eval,product,left,right,Bool.false_eq_true,if_false,if_true]
    <;> push_cast [uv,pos] <;> ring

/-- Each fixed finite menu misses throughout an arithmetic progression in h
on the consecutive-slope family; primality of the two integer forms is separate. -/
theorem missed_progression (k : ℕ) :
    ∃c M : ℕ, 0<c ∧ 0<M ∧ ∀t : ℕ, Misses (product (k+1) (c+M*t)) k := by
  classical
  let E:=((Icc 1 k)×ˢ(Icc 1 (2*k))).filter fun z : ℕ×ℕ=>z.1≤z.2 ∧ z.2≤2*z.1
  let S:=E×ˢ(univ : Finset Bool)
  let F:=fun z : (ℕ×ℕ)×Bool=>testPoly (k+1) z.1.1 z.1.2 z.2
  obtain ⟨c,M,cp,mp,past⟩:=progression (S.toList.map F) (by
    intro f hf;obtain ⟨⟨⟨u,v⟩,s⟩,h,rfl⟩:=List.mem_map.mp hf
    obtain ⟨mem,_⟩:=mem_product.mp (Finset.mem_toList.mp h)
    obtain ⟨box,uv,vu⟩:=mem_filter.mp mem
    obtain ⟨⟨up,uk⟩,_⟩:= (show (1≤u ∧ u≤k) ∧ v∈Icc 1 (2*k) by simpa only [mem_product,mem_Icc] using box)
    exact nondeg (L:=k+1) (u:=u) (v:=v) up (by omega) uv vu s)
  refine ⟨c,M,cp,mp,?_⟩
  intro t u v up uk uv vu
  have atS (s : Bool) : ((u,v),s)∈S:=by
    have b : v∈Icc 1 (2*k):=mem_Icc.mpr ⟨by omega,by omega⟩
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨up,uk⟩,b⟩,uv,vu⟩,mem_univ _⟩
  have blocked (s : Bool) : ¬IsSquare (4*u*v*product (k+1) (c+M*t)+(if s then u+v else v-u)^2) := by
    have h:=past t (F ((u,v),s)) (List.mem_map.mpr ⟨_,Finset.mem_toList.mpr (atS s),rfl⟩)
    rw [show F ((u,v),s)=testPoly (k+1) u v s from rfl,test_value (by omega) (by omega) uv] at h
    rintro ⟨w,hw⟩
    exact h ⟨(w:ℤ),by exact_mod_cast hw⟩
  exact ⟨blocked true,blocked false⟩

/-- This lower bound tends to the upper bound as h increases. -/
theorem approach {L h : ℕ} (Lp : 0<L) (hp : 2≤h) :
    (h-2)*denominator (left L h) (right L h) ≤
      4*L*(L+1)*h*mass (left L h) (right L h) := by
  have prod : 0<h*L:=Nat.mul_pos (by omega) Lp
  have g : cell (left L h) (right L h) true false=h:=by
    simp only [cell,left,right,Bool.toNat_true,Bool.toNat_false,Nat.add_zero,
      Nat.sub_add_cancel prod,Nat.gcd_mul_left]
    rw [show L.gcd (L+1)=1 from Nat.coprime_self_add_right.mpr (by simp),mul_one]
  have low : (h-1)^2≤mass (left L h) (right L h):=by unfold mass;rw [g];omega
  have den : denominator (left L h) (right L h)≤(2*(h*L))*(2*(h*(L+1))):=by
    unfold denominator left right;gcongr <;> omega
  have eg : (h-2)*h≤(h-1)^2:=by
    obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hp
    simp only [Nat.add_sub_cancel_left,show ∀d:ℕ,2+d-1=d+1 by omega]
    nlinarith
  calc (h-2)*denominator (left L h) (right L h) ≤ (h-2)*((2*(h*L))*(2*(h*(L+1)))):=Nat.mul_le_mul_left _ den
       _ = (4*L*(L+1)*h)*((h-2)*h):=by ring
       _ ≤ _ :=Nat.mul_le_mul_left _ (eg.trans low)

/-- The arithmetic rate lies between (h−2)/h and 1 times the certified ceiling
throughout an unbounded progression which passes all the public exclusions. -/
theorem sharp_misses {k : ℕ} (kp : 0<k) :
    ∃c M : ℕ, 0<c ∧ 0<M ∧ ∀t : ℕ,
      let L:=k+1
      let h:=c+M*t
      let a:=left L h
      let b:=right L h
      Misses (product L h) k ∧ 4*L*(L+1)*mass a b<denominator a b ∧
        (h-2)*denominator a b≤4*L*(L+1)*h*mass a b := by
  let L:=k+1
  let K:=256*L^2+4
  have large : 2≤L:=by dsimp only [L];omega
  obtain ⟨c,M,cp,mp,miss⟩:=missed_progression k
  refine ⟨c+M*K,M,by positivity,mp,?_⟩
  intro t
  let h:=c+M*K+M*t
  have floor : K≤h:=by
    have le:=Nat.mul_le_mul_right K (show 1≤M from mp)
    simp only [one_mul] at le
    dsimp only [h];omega
  have H : 256*L^2+4≤h:=floor
  have width : 256*L^3≤left L h:=by
    have prod:=Nat.mul_le_mul_right L H
    rw [show (256*L^2+4)*L=256*L^3+4*L by ring] at prod
    unfold left;omega
  have scaled:=Nat.mul_le_mul_left h large
  have h2 : 2≤h:=by omega
  have order : left L h<right L h:=by unfold left right;rw [show h*(L+1)=h*L+h by ring];omega
  have band : right L h+1≤2*left L h:=by unfold left right;rw [show h*(L+1)=h*L+h by ring];omega
  have ok : Misses (product L h) k:=by
    rw [show h=c+M*(K+t) by dsimp [h];ring];exact miss (K+t)
  exact ⟨ok,LucasSquareRateSharp.arithmetic kp width order band ok,approach (by omega) h2⟩

/-- Selected same-width prime control whose rate is above 99.95 percent
of the upper bound. The square checks themselves require only the product. -/
theorem selected : Nat.Prime 16451 ∧ Nat.Prime 21937 ∧ 16451*21937=360885587 ∧
    mass 8225 10968=7513117 ∧ denominator 8225 10968=360808815 ∧
    1999*360808815<2000*(48*7513117) := by norm_num [mass,cell,denominator,Nat.gcd]

open private nonsquare nonsquare_spec from PrimeFactors.LucasRateSquareMenu

theorem selected_misses : check 360885587 2=true := by
  apply (check_spec ..).mpr
  intro u v up top low high
  interval_cases u <;> interval_cases v <;> constructor <;> apply (nonsquare_spec _).mp <;> norm_num [nonsquare]

end PrimeFactors.LucasSquareRateSharpFamily
