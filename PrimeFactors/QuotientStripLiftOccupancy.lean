import PrimeFactors.QuotientStripLiftDirections
import PrimeFactors.QuotientStripCollinearPacking
import PrimeFactors.RectangularRowCost

/-!
# Occupancy of a translated box with a fixed odd product suffix

For each first low digit, a fixed product determines the second low digit.
In a digit box with spans `A,B` and `A*B<h`, the lifts in one such class
are collinear. A class with at least `s+1` lifts has a nonzero displacement
with coordinate sizes at most `A/s` and `B/s`. Summing the bounds on the
number of these classes gives the uniform count in `physical`.
-/

namespace PrimeFactors.QuotientStripLiftOccupancy
open Finset QuotientStripLiftDirections
open private PrimeFactors.RectangularRowCost.reciprocal_squares from PrimeFactors.RectangularRowCost

private theorem levels {ι : Type*} (I : Finset ι) (n : ι→ℕ) {A B : ℕ}
    (tail : ∀ s : ℕ, 0<s → (I.filter (fun i => s<n i)).card≤8*(A/s)*(B/s)) :
    (∑ i∈I,n i)≤I.card+40*A*B/3 := by
  classical
  let m := ∑ i∈I, n i
  let extra (i : ι) := n i-1
  let F (j : ℕ) := (I.filter (fun i => j+1<n i)).card
  have repr (i : ι) (im : i∈I) : extra i = ∑ j∈range m, if j+1<n i then (1:ℕ) else 0 := by
    have small : n i≤m := single_le_sum (fun _ _ => Nat.zero_le _) im
    rw [sum_boole]
    have eq : (range m).filter (fun j => j+1<n i) = range (extra i) := by
      ext j
      simp only [mem_filter,mem_range,extra]
      omega
    simp [eq]
  have mass : (∑ i∈I,extra i)=∑ j∈range m,F j := calc
    _ = ∑ i∈I,∑ j∈range m,if j+1<n i then (1:ℕ) else 0 := sum_congr rfl repr
    _ = ∑ j∈range m,∑ i∈I,if j+1<n i then (1:ℕ) else 0 := sum_comm
    _ = _ := by simp only [F,sum_boole,Nat.cast_id]
  have cap (j : ℕ) : F j*(j+1)^2≤8*A*B := calc
    _ ≤ (8*(A/(j+1))*(B/(j+1)))*(j+1)^2 := Nat.mul_le_mul_right _ (tail _ (Nat.succ_pos j))
    _ = 8*((A/(j+1))*(j+1))*((B/(j+1))*(j+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)) (Nat.div_mul_le_self ..)
  have one (j : ℕ) : (F j:ℚ)≤(8*A*B:ℕ)*(1/(j+1:ℕ)^2) := by
    rw [←mul_div_assoc,mul_one]
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast cap j
  have summed : ((∑ j∈range m,F j:ℕ):ℚ)≤(8*A*B:ℕ)*(5/3:ℚ) := by
    push_cast
    calc _ ≤ ∑ j∈range m,(8*(A:ℚ)*B)*(1/(j+1:ℕ)^2) := sum_le_sum fun j _ => by simpa using one j
         _ ≤ _ := by
           rw [←mul_sum]
           exact mul_le_mul_of_nonneg_left (PrimeFactors.RectangularRowCost.reciprocal_squares m) (by positivity)
  have price : (∑ i∈I,extra i)≤40*A*B/3 := by
    rw [mass]
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    push_cast at summed
    exact_mod_cast (show ((∑ j∈range m,F j:ℕ):ℚ)*3≤40*(A:ℚ)*B by
      push_cast
      linarith only [summed])
  have total : (∑ i∈I,n i)≤∑ i∈I,(1+extra i) := sum_le_sum fun i _ => by dsimp [extra]; omega
  rw [sum_add_distrib] at total
  simpa using total.trans (Nat.add_le_add_left price _)

private theorem coord_abs {p q x : ℤ} {A : ℕ} (pl : x≤p) (ph : p≤x+A) (ql : x≤q) (qh : q≤x+A) :
    |p-q|≤A := by rw [abs_le]; omega

private theorem pack {h u v w : ℤ} {A B s : ℕ} (V : Finset Point) (hp : 0<h)
    (ua : IsCoprime h u) (va : IsCoprime h v) (ap : (A:ℤ)<h) (bp : (B:ℤ)<h) (size : (A:ℤ)*B<h)
    (rows : ∀ P∈V, Row h w u v P)
    (window : ∃ x y : ℤ, ∀ P∈V, x≤P.1 ∧ P.1≤x+A ∧ y≤P.2 ∧ P.2≤y+B)
    (sp : 0<s) (many : s<V.card) :
    ∃ P∈V, ∃ Q∈V, P≠Q ∧ (Q.1-P.1).natAbs≤A/s ∧ (Q.2-P.2).natAbs≤B/s := by
  obtain ⟨x,y,bounds⟩ := window
  have line {P Q : Point} (pm : P∈V) (qm : Q∈V) := difference hp.ne' (rows _ pm) (rows _ qm)
  have xspan {P Q : Point} (pm : P∈V) (qm : Q∈V) :=
    coord_abs (bounds P pm).1 (bounds P pm).2.1 (bounds Q qm).1 (bounds Q qm).2.1
  have yspan {P Q : Point} (pm : P∈V) (qm : Q∈V) :=
    coord_abs (bounds P pm).2.2.1 (bounds P pm).2.2.2 (bounds Q qm).2.2.1 (bounds Q qm).2.2.2
  have xi : Set.InjOn Prod.fst (V:Set Point) := by
    intro P pm Q qm eq
    have same : P.1=Q.1 := eq
    have dvd := line pm qm
    rw [same,sub_self,mul_zero,add_zero] at dvd
    have zero := Int.eq_zero_of_abs_lt_dvd (ua.dvd_of_dvd_mul_left dvd) ((yspan qm pm).trans_lt bp)
    exact Prod.ext same (by omega)
  have yi : Set.InjOn Prod.snd (V:Set Point) := by
    intro P pm Q qm eq
    have same : P.2=Q.2 := eq
    have dvd := line pm qm
    rw [same,sub_self,mul_zero,zero_add] at dvd
    have zero := Int.eq_zero_of_abs_lt_dvd (va.dvd_of_dvd_mul_left dvd) ((xspan qm pm).trans_lt ap)
    exact Prod.ext (by omega) same
  have sorted {P Q R : Point} (pm : P∈V) (qm : Q∈V) (rm : R∈V) (pq : P.1≤Q.1) (qr : Q.1≤R.1) :
      (Q.1-P.1)*(R.2-Q.2)-(Q.2-P.2)*(R.1-Q.1)=0 := by
    have right := (abs_le.mp (xspan rm pm)).2
    exact box_collinear ua (line pm qm) (line qm rm) (by omega) (by omega) (by omega)
      (yspan qm pm) (yspan rm qm) size
  have all (P) (pm : P∈V) (Q) (qm : Q∈V) (R) (rm : R∈V) :
      (Q.1-P.1)*(R.2-P.2)=(Q.2-P.2)*(R.1-P.1) := by
    rcases le_total P.1 Q.1 with pq|qp
    · rcases le_total Q.1 R.1 with qr|rq
      · linear_combination sorted pm qm rm pq qr
      · rcases le_total P.1 R.1 with pr|rp
        · linear_combination -sorted pm rm qm pr rq
        · linear_combination sorted rm pm qm rp pq
    · rcases le_total P.1 R.1 with pr|rp
      · linear_combination -sorted qm pm rm qp pr
      · rcases le_total Q.1 R.1 with qr|rq
        · linear_combination sorted qm rm pm qr rp
        · linear_combination -sorted rm qm pm rq qp
  obtain ⟨P,pm,Q,qm,lt,low,_,high⟩ := QuotientStripCollinearPacking.close_displacement
    sp many bounds xi yi all
  exact ⟨P,pm,Q,qm,by rintro rfl; exact lt_irrefl _ lt,low,high⟩

/-- The sum of all digit-fiber sizes. The origin of either digit box and
the companion low digit may vary with the first low digit. -/
theorem digit_occupancy {k A B : ℕ} (w : ℕ) (wo : Odd w) (I : Finset ℕ) (V : ℕ→Finset Point)
    (low : ∀ u∈I, u<2^k ∧ Odd u) (ap : A<2^k) (bp : B<2^k) (size : A*B<2^k)
    (data : ∀ u∈I, ∃ v : ℕ, Odd v ∧ (∀ P∈V u, Row (2^k:ℕ) w u v P) ∧
      ∃ x y : ℤ, ∀ P∈V u, x≤P.1 ∧ P.1≤x+A ∧ y≤P.2 ∧ P.2≤y+B) :
    (∑ u∈I,(V u).card)≤I.card+40*A*B/3 := by
  apply levels
  intro s sp
  apply collision_classes w wo _ ((Nat.div_le_self ..).trans_lt ap) ((Nat.div_le_self ..).trans_lt bp)
  intro u um
  obtain ⟨inI,many⟩ := mem_filter.mp um
  obtain ⟨ul,uo⟩ := low u inI
  obtain ⟨v,vo,rows,win⟩ := data u inI
  have cu : IsCoprime ((2^k:ℕ):ℤ) (u:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (uo.coprime_two_left.pow_left k)
  have cv : IsCoprime ((2^k:ℕ):ℤ) (v:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (vo.coprime_two_left.pow_left k)
  have pos : 0<((2^k:ℕ):ℤ) := by positivity
  obtain ⟨P,pm,Q,qm,ne,d,e⟩ := pack (V u) pos cu cv (by exact_mod_cast ap) (by exact_mod_cast bp)
    (by exact_mod_cast size) rows win sp many
  exact ⟨ul,uo,v,P,Q,ne,rows P pm,rows Q qm,d,e⟩

private def digits (h : ℕ) (z : ℕ×ℕ) : Point := ((z.1/h:ℕ),(z.2/h:ℕ))

private theorem as_row {h w u v : ℕ} {z : ℕ×ℕ} (p : z.1%h=u) (q : z.2%h=v)
    (word : z.1*z.2 ≡ w [MOD h^2]) : Row h w u v (digits h z) := by
  have first : u+h*(z.1/h)=z.1 := p ▸ Nat.mod_add_div ..
  have second : v+h*(z.2/h)=z.2 := q ▸ Nat.mod_add_div ..
  change ((u:ℤ)+h*(z.1/h:ℕ))*((v:ℤ)+h*(z.2/h:ℕ)) ≡ w [ZMOD (h:ℤ)^2]
  rw [←Nat.cast_mul,←Nat.cast_add,←Nat.cast_mul,←Nat.cast_add,first,second,←Nat.cast_mul,←Nat.cast_pow]
  exact Int.natCast_modEq_iff.mpr word

private theorem qbounds {lo H h x : ℕ} (hp : 0<h) (lower : lo≤x) (upper : x<lo+h*H) :
    (lo/h:ℕ)≤x/h ∧ x/h≤lo/h+H := by
  refine ⟨Nat.div_le_div_right lower,?_⟩
  simpa only [Nat.add_mul_div_left _ _ hp] using (Nat.div_le_div_right upper.le : x/h≤(lo+h*H)/h)

private theorem odd_card {h : ℕ} (even : 2∣h) (I : Finset ℕ)
    (low : ∀ u∈I, u<h ∧ Odd u) : I.card≤h/2 := by
  obtain ⟨t,ht⟩ := even
  apply le_trans _ (card_range (h/2)).le
  apply card_le_card_of_injOn (fun u => u/2)
  · intro u um
    have sz := (low u um).1
    apply mem_range.mpr
    omega
  · intro u um v vm eq
    change u/2=v/2 at eq
    have uo := Nat.odd_iff.mp (low u um).2
    have vo := Nat.odd_iff.mp (low v vm).2
    omega

/-- Occupancy of any translated natural-number box of sides hA and hB under
one odd product congruence modulo h². Only distinct integer pairs are counted. -/
theorem physical {k A B w lo hi : ℕ} (kp : 0<k) (wo : Odd w)
    (ap : A<2^k) (bp : B<2^k) (size : A*B<2^k) (T : Finset (ℕ×ℕ))
    (rows : ∀ z∈T, lo≤z.1 ∧ z.1<lo+2^k*A ∧ hi≤z.2 ∧ z.2<hi+2^k*B ∧
      (z.1*z.2)%(2^k)^2=w) : T.card≤2^k/2+40*A*B/3 := by
  classical
  let h := 2^k
  let key := fun z : ℕ×ℕ => z.1%h
  let I := T.image key
  let fiber (u : ℕ) := T.filter (fun z => key z=u)
  let V (u : ℕ) := (fiber u).image (digits h)
  have hp : 0<h := by dsimp [h]; positivity
  have even : 2∣h := dvd_pow_self _ kp.ne'
  have half : h∣h^2 := dvd_pow_self _ (by decide)
  have reduce {z : ℕ×ℕ} (zm : z∈T) : z.1*z.2 ≡ w [MOD h^2] := by
    have eq := (rows z zm).2.2.2.2
    rw [←eq]
    exact (Nat.mod_modEq ..).symm
  have odd {z : ℕ×ℕ} (zm : z∈T) : Odd z.1 ∧ Odd z.2 := by
    have modTwo : (z.1*z.2)%2=w%2 := (reduce zm).of_dvd (even.trans half)
    exact Nat.odd_mul.mp (Nat.odd_iff.mpr (modTwo.trans (Nat.odd_iff.mp wo)))
  have oddMod {n : ℕ} (no : Odd n) : Odd (n%h) :=
    Nat.odd_iff.mpr ((Nat.mod_mod_of_dvd _ even).trans (Nat.odd_iff.mp no))
  have low (u : ℕ) (um : u∈I) : u<h ∧ Odd u := by
    obtain ⟨t,tm,rfl⟩ := mem_image.mp um
    exact ⟨Nat.mod_lt _ hp,oddMod (odd tm).1⟩
  have companion {P Q : ℕ×ℕ} (pm : P∈T) (qm : Q∈T) (same : key P=key Q) : P.2%h=Q.2%h := by
    have agree : P.1 ≡ Q.1 [MOD h] := same
    have word := ((reduce pm).of_dvd half).trans ((reduce qm).of_dvd half).symm
    exact Nat.ModEq.cancel_left_of_coprime ((odd qm).1.coprime_two_left.pow_left k)
      ((agree.symm.mul_right P.2).trans word)
  have per (u : ℕ) : (fiber u).card=(V u).card := by
    apply (card_image_of_injOn (s:=fiber u) (f:=digits h) ?_).symm
    intro P pm Q qm eq
    obtain ⟨pIn,pk⟩ := mem_filter.mp pm
    obtain ⟨qIn,qk⟩ := mem_filter.mp qm
    have same := pk.trans qk.symm
    have py := companion pIn qIn same
    have px : P.1%h=Q.1%h := same
    have qx : P.1/h=Q.1/h := by
      have z : (↑(P.1/h):ℤ)=↑(Q.1/h) := congrArg Prod.fst eq
      exact_mod_cast z
    have qy : P.2/h=Q.2/h := by
      have z : (↑(P.2/h):ℤ)=↑(Q.2/h) := congrArg Prod.snd eq
      exact_mod_cast z
    apply Prod.ext
    · rw [←Nat.mod_add_div P.1 h,px,qx,Nat.mod_add_div]
    · rw [←Nat.mod_add_div P.2 h,py,qy,Nat.mod_add_div]
  have geometric (u : ℕ) (um : u∈I) : ∃ v : ℕ, Odd v ∧
      (∀ P∈V u, Row h w u v P) ∧
      ∃ x y : ℤ, ∀ P∈V u, x≤P.1 ∧ P.1≤x+A ∧ y≤P.2 ∧ P.2≤y+B := by
    obtain ⟨t,tm,tk⟩ := mem_image.mp um
    refine ⟨t.2%h,oddMod (odd tm).2,?_,(lo/h:ℕ),(hi/h:ℕ),?_⟩
    · intro P pm
      obtain ⟨z,zm,rfl⟩ := mem_image.mp pm
      obtain ⟨zx,zk⟩ := mem_filter.mp zm
      exact as_row zk (companion zx tm (zk.trans tk.symm)) (reduce zx)
    · intro P pm
      obtain ⟨z,zm,rfl⟩ := mem_image.mp pm
      obtain ⟨l1,h1,l2,h2,_⟩ := rows z (mem_filter.mp zm).1
      obtain ⟨xl,xh⟩ := qbounds hp l1 h1
      obtain ⟨yl,yh⟩ := qbounds hp l2 h2
      change (↑(lo/h):ℤ)≤↑(z.1/h) ∧ ↑(z.1/h)≤(↑(lo/h):ℤ)+A ∧
        (↑(hi/h):ℤ)≤↑(z.2/h) ∧ ↑(z.2/h)≤(↑(hi/h):ℤ)+B
      exact_mod_cast And.intro xl (And.intro xh (And.intro yl yh))
  have partition := card_eq_sum_card_fiberwise (s:=T) (t:=I) (f:=key) (fun z zm => mem_image_of_mem _ zm)
  calc T.card = ∑ u∈I,(fiber u).card := partition
       _ = ∑ u∈I,(V u).card := sum_congr rfl fun u _ => per u
       _ ≤ I.card+40*A*B/3 := digit_occupancy w wo I V low ap bp size geometric
       _ ≤ h/2+40*A*B/3 := Nat.add_le_add_right (odd_card even I low) _

set_option exponentiation.threshold 4096 in
/-- The specialization to a 512-bit product suffix allows any box with the
stated horizontal and vertical side lengths and any natural origin. -/
theorem physical_512 {w a b : ℕ} (wo : Odd w) (T : Finset (ℕ×ℕ))
    (rows : ∀ z∈T, a≤z.1 ∧ z.1<a+3*2^380 ∧ b≤z.2 ∧ z.2<b+4*2^380 ∧
      (z.1*z.2)%2^512=w) :
    T.card≤9*2^253 := by
  apply le_trans _ (by decide +kernel : 2^256/2+40*(3*2^124)*(4*2^124)/3≤9*2^253)
  apply physical (k:=256) (lo:=a) (hi:=b) (by decide) wo (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  intro z zm
  simpa only [show 2^256*(3*2^124)=(3:ℕ)*2^380 by decide +kernel,
    show 2^256*(4*2^124)=(4:ℕ)*2^380 by decide +kernel,
    show ((2:ℕ)^256)^2=2^512 by decide +kernel] using rows z zm

end PrimeFactors.QuotientStripLiftOccupancy
