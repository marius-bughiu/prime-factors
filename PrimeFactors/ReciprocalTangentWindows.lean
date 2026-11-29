import PrimeFactors.GroupedDivisorPrefix

/-! One-sided intervals at rational tangencies of the reciprocal curve.
The center, the width condition, and the crossing depend only on the cutoff
and the chosen slope. Two affine floor evaluations provide the exact mass. -/

namespace PrimeFactors.ReciprocalTangentWindows

open Finset ReciprocalFloorMoments

/-- The integer immediately below the real tangency at sqrt(qD/p). -/
def center (D p q : ℕ) := ((q*D)/p).sqrt

theorem center_spec (D q : ℕ) {p : ℕ} (pp : 0<p) :
    p*(center D p q)^2 ≤ q*D ∧ q*D < p*(center D p q+1)^2 := by
  constructor
  · rw [Nat.mul_comm p]
    exact (Nat.le_div_iff_mul_le pp).mp (Nat.sqrt_le' _)
  · rw [Nat.mul_comm p]
    exact (Nat.div_lt_iff_lt_mul pp).mp (Nat.lt_succ_sqrt' _)

/-- Integer part of the excess over the line through the tangency center. -/
def excess (p H E j : ℕ) := (E+p*j^2)/(H-j)

theorem label {D p q H E j : ℕ} (scaled : q*D=p*H^2+E) (valid : j<H) :
    p*(H-j)+(q*D)/(H-j) = 2*p*H+excess p H E j := by
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le valid.le
  have xp : 0<x := by omega
  have diff : H-j=x := by omega
  have id : q*D = (E+p*j^2)+x*(p*(H+j)) := by rw [scaled,hx]; ring
  rw [id,excess,diff,Nat.add_mul_div_left _ _ xp,hx]
  ring

theorem threshold {p H E j : ℕ} (valid : j<H) (k : ℕ) :
    excess p H E j < k ↔ p*j^2+k*j+E < k*H := by
  rw [excess,Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt valid)]
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le valid.le
  have diff : H-j=x := by omega
  rw [diff,hx,Nat.mul_add]
  omega

theorem two {p H E j : ℕ} (valid : j<H)
    (width : p*j^2+(E/H+2)*j<H) :
    E/H ≤ excess p H E j ∧ excess p H E j ≤ E/H+1 := by
  have hp : 0<H := Nat.zero_lt_of_lt valid
  have a : E/H ≤ (E+p*j^2)/H := Nat.div_le_div_right (Nat.le_add_right ..)
  refine ⟨a.trans (Nat.div_le_div_left (Nat.sub_le ..) (Nat.sub_pos_of_lt valid)),?_⟩
  have room : E < (E/H+1)*H := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have h := (threshold (p:=p) (E:=E) valid (E/H+2)).mpr
    (show p*j^2+(E/H+2)*j+E < (E/H+2)*H by
      simp only [Nat.add_mul,Nat.one_mul,Nat.two_mul] at room width ⊢
      omega)
  omega

theorem inverse {p H E j : ℕ} (pp : 0<p) (valid : j<H) (k : ℕ) :
    excess p H E j < k ↔ E < k*H ∧ 2*p*j+k ≤ (k^2+4*p*(k*H-E-1)).sqrt := by
  rw [threshold valid,Nat.le_sqrt']
  by_cases room : E<k*H
  · have h : k*H-E-1+(E+1)=k*H := by omega
    have eq : (2*p*j+k)^2 = k^2+4*p*(p*j^2+k*j) := by ring
    rw [eq,Nat.add_le_add_iff_left]
    have cancel (a b : ℕ) : 4*p*a ≤ 4*p*b ↔ a≤b :=
      ⟨fun h => Nat.le_of_mul_le_mul_left h (by omega), Nat.mul_le_mul_left _⟩
    rw [cancel]
    omega
  · simp [room]
    omega

/-- Number of offsets in [0,J) below level k, using one integer square root. -/
def before (p H E J k : ℕ) :=
  let s := (k^2+4*p*(k*H-E-1)).sqrt
  if E<k*H ∧ k≤s then min J ((s-k)/(2*p)+1) else 0

theorem before_le (p H E J k : ℕ) : before p H E J k ≤ J := by
  unfold before; dsimp only; split
  · exact min_le_left ..
  · omega

theorem crossing {p H E j J : ℕ} (pp : 0<p) (band : j<J) (valid : j<H) (k : ℕ) :
    excess p H E j < k ↔ j<before p H E J k := by
  rw [inverse pp valid]
  unfold before; dsimp only
  split
  · rename_i ok
    rw [lt_min_iff]
    have prod : 0<2*p := by omega
    have step (s : ℕ) (sk : k≤s) : 2*p*j+k≤s ↔ j<(s-k)/(2*p)+1 := by
      rw [Nat.lt_succ_iff,Nat.le_div_iff_mul_le prod,Nat.mul_comm j]
      omega
    rw [step _ ok.2]
    tauto
  · omega

/-- Sum on one increasing-x piece with a specified rational shear level. -/
def piece (p q level left n : ℕ) :=
  blockMass left n (evaluate n (-(p:ℤ)) ((level:ℤ)-p*left) q)

/-- Exactly two signed affine-floor evaluations recover the sum of all doubled
folded rows, even when one of the two runs is empty. The lower level occurs
at the right end of the window. -/
theorem mass {D p q H E J : ℕ} (pp : 0<p) (qp : 0<q) (fit : J≤H)
    (scaled : q*D=p*H^2+E) (width : ∀ j<J, p*j^2+(E/H+2)*j<H) :
    let b := E/H
    let m := before p H E J (b+1)
    let A := H+1-J
    (∑ i ∈ range J, twiceRow ((A:ℤ)+i) (D/(A+i) : ℕ)) =
      piece p q (2*p*H+b+1) A (J-m) + piece p q (2*p*H+b) (A+(J-m)) m := by
  let b := E/H
  let m := before p H E J (b+1)
  let A := H+1-J
  change (∑ i ∈ range J, twiceRow ((A:ℤ)+i) (D/(A+i) : ℕ)) = _
  have cut : m≤J := before_le ..
  have left (i : ℕ) (ii : i<J) :
      p*(A+i)+(q*D)/(A+i) = 2*p*H+b+(if i<J-m then 1 else 0) := by
    let j := J-1-i
    have jj : j<J := by dsimp [j]; omega
    have hj : j<H := by omega
    have x : H-j=A+i := by dsimp [j,A]; omega
    have bounds := two hj (width j jj)
    have hits := crossing (E:=E) pp jj hj (b+1)
    have lab := label scaled hj
    rw [x] at lab
    change b≤_ ∧ _≤b+1 at bounds
    change _<b+1 ↔ j<m at hits
    have changeSide : (j<m) ↔ ¬ i<J-m := by dsimp [j]; omega
    rw [lab]
    split <;> omega
  have high := GroupedDivisorPrefix.run (D:=D) (p:=p) (K:=2*p*H+b+1) (left:=A) (n:=J-m)
    qp (by
      intro i hi
      simpa [hi] using (left i (by omega)).symm)
  have low := GroupedDivisorPrefix.run (D:=D) (p:=p) (K:=2*p*H+b) (left:=A+(J-m)) (n:=m)
    qp (by
      intro i hi
      have skip : ¬ J-m+i<J-m := by omega
      simpa [skip,Nat.add_assoc] using (left (J-m+i) (by omega)).symm)
  change _ = piece p q _ A (J-m) + piece p q _ (A+(J-m)) m
  unfold piece
  rw [high,low]
  calc
    _ = ∑ i ∈ range ((J-m)+m), twiceRow ((A:ℤ)+i) (D/(A+i) : ℕ) := by rw [Nat.sub_add_cancel cut]
    _ = _ := by rw [sum_range_add]; push_cast; simp [Nat.add_assoc,add_assoc]


/-- A width chosen without knowing the residue E works whenever p≤H and the
public upper bound on its quadratic drift fits in one level. -/
theorem uniform_width {D p q J : ℕ} (pp : 0<p)
    (centerLarge : p≤center D p q)
    (allow : p*J^2+(2*p+2)*J < center D p q) :
    let H := center D p q
    let E := q*D-p*H^2
    q*D=p*H^2+E ∧ ∀ j<J, p*j^2+(E/H+2)*j<H := by
  let H := center D p q
  let E := q*D-p*H^2
  obtain ⟨below,above⟩ := center_spec D q pp
  change p*H^2≤_ at below
  change _<p*(H+1)^2 at above
  have exactE : q*D=p*H^2+E := (Nat.add_sub_of_le below).symm
  have hp : 0<H := pp.trans_le centerLarge
  have room : E < (2*p+1)*H := by
    change p≤H at centerLarge
    nlinarith only [exactE,above,centerLarge]
  have eb := (Nat.div_lt_iff_lt_mul hp).mpr room
  refine ⟨exactE,fun j hj => ?_⟩
  exact (Nat.add_le_add (Nat.mul_le_mul_left p (Nat.pow_le_pow_left hj.le 2))
    (Nat.mul_le_mul (by omega : E/H+2≤2*p+2) hj.le)).trans_lt allow

/-- A finite superset of the rows admitted by the one-level width test.
Keeping unreduced slopes in the menu only increases the resulting bound. -/
noncomputable def envelope (D p q : ℕ) (span : ℕ := 1) : Finset ℕ :=
  (range ((span*D.sqrt/q).sqrt+1)).image (fun j => center D p q-j)

theorem in_envelope {D p q E j : ℕ} (qp : 0<q) (slope : q≤p)
    (width : p*j^2+(E/center D p q+2)*j < center D p q) :
    center D p q-j ∈ envelope D p q := by
  have upper : center D p q ≤ D.sqrt :=
    Nat.sqrt_le_sqrt (Nat.div_le_of_le_mul (Nat.mul_le_mul_right D slope))
  have bound : j^2 ≤ D.sqrt/q := (Nat.le_div_iff_mul_le qp).mpr
    (calc
      j^2*q ≤ p*j^2 := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right (j^2) slope
      _ ≤ D.sqrt := by omega)
  apply mem_image.mpr
  exact ⟨j,by simpa using Nat.lt_succ_of_le (Nat.le_sqrt'.mpr bound),rfl⟩

/-- A necessary width bound for every actual excess at most k levels above its
initial value. The radius applies even if the sufficient width test fails. -/
theorem actual_envelope {D p q E j k : ℕ} (qp : 0<q) (slope : q≤p)
    (valid : j<center D p q)
    (few : excess p (center D p q) E j ≤ E/(center D p q)+k) :
    center D p q-j ∈ envelope D p q (k+1) := by
  let H := center D p q
  have upper : H≤D.sqrt :=
    Nat.sqrt_le_sqrt (Nat.div_le_of_le_mul (Nat.mul_le_mul_right D slope))
  have room := (threshold valid (E/H+k+1)).mp (Nat.lt_succ_of_le few)
  have initial : (E/H)*H≤E := Nat.div_mul_le_self ..
  change p*j^2+(E/H+k+1)*j+E < (E/H+k+1)*H at room
  have curved : p*j^2 < (k+1)*H := by
    simp only [Nat.add_mul,Nat.one_mul] at room ⊢
    omega
  have bound : j^2 ≤ (k+1)*D.sqrt/q := (Nat.le_div_iff_mul_le qp).mpr
    (calc
      j^2*q ≤ p*j^2 := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right (j^2) slope
      _ ≤ (k+1)*D.sqrt := curved.le.trans (Nat.mul_le_mul_left _ upper))
  exact mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt'.mpr bound)),rfl⟩

/-- All envelopes at slopes p/q between 1 and 2, with denominator at most Q. -/
noncomputable def menu (D Q : ℕ) (span : ℕ := 1) : Finset ℕ :=
  (Icc 1 Q).biUnion fun q => (Icc q (2*q)).biUnion fun p => envelope D p q span

/-- Even the enlarged menu covers at most this many distinct coordinates.
The square-root term is of order D^(1/4)*Q^(1/2) before multiplication by Q. -/
theorem menu_card (D Q : ℕ) (span : ℕ := 1) :
    (menu D Q span).card ≤ 2*Q*((span*D.sqrt*Q).sqrt+Q) := by
  have per (q : ℕ) (hq : q∈Icc 1 Q) :
      ((Icc q (2*q)).biUnion fun p => envelope D p q span).card ≤ 2*((span*D.sqrt*Q).sqrt+Q) := by
    obtain ⟨qp,cap⟩ := mem_Icc.mp hq
    let r := (span*D.sqrt/q).sqrt
    have square : r^2*q ≤ span*D.sqrt := (Nat.le_div_iff_mul_le qp).mp (Nat.sqrt_le' _)
    have prod : q*r ≤ (span*D.sqrt*Q).sqrt := Nat.le_sqrt'.mpr (calc
      (q*r)^2 = (r^2*q)*q := by ring
      _ ≤ span*D.sqrt*Q := Nat.mul_le_mul square cap)
    have count : (Icc q (2*q)).card = q+1 := by rw [Nat.card_Icc]; omega
    calc
      _ ≤ ∑ p ∈ Icc q (2*q), (envelope D p q span).card := card_biUnion_le
      _ ≤ ∑ _ ∈ Icc q (2*q), (r+1) := sum_le_sum fun p _ => by
        simpa [envelope,r] using (card_image_le (f:=fun j => center D p q-j)
          (s:=range (r+1)))
      _ = (q+1)*(r+1) := by simp [count]
      _ ≤ (2*q)*(r+1) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2*((span*D.sqrt*Q).sqrt+Q) := by nlinarith only [prod,cap]
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, ((Icc q (2*q)).biUnion fun p => envelope D p q span).card := card_biUnion_le
    _ ≤ ∑ _ ∈ Icc 1 Q, 2*((span*D.sqrt*Q).sqrt+Q) := sum_le_sum per
    _ = _ := by simp [Nat.card_Icc]; ring

set_option exponentiation.threshold 8192 in
/-- At every cutoff below 2^2048, even all denominators through 2^128 cover
fewer than 2^706 folded coordinates with the actual excess at most two integer
levels above its initial value. The envelope also includes excesses below two. -/
theorem full_size_menu {D : ℕ} (cap : D < 2^2048) :
    (menu D (2^128) 3).card < 2^706 := by
  have h : D.sqrt<2^1024 := Nat.sqrt_lt.mpr
    (cap.trans_le (by decide +kernel : 2^2048 ≤ 2^1024*2^1024))
  have prod := Nat.mul_le_mul_right (2^128) (Nat.mul_le_mul_left 3 h.le)
  have sq : (3*D.sqrt*2^128).sqrt ≤ 7*2^574 := by
    have next : (3*D.sqrt*2^128).sqrt < 7*2^574+1 := Nat.sqrt_lt.mpr
      (prod.trans_lt (by decide +kernel : 3*2^1024*2^128 < (7*2^574+1)*(7*2^574+1)))
    omega
  exact (menu_card D (2^128) 3).trans_lt
    ((Nat.mul_le_mul_left _ (Nat.add_le_add_right sq _)).trans_lt
      (by decide +kernel : 2*2^128*(7*2^574+2^128)<2^706))

/-- A certificate for an entire interval, using only the endpoint squares. -/
private theorem location {D p q lo hi J : ℕ} (pp : 0<p)
    (lower : p*(lo+J)^2≤q*D) (upper : q*D<p*hi^2) :
    lo+J≤center D p q ∧ center D p q<hi := by
  constructor
  · exact Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le pp).mpr (by simpa [Nat.mul_comm] using lower))
  · apply Nat.sqrt_lt.mpr
    apply (Nat.div_lt_iff_lt_mul pp).mpr
    simpa [Nat.mul_comm,pow_two] using upper

/-- Three disjoint bands of candidate coordinates, in units of 2^1018. -/
noncomputable def sites : Finset (ℕ × ℕ × ℕ) := {(5,40,42),(6,36,38),(7,34,35)}

set_option exponentiation.threshold 8192 in
/-- Each site supplies 2^510 consecutive coordinates on the indicated full-size
input range. Both coordinates of a potential factor pair are genuinely 1024-bit.
The denominator is 4, hence each of the two moment evaluations has at most
seven calls by the public denominator-depth bound. -/
theorem full_size_sites {D p lo hi : ℕ} (size : 2^2047≤D) (cap : D≤33*2^2042)
    (site : (p,lo,hi)∈sites) :
    let H := center D p 4
    let E := 4*D-p*H^2
    let J := 2^510
    0<p ∧ J≤H ∧ 4*D=p*H^2+E ∧
    ∀ j<J, p*j^2+(E/H+2)*j<H ∧ lo*2^1018≤H-j ∧ H-j<hi*2^1018 ∧
      2^1023≤H-j ∧ H-j<2^1024 ∧ 2^1023≤D/(H-j) ∧ D/(H-j)<2^1024 := by
  let H := center D p 4
  let E := 4*D-p*H^2
  let J := 2^510
  have choices : (p=5 ∧ lo=40 ∧ hi=42) ∨ (p=6 ∧ lo=36 ∧ hi=38) ∨
      (p=7 ∧ lo=34 ∧ hi=35) := by simpa [sites,Prod.ext_iff] using site
  have check : 0<p ∧ p≤7 ∧ 34≤lo ∧ hi≤42 ∧
      p*(lo*2^1018+J)^2 ≤ 4*2^2047 ∧ 4*(33*2^2042)<p*(hi*2^1018)^2 := by
    rcases choices with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide +kernel
  obtain ⟨pp,p7,l34,h42,lower,upper⟩ := check
  obtain ⟨atleast,below⟩ := location pp (lower.trans (Nat.mul_le_mul_left 4 size))
    ((Nat.mul_le_mul_left 4 cap).trans_lt upper)
  change _≤H at atleast
  change H<_ at below
  obtain ⟨hs,hs'⟩ := center_spec D 4 pp
  change p*H^2≤_ at hs
  change _<p*(H+1)^2 at hs'
  have exactE : 4*D=p*H^2+E := (Nat.add_sub_of_le hs).symm
  have small : 34*2^1018≤H := (Nat.mul_le_mul_right _ l34).trans (by omega)
  have seven : 7≤H := (by decide +kernel : 7≤34*2^1018).trans small
  have Hp : 0<H := by omega
  have bp : E/H≤2*p := by
    have l : E<2*p*H+p := by nlinarith only [hs',exactE]
    have bound : E<(2*p+1)*H := by nlinarith only [l,p7,seven]
    have v := (Nat.div_lt_iff_lt_mul Hp).mpr bound
    omega
  refine ⟨pp,by omega,exactE,fun j hj => ?_⟩
  change j<J at hj
  have lo' : lo*2^1018 ≤ H-j := by omega
  have xl : 34*2^1018 ≤ H-j := (Nat.mul_le_mul_right _ l34).trans lo'
  have xh : H-j <42*2^1018 := (Nat.sub_le ..).trans_lt (below.trans_le (Nat.mul_le_mul_right _ h42))
  have xp : 0<H-j := lt_of_lt_of_le (by decide +kernel : 0<34*2^1018) xl
  have width : p*j^2+(E/H+2)*j<H := calc
    _ ≤ 7*J^2+16*J := Nat.add_le_add (Nat.mul_le_mul p7 (Nat.pow_le_pow_left hj.le 2))
      (Nat.mul_le_mul (by omega) hj.le)
    _ < 34*2^1018 := by decide +kernel
    _ ≤ H := small
  refine ⟨width,lo',(Nat.sub_le ..).trans_lt below,
    (by decide +kernel : 2^1023≤34*2^1018).trans xl,
    xh.trans_le (by decide +kernel : 42*2^1018≤2^1024),?_,?_⟩
  · apply (Nat.le_div_iff_mul_le xp).mpr
    exact ((Nat.mul_le_mul_left _ xh.le).trans (by decide +kernel : 2^1023*(42*2^1018)≤2^2047)).trans size
  · apply (Nat.div_lt_iff_lt_mul xp).mpr
    exact cap.trans_lt ((by decide +kernel : 33*2^2042<2^1024*(34*2^1018)).trans_le
      (Nat.mul_le_mul_left _ xl))



/-- The actual row coordinates in one of the three full-size windows. -/
noncomputable def siteRows (D p : ℕ) := (range (2^510)).image (fun j => center D p 4-j)

set_option exponentiation.threshold 8192 in
/-- The three weighted windows cover this many distinct balanced coordinates
on every input in the displayed range, with no double counting. -/
theorem three_card {D : ℕ} (size : 2^2047≤D) (cap : D≤33*2^2042) :
    (siteRows D 5 ∪ siteRows D 6 ∪ siteRows D 7).card = 3*2^510 := by
  have atSite {p lo hi : ℕ} (s : (p,lo,hi)∈sites) :
      (siteRows D p).card=2^510 ∧ ∀ x ∈ siteRows D p, lo*2^1018≤x ∧ x<hi*2^1018 := by
    obtain ⟨_,room,_,each⟩ := full_size_sites size cap s
    constructor
    · rw [siteRows,card_image_of_injOn,card_range]
      intro a ha b hb eq
      change center D p 4-a = center D p 4-b at eq
      have a' := mem_range.mp ha
      have b' := mem_range.mp hb
      omega
    · intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact ⟨(each j (mem_range.mp hj)).2.1,(each j (mem_range.mp hj)).2.2.1⟩
  obtain ⟨a,xa⟩ := atSite (by decide +kernel : (5,40,42)∈sites)
  obtain ⟨b,xb⟩ := atSite (by decide +kernel : (6,36,38)∈sites)
  obtain ⟨c,xc⟩ := atSite (by decide +kernel : (7,34,35)∈sites)
  have ab : Disjoint (siteRows D 5) (siteRows D 6) := disjoint_left.mpr fun _ h k =>
    (not_lt_of_ge ((Nat.mul_le_mul_right _ (by decide : 38≤40)).trans (xa _ h).1)) (xb _ k).2
  have ac : Disjoint (siteRows D 5) (siteRows D 7) := disjoint_left.mpr fun _ h k =>
    (not_lt_of_ge ((Nat.mul_le_mul_right _ (by decide : 35≤40)).trans (xa _ h).1)) (xc _ k).2
  have bc : Disjoint (siteRows D 6) (siteRows D 7) := disjoint_left.mpr fun _ h k =>
    (not_lt_of_ge ((Nat.mul_le_mul_right _ (by decide : 35≤36)).trans (xb _ h).1)) (xc _ k).2
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ac,bc⟩),card_union_of_disjoint ab,a,b,c]
  ring

end PrimeFactors.ReciprocalTangentWindows
