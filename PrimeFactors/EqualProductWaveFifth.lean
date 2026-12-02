import PrimeFactors.SquareWaveDisagreement
import PrimeFactors.SquareWavePhaseSelection

/-! # A uniform one-fifth distance for equal-product positive square waves -/

namespace PrimeFactors.EqualProductWaveFifth

open Finset SquareWaveDisagreement

/-- Approaches two ninths as the coprime base product grows. -/
theorem asymptotic_bound {h k u v : ℕ} (hp : 0<h) (kp : 0<k) (up : 0<u)
    (hk : h.Coprime k) (uv : u.Coprime v) (large : 3≤v) :
    2/9-1/(4*(h:ℚ)*k)≤distance h k u v := by
  obtain ⟨j,small⟩:=SquareWavePhaseSelection.select hp kp hk uv large
  have bound:=transfer hp kp up (by omega : 0<v) hk j
  dsimp only at bound
  have e : (1:ℚ)/(4*h*k)=(1/((h:ℚ)*k))/4 := by ring
  rw [e]; linarith

private theorem large_base {h k u v : ℕ} (hp : 0<h) (kp : 0<k) (up : 0<u)
    (hk : h.Coprime k) (uv : u.Coprime v) (large : 3≤v) (base : 12≤h*k) :
    (1:ℚ)/5≤distance h k u v := by
  apply le_trans _ (asymptotic_bound hp kp up hk uv large)
  have size : (12:ℚ)≤h*k := by exact_mod_cast base
  have cost : (1:ℚ)/(4*h*k)≤1/48 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

private theorem two_base {u v : ℕ} (up : 0<u) (uv : u.Coprime v) (large : 8≤v) :
    (1:ℚ)/5≤distance 1 2 u v := by
  obtain ⟨j,small⟩:=SquareWavePhaseSelection.one_two uv large
  have bound:=transfer (h:=1) (k:=2) (by decide) (by decide) up (by omega : 0<v) (by decide) j
  dsimp only at bound
  norm_num only [one_mul,Nat.reduceMul,Nat.cast_ofNat,Nat.cast_one] at bound
  linarith

/-- A direct kernel replay of the small exceptional parameter boxes. -/
private def small : List (ℕ×ℕ) :=
  [(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(2,3),(2,5)]
private noncomputable def short : List (ℕ×ℕ) :=
  (List.range 8).flatMap fun v=>((List.range v).filter fun u=>0<u ∧ u.Coprime v).map fun u=>(u,v)

private theorem small_mem {h k : ℕ} (hp : 0<h) (lt : h<k) (cop : h.Coprime k) (cap : h*k<12) :
    (h,k)∈small := by
  have kh:=Nat.le_mul_of_pos_left k hp
  have ku : k≤11 := by omega
  have hh : h≤2 := by
    by_contra! larger
    have impossible := Nat.mul_le_mul (show 3≤h by omega) (show 4≤k by omega)
    omega
  interval_cases h <;> interval_cases k <;> first | omega | decide +kernel | exact False.elim (of_decide_eq_false rfl cop)

private theorem short_mem {u v : ℕ} (up : 0<u) (lt : u<v) (cop : u.Coprime v) (cap : v<8) :
    (u,v)∈short := by
  apply List.mem_flatMap.mpr; refine ⟨v,List.mem_range.mpr cap,?_⟩
  apply List.mem_map.mpr; exact ⟨u,List.mem_filter.mpr ⟨List.mem_range.mpr lt,by simpa only [decide_eq_true_eq] using And.intro up cop⟩,rfl⟩

private noncomputable def passes (x y : ℕ×ℕ) : Bool :=
  decide (length x.1 x.2 y.1 y.2≤5*hits x.1 x.2 y.1 y.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem small_checks :
    small.all (fun x=>small.all (fun y=>passes x y))=true ∧
    short.all (fun y=>passes (1,2) y)=true := by decide +kernel

private theorem passes_distance {h k u v : ℕ} (hp : 0<h) (kp : 0<k) (up : 0<u) (vp : 0<v)
    (yes : passes (h,k) (u,v)=true) : (1:ℚ)/5≤distance h k u v := by
  have le : length h k u v≤5*hits h k u v := of_decide_eq_true yes
  have pos : 0<length h k u v := by dsimp [length]; positivity
  apply (le_div_iff₀ (by exact_mod_cast pos : 0<(length h k u v:ℚ))).mpr
  have real : (length h k u v:ℚ)≤5*hits h k u v := by exact_mod_cast le
  linarith

private theorem two_all {u v : ℕ} (up : 0<u) (lt : u<v) (uv : u.Coprime v) :
    (1:ℚ)/5≤distance 1 2 u v := by
  by_cases large : 8≤v
  · exact two_base up uv large
  · exact passes_distance (by decide) (by decide) up (up.trans lt)
      (List.all_eq_true.mp small_checks.2 _ (short_mem up lt uv (by omega)))

/-- Every pair of reduced parameter pairs, each in increasing order. -/
theorem ordered {h k u v : ℕ} (hp : 0<h) (lt : h<k) (up : 0<u) (lt' : u<v)
    (hk : h.Coprime k) (uv : u.Coprime v) : (1:ℚ)/5≤distance h k u v := by
  by_cases smallK : k<3
  · obtain rfl : h=1:=by omega
    obtain rfl : k=2:=by omega
    exact two_all up lt' uv
  by_cases smallV : v<3
  · obtain rfl : u=1:=by omega
    obtain rfl : v=2:=by omega
    rw [swap]; exact two_all hp lt hk
  by_cases big : 12≤h*k
  · exact large_base hp (hp.trans lt) up hk uv (by omega) big
  by_cases rev : 12≤u*v
  · rw [swap]; exact large_base up (up.trans lt') hp uv hk (by omega) rev
  exact passes_distance hp (hp.trans lt) up (up.trans lt')
    (List.all_eq_true.mp (List.all_eq_true.mp small_checks.1 _ (small_mem hp lt hk (by omega)))
      _ (small_mem up lt' uv (by omega)))


private theorem flip_left (h k u v : ℕ) : distance h k u v=distance k h u v := by
  simp only [distance,hits,length]
  rw [show 2*h*k*u*v=2*k*h*u*v by ring]
  congr 1; congr 1; apply sum_congr rfl; intro i _; unfold bit; congr 1; omega

private theorem flip_right (h k u v : ℕ) : distance h k u v=distance h k v u := by
  rw [swap,flip_left,swap v u h k]

/-- Ordering the primitive parameters is optional. -/
theorem reduced {h k u v : ℕ} (hp : 0<h) (kp : 0<k) (up : 0<u) (vp : 0<v)
    (diff : h≠k) (diff' : u≠v) (hk : h.Coprime k) (uv : u.Coprime v) :
    (1:ℚ)/5≤distance h k u v := by
  rcases lt_or_gt_of_ne diff with hl|kl <;> rcases lt_or_gt_of_ne diff' with ul|vl
  · exact ordered hp hl up ul hk uv
  · rw [flip_right]; exact ordered hp hl vp vl hk uv.symm
  · rw [flip_left]; exact ordered kp kl up ul hk.symm uv
  · rw [flip_left,flip_right]; exact ordered kp kl vp vl hk.symm uv.symm

private theorem factors {a c : ℕ} (ap : 0<a) (cp : 0<c) :
    ∃ G u v : ℕ, 0<G ∧ 0<u ∧ 0<v ∧ u.Coprime v ∧ a=G*u ∧ c=G*v := by
  let G:=a.gcd c
  have gp : 0<G:=Nat.gcd_pos_of_pos_left _ ap
  have ea : G*(a/G)=a:=Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have ec : G*(c/G)=c:=Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  exact ⟨G,_,_,gp,Nat.pos_of_mul_pos_left (ea ▸ ap),Nat.pos_of_mul_pos_left (ec ▸ cp),
    Nat.coprime_div_gcd_div_gcd gp,ea.symm,ec.symm⟩

private theorem decompose {a b c e : ℕ} (ap : 0<a) (bp : 0<b) (cp : 0<c)
    (eq : a*b=c*e) (ac : a≠c) (ae : a≠e) :
    ∃ g h k u v : ℕ, 0<g ∧ 0<h ∧ 0<k ∧ 0<u ∧ 0<v ∧ h≠k ∧ u≠v ∧
      h.Coprime k ∧ u.Coprime v ∧ a=g*(h*u) ∧ b=g*(k*v) ∧ c=g*(h*v) ∧ e=g*(k*u) := by
  obtain ⟨x,u,v,xp,up,vp,uv,rfl,rfl⟩:=factors ap cp
  have eq' : u*b=v*e:=Nat.eq_of_mul_eq_mul_left xp (by simpa only [Nat.mul_assoc] using eq)
  have vb : v∣b:=uv.symm.dvd_of_dvd_mul_left (eq' ▸ dvd_mul_right ..)
  obtain ⟨y,rfl⟩:=vb
  have yep : 0<y:=Nat.pos_of_mul_pos_left bp
  have ur : y*u=e := Nat.eq_of_mul_eq_mul_left vp ((show v*(y*u)=u*(v*y) by ring).trans eq')
  obtain ⟨g,h,k,gp,hp,kp,hk,xx,yy⟩:=factors xp yep
  have hkne : h≠k := by intro same; apply ae; rw [←ur,xx,yy,same]
  have uvne : u≠v:=fun same=>ac (by rw [same])
  refine ⟨g,h,k,u,v,gp,hp,kp,up,vp,hkne,uvne,hk,uv,?_,?_,?_,?_⟩
  · rw [xx]; ring
  · rw [yy]; ring
  · rw [xx]; ring
  · rw [←ur,yy]; ring

/-- Literal spatial Hamming distance between the square waves of the two supplied
rows. All four positive slopes divide the common product a*b=c*e, so the 2ab
cells include every discontinuity. -/
noncomputable def pairDistance (a b c e : ℕ) : ℚ :=
  (∑i∈range (2*a*b),(((i/a+i/b+i/c+i/e)%2:ℕ):ℚ))/(2*a*b:ℕ)

open private PrimeFactors.SquareWaveDisagreement.per PrimeFactors.SquareWaveDisagreement.sum_repeated
  from PrimeFactors.SquareWaveDisagreement
open private PrimeFactors.SquareWaveShiftCorrelation.blocks from PrimeFactors.SquareWaveShiftCorrelation

private theorem scale {g h k u v : ℕ} (gp : 0<g) (hp : 0<h) (kp : 0<k) (up : 0<u) (vp : 0<v) :
    pairDistance (g*(h*u)) (g*(k*v)) (g*(h*v)) (g*(k*u))=distance h k u v := by
  let L:=length h k u v
  have e : 2*(g*(h*u))*(g*(k*v))=(g*L)*g := by dsimp [L,length]; ring
  have div (w z r : ℕ) (rl : r<g) : (z*g+r)/(g*w)=z/w := by
    rw [←Nat.div_div_eq_div_mul,Nat.add_comm,Nat.mul_comm z g,Nat.add_mul_div_left _ _ gp,
      Nat.div_eq_of_lt rl,zero_add]
  let f (i : ℕ) : ℚ := ((i/(g*(h*u))+i/(g*(k*v))+i/(g*(h*v))+i/(g*(k*u)))%2 : ℕ)
  have cell (z r : ℕ) (rl : r<g) : f (z*g+r)=(bit h k u v z:ℚ) := by
    dsimp [f,bit]; simp only [div _ _ _ rl]; congr 2; omega
  change (∑i∈range (2*(g*(h*u))*(g*(k*v))),f i)/_=_
  rw [e,PrimeFactors.SquareWaveShiftCorrelation.blocks]
  have inner (z : ℕ) : (∑r∈range g, f (z*g+r))=(g:ℚ)*bit h k u v z := by
    rw [sum_congr rfl (fun r hr=>cell z r (mem_range.mp hr)),sum_const,card_range,nsmul_eq_mul]
  rw [sum_congr rfl (fun z _=>inner z),←mul_sum,
    PrimeFactors.SquareWaveDisagreement.sum_repeated (PrimeFactors.SquareWaveDisagreement.per hp kp up vp) g]
  have pos : 0<L := by dsimp [L,length]; positivity
  have gn : (g:ℚ)≠0:=by exact_mod_cast gp.ne'
  have eq : (∑i∈range L,(bit h k u v i:ℚ))=(hits h k u v:ℚ) := by simp [L,hits]
  rw [eq]; change _=(hits h k u v:ℚ)/L
  push_cast; field_simp; ring

/-- Every two genuinely different unordered positive factorizations disagree
on at least one fifth of the normalized phase. -/
theorem universal {a b c e : ℕ} (ap : 0<a) (bp : 0<b) (cp : 0<c)
    (eq : a*b=c*e) (ac : a≠c) (ae : a≠e) : (1:ℚ)/5≤pairDistance a b c e := by
  obtain ⟨g,h,k,u,v,gp,hp,kp,up,vp,dh,du,hk,uv,rfl,rfl,rfl,rfl⟩:=decompose ap bp cp eq ac ae
  rw [scale gp hp kp up vp]
  exact reduced hp kp up vp dh du hk uv

end PrimeFactors.EqualProductWaveFifth
