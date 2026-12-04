import PrimeFactors.BinarySplitDeficitScale
import PrimeFactors.ThetaResidues

/-! Exact squares and proper gcds of the two rounded outputs, on odd
balanced semiprimes. All input-derived coefficients are public. -/
namespace PrimeFactors.BinarySplitScaleReadout
open private PrimeFactors.mem_semiprime_divisors from PrimeFactors.ThetaResidues
def base (n : ℕ) := 2^padicValNat 2 (n+1)
def quot (n : ℕ) := (n+1)/base n
def digit (n : ℕ) := (base n-quot n%base n)%base n
def coeff (n : ℕ) := (quot n+digit n)/base n
def delta (n : ℕ) := (digit n)^2+4*coeff n
def large (n : ℕ) := ((delta n).sqrt+digit n)/2
def small (n : ℕ) := ((delta n).sqrt-digit n)/2
def excess (n : ℕ) := coeff n-large n*small n
def Square (n : ℕ) := ∃ w : ℕ, delta n=w^2
def Proper (n m : ℕ) := 1<n.gcd m ∧ n.gcd m<n
def Hit (n : ℕ) := Proper n (BinarySplitDeficitScale.readout n).1 ∨ Proper n (BinarySplitDeficitScale.readout n).2

theorem data {n : ℕ} (odd : Odd n) :
    2≤base n ∧ digit n<base n ∧ digit n%2=1 ∧ 0<coeff n ∧
    coeff n*(base n)^2=n+1+digit n*base n := by
  obtain ⟨k,u,uo,factor⟩ := Nat.exists_eq_two_pow_mul_odd (show n+1≠0 by omega)
  have parity := Nat.odd_iff.mp uo
  have v : padicValNat 2 (n+1)=k := by
    rw [factor,padicValNat.mul (by positivity) (by omega),padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by intro h; have := Nat.mod_eq_zero_of_dvd h; omega),Nat.add_zero]
  have nk : 0<k := by
    have := Nat.odd_iff.mp odd
    by_contra! h
    rw [show k=0 by omega,pow_zero,one_mul] at factor; omega
  have b : base n=2^k := by rw [base,v]
  have bp : 2≤base n := by rw [b]; exact Nat.one_lt_pow nk.ne' (by decide)
  have ev : 2∣base n := b ▸ dvd_pow_self 2 nk.ne'
  have bm := Nat.mod_eq_zero_of_dvd ev
  have qu : quot n=u := by rw [quot,b,factor,Nat.mul_div_cancel_left _ (by positivity)]
  have rem : u%base n<base n := Nat.mod_lt _ (by omega)
  have ro : u%base n%2=1 := (Nat.mod_mod_of_dvd u ev).trans parity
  have dg : digit n=base n-u%base n := by
    rw [digit,qu,Nat.mod_eq_of_lt (by omega)]
  have ds : digit n<base n := by omega
  have one : digit n%2=1 := by omega
  have blocks := Nat.mod_add_div u (base n)
  have full : u+digit n=(u/base n+1)*base n := by
    rw [Nat.add_mul,one_mul,Nat.mul_comm (u/base n) (base n)]; omega
  have c : coeff n=u/base n+1 := by rw [coeff,qu,full,Nat.mul_div_cancel _ (by omega)]
  have orig : n+1=u*base n := by rw [b,factor,Nat.mul_comm]
  have positive : 0<coeff n := by rw [c]; exact Nat.succ_pos _
  refine ⟨bp,ds,one,positive,?_⟩
  calc
    coeff n*(base n)^2 = ((u/base n+1)*base n)*base n := by rw [c]; ring
    _ = (u+digit n)*base n := by rw [full]
    _ = n+1+digit n*base n := by rw [Nat.add_mul,←orig]

theorem read (n : ℕ) : BinarySplitDeficitScale.readout n=
    (large n*base n+1,small n*base n-1) := rfl

theorem rounded (n : ℕ) :
    large n=small n+digit n ∧ large n*small n+excess n=coeff n ∧
    excess n≤(delta n).sqrt := by
  let d := digit n
  let c := coeff n
  let s := (delta n).sqrt
  have lo : s^2≤d^2+4*c := Nat.sqrt_le' _
  have hi : d^2+4*c<(s+1)^2 := Nat.lt_succ_sqrt' _
  have ds : d≤s := Nat.le_sqrt.mpr (by change d*d≤d^2+4*c; nlinarith)
  let a := large n
  let b := small n
  have ab : a=b+d := by change (s+d)/2=(s-d)/2+d; omega
  have lower : 2*b+d≤s := by change 2*((s-d)/2)+d≤s; omega
  have upper : s≤2*b+d+1 := by change s≤2*((s-d)/2)+d+1; omega
  have ct : a*b≤c := by
    rw [ab]
    nlinarith [Nat.pow_le_pow_left lower 2]
  have frac : c<a*b+(2*b+d+1) := by
    rw [ab]; nlinarith [Nat.pow_le_pow_left (show s+1≤2*(b+1)+d by omega) 2]
  change a=b+d ∧ a*b+(c-a*b)=c ∧ c-a*b≤s
  omega

private theorem same_parity {d c w : ℕ} (h : d^2+4*c=w^2) : d%2=w%2 := by
  have sqbit (x : ℕ) : x^2%2=x%2 := by
    calc
      x^2%2 = (x%2*(x%2))%2 := by simpa only [pow_two] using Nat.mul_mod x x 2
      _ = x%2 := by rcases (show x%2=0 ∨ x%2=1 by omega) with hb|hb <;> rw [hb]
  have parity := congrArg (fun x : ℕ => x%2) h
  change (d^2+4*c)%2=w^2%2 at parity
  rw [←sqbit d,←sqbit w,←parity]
  omega

theorem exact_iff {n : ℕ} : Square n ↔ excess n=0 := by
  obtain ⟨ac,old,_⟩ := rounded n
  constructor
  · rintro ⟨w,eq⟩
    have sq : (delta n).sqrt=w := by rw [eq,Nat.sqrt_eq']
    change (digit n)^2+4*coeff n=w^2 at eq
    have ds : digit n≤w := by nlinarith
    have even := same_parity eq
    have low : 2*small n+digit n=w := by unfold small; rw [sq]; omega
    have prod : large n*small n=coeff n := by rw [ac]; nlinarith [congrArg (·^2) low]
    omega
  · intro empty
    refine ⟨large n+small n,?_⟩
    unfold delta; rw [ac] at old ⊢; nlinarith

theorem relation {n : ℕ} (odd : Odd n) :
    n+(large n*base n+1)=(large n*base n+1)*(small n*base n)+excess n*(base n)^2 := by
  obtain ⟨_,_,_,_,eq⟩ := data odd
  obtain ⟨ac,old,_⟩ := rounded n
  have scaled := congrArg (·*(base n)^2) old
  dsimp only at scaled
  rw [ac] at scaled ⊢
  nlinarith only [eq,scaled]

private theorem divides_excess {n f : ℕ} (odd : Odd n) (prime : f.Prime) (fo : Odd f) (fn : f∣n)
    (test : (f∣large n*base n+1) ∨ (0<small n*base n ∧ f∣small n*base n-1)) : f∣excess n := by
  have cop : ¬f∣(base n)^2 := by
    intro div
    have div2 := prime.dvd_of_dvd_pow (prime.dvd_of_dvd_pow div : f∣2^padicValNat 2 (n+1))
    have same := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp div2
    rw [same] at fo; exact (by decide : ¬Odd 2) fo
  suffices mul : f∣excess n*(base n)^2 by exact (prime.dvd_mul.mp mul).resolve_right cop
  have eq := relation odd
  let P := large n*base n+1
  let c := small n*base n
  change n+P=P*c+excess n*(base n)^2 at eq
  rcases test with left|⟨positive,right⟩
  · exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left left c)).mpr (eq ▸ dvd_add fn left)
  · have ident : n=P*(c-1)+excess n*(base n)^2 := by
      rw [Nat.mul_sub,Nat.mul_one]
      have pay : P≤P*c := Nat.le_mul_of_pos_right P (show 0<c from positive)
      omega
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right right P)).mpr (ident ▸ fn)

private theorem gcd_witness {p q z : ℕ} (pp : p.Prime) (qp : q.Prime) (hit : Proper (p*q) z) :
    ∃ f, (f=p ∨ f=q) ∧ f∣z ∧ 0<z := by
  let f := (p*q).gcd z
  have fp := Nat.gcd_dvd_left (p*q) z
  have options := (PrimeFactors.mem_semiprime_divisors pp qp).mp
    (Nat.mem_divisors.mpr ⟨fp,mul_ne_zero pp.ne_zero qp.ne_zero⟩)
  have lower := hit.1
  have higher := hit.2
  have nz : 0<z := by
    by_contra! h
    have eq : z=0 := by omega
    rw [eq,Nat.gcd_zero_right] at higher
    omega
  exact ⟨f,by rcases options with h|h|h|h <;> first | exact Or.inl h | exact Or.inr h | omega,
    Nat.gcd_dvd_right _ _,nz⟩

private theorem hit_witness {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (po : Odd p) (qo : Odd q)
    (hit : Hit (p*q)) : ∃ f, (f=p ∨ f=q) ∧ f∣excess (p*q) ∧
      (f∣large (p*q)*base (p*q)+1 ∨ f∣small (p*q)*base (p*q)-1 ∧ 0<small (p*q)*base (p*q)-1) := by
  unfold Hit at hit; rw [read] at hit
  have ofw {f} (mem : f=p ∨ f=q) : f.Prime ∧ Odd f ∧ f∣p*q := by
    rcases mem with rfl|rfl
    · exact ⟨pp,po,dvd_mul_right ..⟩
    · exact ⟨qp,qo,dvd_mul_left ..⟩
  rcases hit with left|right
  · obtain ⟨f,mem,dv,_⟩ := gcd_witness pp qp left
    obtain ⟨pr,od,prod⟩ := ofw mem
    exact ⟨f,mem,divides_excess (po.mul qo) pr od prod (Or.inl dv),Or.inl dv⟩
  · obtain ⟨f,mem,dv,positive⟩ := gcd_witness pp qp right
    obtain ⟨pr,od,prod⟩ := ofw mem
    change 0<small (p*q)*base (p*q)-1 at positive
    exact ⟨f,mem,divides_excess (po.mul qo) pr od prod (Or.inr ⟨by omega,dv⟩),Or.inr ⟨dv,positive⟩⟩

/-- At every scale at least four, even the gcds of the two *floored*
outputs can split an eligible semiprime only at an exact square. -/
theorem square_of_hit {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (pbig : 20≤p)
    (ord : p<q) (near : q<2*p) (b4 : 4≤base (p*q)) (hit : Hit (p*q)) : Square (p*q) := by
  have po := pp.odd_of_ne_two (by omega)
  have qo := qp.odd_of_ne_two (by omega)
  obtain ⟨f,mem,div,_⟩ := hit_witness pp qp po qo hit
  obtain ⟨bp,db,_,_,eq⟩ := data (po.mul qo)
  let b := base (p*q)
  let d := digit (p*q)
  let c := coeff (p*q)
  let s := (delta (p*q)).sqrt
  change c*b^2=p*q+1+d*b at eq
  have db' : d<b := db
  have pay : c*b^2≤p*q+b^2 := by nlinarith [Nat.mul_le_mul_right b (show d+1≤b by omega)]
  have ecap : excess (p*q)≤c := Nat.sub_le .. 
  have root := (rounded (p*q)).2.2
  have rootSq : s^2≤d^2+4*c := Nat.sqrt_le' _
  have bounded : excess (p*q)<p := by
    by_cases smallb : 2*b≤p
    · have quad : 16≤b^2 := by change 4≤b at b4; nlinarith [Nat.pow_le_pow_left b4 2]
      have csize : 16*c≤2*p^2+16 := by
        by_cases cz : c=0
        · rw [cz]; omega
        · have step := Nat.mul_le_mul_right (c-1) quad
          have pay' : (c-1)*b^2≤p*q := by rwa [Nat.sub_mul,one_mul,Nat.sub_le_iff_le_add] 
          nlinarith [Nat.sub_add_cancel (by omega : 1≤c),Nat.mul_le_mul_left p near.le]
      have smax : s<p := by
        have sq := Nat.pow_le_pow_left (show 2*d≤p by omega) 2
        nlinarith [Nat.pow_le_pow_left (show 20≤p by omega) 2]
      exact root.trans_lt smax
    · have upper : c≤9 := by
        by_contra! many
        have ge := Nat.mul_le_mul_right (b^2) many
        have qb := Nat.pow_le_pow_left (show p≤2*b by omega) 2
        nlinarith [Nat.mul_le_mul_left p near.le]
      omega
  apply exact_iff.mpr
  by_contra! nonzero
  have floor := Nat.le_of_dvd (by omega : 0<excess (p*q)) div
  rcases mem with rfl|rfl <;> omega

def Shape (p q : ℕ) := ∃ k C d : ℕ, 0<k ∧ 0<C ∧ d<2^k ∧ d%2=1 ∧
  p=C*2^k-1 ∧ q=(C+d)*2^k+1

private theorem factor_pair {p q l h : ℕ} (pp : p.Prime) (qp : q.Prime) (pq : p<q)
    (lo : 1<l) (ord : l<h) (eq : p*q=l*h) : l=p ∧ h=q := by
  have div : l∣p*q := ⟨h,eq⟩
  have opts := (PrimeFactors.mem_semiprime_divisors pp qp).mp (Nat.mem_divisors.mpr
    ⟨div,mul_ne_zero pp.ne_zero qp.ne_zero⟩)
  rcases opts with one|prime|other|whole
  · omega
  · subst l; exact ⟨rfl,(Nat.mul_left_cancel pp.pos eq).symm⟩
  · rw [other,Nat.mul_comm p q] at eq
    have := Nat.mul_left_cancel qp.pos eq; omega
  · have size : l<l*h := by simpa using Nat.mul_lt_mul_of_pos_left (show 1<h by omega) (show 0<l by omega)
    omega

theorem factors_of_square {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (pbig : 20≤p)
    (ord : p<q) (square : Square (p*q)) : BinarySplitDeficitScale.readout (p*q)=(q,p) := by
  let n := p*q
  let b := base n
  let a := large n
  let c := small n
  let d := digit n
  have odd := (pp.odd_of_ne_two (by omega)).mul (qp.odd_of_ne_two (by omega))
  obtain ⟨bp,db,do',cc,_⟩ := data odd
  obtain ⟨ac,src,_⟩ := rounded n
  have no : excess n=0 := exact_iff.mp square
  rw [no,Nat.add_zero] at src
  change 0<coeff n at cc
  have cp : 0<c := by
    by_cases zero : small n=0
    · rw [zero,Nat.mul_zero] at src; omega
    · exact Nat.pos_of_ne_zero zero
  have cpos : b≤c*b := Nat.le_mul_of_pos_left b cp
  have prod := relation odd
  change n+(a*b+1)=(a*b+1)*(c*b)+excess n*b^2 at prod
  rw [no,Nat.zero_mul,Nat.add_zero] at prod
  have intact : n=(c*b-1)*(a*b+1) := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_comm]; omega
  change a=c+d at ac
  change d<b at db
  change 2≤b at bp
  change d%2=1 at do'
  have lo : 1<c*b-1 := by
    by_cases good : 3≤c*b
    · omega
    have bz : b=2 := by omega
    rw [bz] at good db
    have cz : c=1 := by omega
    have az : a=2 := by omega
    rw [bz,cz,az] at intact
    have huge : 20≤p*q := pbig.trans (Nat.le_mul_of_pos_right _ qp.pos)
    change p*q=_ at intact; omega
  have ord' : c*b-1<a*b+1 := by have := Nat.mul_le_mul_right b (show c≤a by omega); omega
  have pair := factor_pair pp qp ord lo ord' intact
  rw [read]; exact Prod.ext pair.2 pair.1

theorem shape_of_square {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (pbig : 20≤p)
    (ord : p<q) (square : Square (p*q)) : Shape p q := by
  let n := p*q
  have odd := (pp.odd_of_ne_two (by omega)).mul (qp.odd_of_ne_two (by omega))
  obtain ⟨bp,db,do',_,_⟩ := data odd
  have hit := factors_of_square pp qp pbig ord square
  rw [read] at hit
  obtain ⟨high,low⟩ := Prod.ext_iff.mp hit
  obtain ⟨ac,_,_⟩ := rounded n
  change large n*base n+1=q at high
  change small n*base n-1=p at low
  have cp : 0<small n := by
    by_contra! h
    rw [show small n=0 by omega,Nat.zero_mul] at low; omega
  have depth : 0<padicValNat 2 (n+1) := by
    change 2≤2^padicValNat 2 (n+1) at bp
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,pow_zero] at bp; omega
  exact ⟨_,_,_,depth,cp,db,do',low.symm,ac ▸ high.symm⟩

private theorem gcd_of_pair {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (pair : BinarySplitDeficitScale.readout (p*q)=(q,p)) : Hit (p*q) := by
  left
  rw [Proper,pair,Prod.fst,Nat.gcd_eq_right (dvd_mul_left ..)]
  exact ⟨qp.one_lt,by simpa using Nat.mul_lt_mul_of_pos_right pp.one_lt qp.pos⟩

/-- At scale two the unsquared outputs lie only four apart. A proper
gcd for distinct balanced primes forces an actual gap of four or eight. -/
theorem gap_at_two {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (pbig : 20≤p) (ord : p<q)
    (near : q<2*p) (b2 : base (p*q)=2) (hit : Hit (p*q)) : q=p+4 ∨ q=p+8 := by
  let n := p*q
  have po := pp.odd_of_ne_two (by omega)
  have qo := qp.odd_of_ne_two (by omega)
  obtain ⟨bp,db,odd,_,coeffeq⟩ := data (po.mul qo)
  rw [b2] at db coeffeq
  have d : digit n=1 := by change digit n<2 at db; change digit n%2=1 at odd; omega
  rw [show digit (p*q)=1 from d] at coeffeq
  change coeff n*2^2=n+1+1*2 at coeffeq
  obtain ⟨f,which,div,divides⟩ := hit_witness pp qp po qo hit
  change f∣excess n at div
  rw [b2] at divides
  have root := Nat.sqrt_le' (delta n)
  have deltaeq : delta n=n+4 := by unfold delta; rw [d]; omega
  have rs : (delta n).sqrt^2≤p*q+4 := by change (delta n).sqrt^2≤n+4; rwa [←deltaeq]
  have ub : (delta n).sqrt+2<2*p := by
    by_contra! h
    have sq := Nat.pow_le_pow_left (show 3*p≤2*(delta n).sqrt by omega) 2
    nlinarith only [sq,rs,Nat.pow_le_pow_left pbig 2,Nat.mul_le_mul_left p near.le]
  have atLeast : 5≤(delta n).sqrt := by
    apply Nat.le_sqrt.mpr
    rw [deltaeq]
    change 5*5≤p*q+4
    nlinarith [Nat.mul_le_mul pbig (show 20≤q by omega)]
  let Q := small n*2-1
  let P := large n*2+1
  have pairGap : P=Q+4 := by change ((delta n).sqrt+digit n)/2*2+1=((delta n).sqrt-digit n)/2*2-1+4; rw [d]; omega
  have upper : P<2*p := by change ((delta n).sqrt+digit n)/2*2+1<2*p; rw [d]; omega
  have positive : 0<Q := by change 0<((delta n).sqrt-digit n)/2*2-1; rw [d]; omega
  have sqfloor := (rounded n).2.2
  have en : excess n<2*f := by rcases which with rfl|rfl <;> omega
  have quotient : excess n=0 ∨ excess n=f := by
    obtain ⟨v,ve⟩ := div
    by_cases zero : v=0
    · left; simp [zero] at ve; omega
    · by_cases one : v=1
      · right; simpa [one] using ve
      · have ge := Nat.mul_le_mul_left f (show 2≤v by omega); omega
  have eq := relation (po.mul qo)
  rw [b2] at eq
  change n+P=P*(small n*2)+excess n*2^2 at eq
  have src : n=P*Q+4*excess n := by dsimp only [Q]; rw [Nat.mul_sub,Nat.mul_one]; have := Nat.le_mul_of_pos_right P (by omega : 0<small n*2); omega
  have indiv {y} (fy : f∣y) (yp : 0<y) (tiny : y<2*f) : y=f := by
    obtain ⟨u,eu⟩ := fy
    have up : 0<u := by
      apply Nat.pos_of_ne_zero
      intro zero
      rw [zero,Nat.mul_zero] at eu; omega
    by_cases one : u=1
    · simpa [one] using eu
    · have ge := Nat.mul_le_mul_left f (show 2≤u by omega); omega
  have same : P=f ∨ Q=f := by
    rcases divides with hi|⟨lo,_⟩
    · left; exact indiv hi (by omega) (by rcases which with rfl|rfl <;> omega)
    · right; exact indiv lo positive (by rcases which with rfl|rfl <;> omega)
  change p*q=P*Q+4*excess n at src
  rcases quotient with ez|ez
  · have pair := factors_of_square pp qp pbig ord (exact_iff.mpr ez)
    rw [read,b2] at pair
    have fst : P=q := congrArg Prod.fst pair
    have snd : Q=p := congrArg Prod.snd pair
    left; omega
  · rw [ez] at src
    rcases same with eqp|eqp
    · have join : p*q=f*(Q+4) := by rw [eqp] at src; rw [src]; ring
      rcases which with fp|fq
      · rw [fp] at join eqp; have := Nat.mul_left_cancel pp.pos join; omega
      · rw [fq,Nat.mul_comm p q] at join
        rw [fq] at eqp
        have := Nat.mul_left_cancel qp.pos join; omega
    · have join : p*q=f*(P+4) := by rw [eqp] at src; rw [src]; ring
      rcases which with fp|fq
      · rw [fp] at join eqp; have := Nat.mul_left_cancel pp.pos join; right; omega
      · rw [fq,Nat.mul_comm p q] at join
        rw [fq] at eqp
        have := Nat.mul_left_cancel qp.pos join; omega

private theorem two_of_one {n : ℕ} (one : n%4=1) : base n=2 := by
  let u := (n+1)/2
  have eq : n+1=2*u := by dsimp [u]; omega
  have odd : u%2=1 := by dsimp [u]; omega
  have zero : padicValNat 2 u=0 := padicValNat.eq_zero_of_not_dvd
    (by intro dvd; have := Nat.mod_eq_zero_of_dvd dvd; omega)
  rw [base,eq,padicValNat.mul (by decide) (by omega),zero,Nat.add_zero,padicValNat.self (by decide),pow_one]

private theorem at_two {n : ℕ} (one : n%4=1) : base n=2 ∧ digit n=1 ∧ delta n=n+4 := by
  have b := two_of_one one
  obtain ⟨_,lt,odd,_,eq⟩ := data (Nat.odd_iff.mpr (by omega : n%2=1))
  rw [b] at lt eq
  have d : digit n=1 := by omega
  refine ⟨b,d,?_⟩
  unfold delta; rw [d]; rw [d] at eq; omega

private theorem residue_one {p q : ℕ} (po : Odd p) (eq : p%4=q%4) : (p*q)%4=1 := by
  have parity := Nat.odd_iff.mp po
  rw [Nat.mul_mod,←eq]
  rcases (show p%4=1 ∨ p%4=3 by omega) with low|low <;> simp [low]

theorem square_of_shape {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (pbig : 20≤p)
    (ord : p<q) (shape : Shape p q) : Square (p*q) := by
  obtain ⟨k,C,d,kp,cp,db,odd,pl,ql⟩ := shape
  have po := pp.odd_of_ne_two (by omega)
  have qo := qp.odd_of_ne_two (by omega)
  by_cases low : k=1
  · rw [low,pow_one] at db pl ql
    have d1 : d=1 := by omega
    rw [d1,Nat.add_mul] at ql
    have gap : q=p+4 := by omega
    obtain ⟨_,_,eq⟩ := at_two (residue_one po (by omega : p%4=q%4))
    exact ⟨p+2,by rw [eq,gap]; ring⟩
  · let j := k-2
    have b : BinarySplitDeficitFamily.B j=2^k := by unfold BinarySplitDeficitFamily.B j; congr 1; omega
    have useScale := BinarySplitDeficitScale.public_scale (k:=j) (A:=C+d) (C:=C) cp (by omega)
      (by rw [b]; omega) (by omega)
    rw [BinarySplitDeficitFamily.first,BinarySplitDeficitFamily.second,b,←pl,←ql,Nat.mul_comm q p] at useScale
    rw [read] at useScale
    have upper := congrArg Prod.fst useScale
    have lower := congrArg Prod.snd useScale
    change large (p*q)*base (p*q)+1=q at upper
    change small (p*q)*base (p*q)-1=p at lower
    have rr := relation (po.mul qo)
    rw [upper,show small (p*q)*base (p*q)=p+1 by omega] at rr
    have zero : excess (p*q)*(base (p*q))^2=0 := by rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm q p] at rr; omega
    exact exact_iff.mpr ((Nat.mul_eq_zero.mp zero).resolve_right (by unfold base; positivity))

theorem square_iff_shape {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (pbig : 20≤p)
    (ord : p<q) : Square (p*q) ↔ Shape p q :=
  ⟨shape_of_square pp qp pbig ord,square_of_shape pp qp pbig ord⟩

theorem hit_iff {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (pbig : 20≤p) (ord : p<q) (near : q<2*p) :
    Hit (p*q) ↔ Square (p*q) ∨ q=p+8 := by
  have po := pp.odd_of_ne_two (by omega)
  have qo := qp.odd_of_ne_two (by omega)
  constructor
  · intro hit
    by_cases two : base (p*q)=2
    · rcases gap_at_two pp qp pbig ord near two hit with four|eight
      · obtain ⟨_,_,eq⟩ := at_two (residue_one po (by omega : p%4=q%4))
        exact Or.inl ⟨p+2,by rw [eq,four]; ring⟩
      · exact Or.inr eight
    · have largeBase : 4≤base (p*q) := by
        obtain ⟨lower,_,_,_,_⟩ := data (po.mul qo)
        let h := padicValNat 2 (p*q+1)
        change 4≤2^h
        change 2^2≤2^h
        apply Nat.pow_le_pow_right (by decide)
        by_contra! hsmall
        rcases (show h=0 ∨ h=1 by omega) with eq|eq <;> change 2≤2^h at lower <;> change 2^h≠2 at two <;> simp [eq] at lower two
      exact Or.inl (square_of_hit pp qp pbig ord near largeBase hit)
  · rintro (square|eight)
    · exact gcd_of_pair pp qp (factors_of_square pp qp pbig ord square)
    · obtain ⟨b,d,eq⟩ := at_two (residue_one po (by omega : p%4=q%4))
      have root : (delta (p*q)).sqrt=p+3 := by
        apply le_antisymm
        · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; rw [eq,eight]; nlinarith
        · apply Nat.le_sqrt.mpr; rw [eq,eight]; nlinarith
      right
      rw [Proper,read,Prod.snd,b,small,root,d]
      have parity := Nat.odd_iff.mp po
      rw [show (p+3-1)/2*2-1=p by omega,Nat.gcd_eq_right (dvd_mul_right ..)]
      exact ⟨pp.one_lt,by simpa using Nat.mul_lt_mul_of_pos_left qp.one_lt pp.pos⟩

end PrimeFactors.BinarySplitScaleReadout
