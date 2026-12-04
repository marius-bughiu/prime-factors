import PrimeFactors.SignedTrinomialRecovery

/-! Read any number of disjoint unknown signed positions in increasing order.
The current product residual determines the next power exactly. Only the
choice of factor and the sign branch. Known centers (including leading
digits) can share positions. -/
namespace PrimeFactors.DisjointSignedDigitSearch
open SignedTrinomialRecovery

structure Move where
  position : ℕ
  left : Bool
  positive : Bool

def Move.sign (m : Move) : ℤ := if m.positive then 1 else -1
def Move.value (m : Move) : ℤ := m.sign*2^m.position
def Move.dx (m : Move) : ℤ := if m.left then m.value else 0
def Move.dy (m : Move) : ℤ := if m.left then 0 else m.value

def advance (z : ℤ × ℤ) (m : Move) : ℤ × ℤ := (z.1+m.dx,z.2+m.dy)

noncomputable def finish (z : ℤ × ℤ) (moves : List Move) : ℤ × ℤ :=
  (z.1+(moves.map Move.dx).sum,z.2+(moves.map Move.dy).sum)

theorem finish_cons (z : ℤ × ℤ) (m : Move) (ms : List Move) :
    finish z (m::ms) = finish (advance z m) ms := by
  simp [finish,advance,add_assoc]

def children (N : ℤ) (z : ℤ × ℤ) : List (ℤ × ℤ) :=
  let step := low N z.1 z.2
  [(z.1+step,z.2),(z.1-step,z.2),(z.1,z.2+step),(z.1,z.2-step)]

noncomputable def level (N : ℤ) : ℕ → ℤ × ℤ → List (ℤ × ℤ)
  | 0, z => [z]
  | k+1, z => (children N z).flatMap (level N k)

theorem level_count (N : ℤ) (k : ℕ) (z : ℤ × ℤ) : (level N k z).length=4^k := by
  induction k generalizing z with
  | zero => simp [level]
  | succ k ih => simp [level,children,ih,pow_succ]; omega

private theorem multiples (n : ℕ) (ms : List Move) (all : ∀ m∈ms, n≤m.position) :
    (2:ℤ)^n ∣ (ms.map Move.dx).sum ∧ (2:ℤ)^n ∣ (ms.map Move.dy).sum := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    have powdiv := pow_dvd_pow (2:ℤ) (all m (by simp))
    have value : (2:ℤ)^n ∣ m.value := dvd_mul_of_dvd_right powdiv _
    obtain ⟨dx,dy⟩ := ih (fun x hx => all x (by simp [hx]))
    cases h : m.left
    · simpa [Move.dx,Move.dy,h] using And.intro dx (dvd_add value dy)
    · simpa [Move.dx,Move.dy,h] using And.intro (dvd_add value dx) dy

/-- Higher remaining digits do not change the first asymmetric power. -/
theorem left_read {N A B p q s : ℤ} {i : ℕ} (prod : N=p*q) (ob : Odd B) (os : Odd s)
    (x : (2:ℤ)^(i+1) ∣ p-(A+s*2^i)) (y : (2:ℤ)^(i+1) ∣ q-B) : low N A B=2^i := by
  obtain ⟨a,ha⟩ := x
  obtain ⟨b,hb⟩ := y
  have lp : p=A+(s+2*a)*2^i := by rw [pow_succ] at ha; linear_combination ha
  have rq : q=B+b*2^(i+1) := by linear_combination hb
  exact unequal prod lp rq (Nat.lt_succ_self i) ob (os.add_even ⟨a,by ring⟩)

private theorem next_move {z : ℤ × ℤ} {m : Move} {ms : List Move}
    (oa : Odd z.1) (ob : Odd z.2) (later : ∀ n∈ms, m.position<n.position) :
    let f := finish z (m::ms)
    advance z m ∈ children (f.1*f.2) z := by
  obtain ⟨x,y⟩ := multiples (m.position+1) ms later
  have sign : m.sign=1 ∨ m.sign= -1 := by cases h : m.positive <;> simp [Move.sign,h]
  have os : Odd m.sign := by rcases sign with e|e <;> rw [e] <;> decide
  dsimp only
  cases h : m.left
  · have read := left_read (i:=m.position) (A:=z.2) (B:=z.1) (p:=(finish z (m::ms)).2)
      (q:=(finish z (m::ms)).1) (mul_comm ..) oa os
      (by simpa [finish,Move.dy,Move.value,h,add_sub_add_left_eq_sub,add_assoc] using y)
      (by simpa [finish,Move.dx,h] using x)
    unfold low at read
    rw [mul_comm z.2 z.1] at read
    change low _ z.1 z.2=2^m.position at read
    rcases sign with e|e <;> simp [children,advance,Move.dx,Move.dy,Move.value,h,e,read,sub_eq_add_neg]
  · have read := left_read (i:=m.position) (A:=z.1) (B:=z.2) (p:=(finish z (m::ms)).1)
      (q:=(finish z (m::ms)).2) rfl ob os
      (by simpa [finish,Move.dx,Move.value,h,add_sub_add_left_eq_sub,add_assoc] using x)
      (by simpa [finish,Move.dy,h] using y)
    rcases sign with e|e <;> simp [children,advance,Move.dx,Move.dy,Move.value,h,e,read,sub_eq_add_neg]

/-- Every interleaving with distinct positive positions reaches its true
factor pair from its two supplied odd centers. The search uses only N at
each node, independently of the bit width. -/
theorem complete (z : ℤ × ℤ) (ms : List Move) (oa : Odd z.1) (ob : Odd z.2)
    (above : ∀ m∈ms, 0<m.position) (ordered : ms.Pairwise fun m n => m.position<n.position) :
    let f := finish z ms
    f∈level (f.1*f.2) ms.length z := by
  induction ms generalizing z with
  | nil => simp [level,finish]
  | cons m ms ih =>
    obtain ⟨afterM,sorted⟩ := List.pairwise_cons.mp ordered
    have read := next_move oa ob afterM
    have ev : Even m.value := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show m.position≠0 by have := above m (by simp); omega)
      exact ⟨m.sign*2^k,by rw [Move.value,hk,pow_succ]; ring⟩
    have odds : Odd (advance z m).1 ∧ Odd (advance z m).2 := by
      cases h : m.left <;> simp [advance,Move.dx,Move.dy,h,oa,ob,oa.add_even ev,ob.add_even ev]
    dsimp only
    apply List.mem_flatMap.mpr
    refine ⟨advance z m,read,?_⟩
    rw [finish_cons]
    exact ih _ odds.1 odds.2 (fun n hn => above n (by simp [hn])) sorted

end PrimeFactors.DisjointSignedDigitSearch
