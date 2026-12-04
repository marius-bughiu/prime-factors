import PrimeFactors.SignedBandQuadratic

/-! Exact modulo-three rejection counts for actual ternary assignments of
signed binary digits. A digit can be omitted from both observed groups or
assigned to either one. The list of residue endpoints below retains the
multiplicity of every assignment. -/
namespace PrimeFactors.SignedBandResidueSieve

open SignedBinaryWeight

abbrev F := ZMod 3
abbrev Phase := ZMod 12

noncomputable def step (b : Bool) : F := if b then 1 else -1
private noncomputable def turn (b : Bool) : Phase := if b then 1 else -1
/-- Number of positive residues minus negative residues, modulo twelve. -/
noncomputable def phase (w : List Bool) : Phase := (w.map turn).sum
private noncomputable def rem3 (z : Phase) : F := z.val

private noncomputable def translate (v : F×F) (w : F×F) : F×F := (w.1+v.1,w.2+v.2)

/-- The three alternatives at each digit. Equal residue endpoints occur
once per coloring and their multiplicities matter. -/
noncomputable def endpoints : List Bool → List (F×F)
  | [] => [(0,0)]
  | b::w =>
    let rows := endpoints w
    rows ++ rows.map (translate (step b,0)) ++ rows.map (translate (0,step b))

theorem assignments (w : List Bool) : (endpoints w).length=3^w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [endpoints,ih,pow_succ]; omega

/-- Number of assignments ending at a particular pair of residues. -/
noncomputable def ways (w : List Bool) (s t : F) : ℕ := (endpoints w).count (s,t)

private theorem translate_count (zs : List (F×F)) (s t u v : F) :
    (zs.map (translate (u,v))).count (s,t) = zs.count (s-u,t-v) := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [List.map_cons,List.count_cons,List.count_cons,ih]
    simp only [beq_iff_eq,Prod.ext_iff,translate,eq_sub_iff_add_eq]

/-- Nine counters suffice at every word position. -/
theorem transfer (b : Bool) (w : List Bool) (s t : F) :
    ways (b::w) s t = ways w s t + ways w (s-step b) t + ways w s (t-step b) := by
  simp [ways,endpoints,translate_count,add_assoc]

/-- The mask sums over the integers, one entry per coloring of the input
word's indexed digits. -/
noncomputable def integerEndpoints : List Digit → List (ℤ×ℤ)
  | [] => [(0,0)]
  | d::ds =>
    let rows := integerEndpoints ds
    rows ++ rows.map (fun x => (x.1+term d,x.2)) ++ rows.map (fun x => (x.1,x.2+term d))

/-- Signed value of the word modulo three. -/
noncomputable def total (w : List Bool) : F := (w.map step).sum

private theorem phase_total (w : List Bool) : rem3 (phase w)=total w := by
  have move : ∀ b z, rem3 (turn b+z)=step b+rem3 z := by decide +kernel
  induction w with
  | nil => rfl
  | cons b w ih => simp only [phase,total,List.map_cons,List.sum_cons] at ih ⊢; rw [move,ih]

private theorem phase_parity (w : List Bool) : (phase w).val%2=w.length%2 := by
  have move : ∀ b z, (turn b+z).val%2=(z.val%2+1)%2 := by decide +kernel
  induction w with
  | nil => rfl
  | cons b w ih =>
    change (turn b + phase w).val%2=(w.length+1)%2
    rw [move,ih]; omega

/-- Twelve integer values give the centered marginals around the three
residue classes after the factor 3^⌊h/2⌋ is removed. -/
private noncomputable def ray (z : Phase) : ℤ :=
  match z.val with
  | 0 => 2 | 1 => 3 | 2 => 1 | 3 => 0 | 4 => -1 | 5 => -3
  | 6 => -2 | 7 => -3 | 8 => -1 | 9 => 0 | 10 => 1 | _ => 3

private noncomputable def coord (z : Phase) (s : F) : ℤ := ray (z - 4*(s.val:Phase))
/-- Correction coefficient for one pair of endpoint residues. -/
noncomputable def wave (z : Phase) (s t : F) : ℤ :=
  coord z s + coord z t + coord z (rem3 z-s-t)
private noncomputable def bump (z : Phase) : ℤ := if z.val%2=0 then 1 else 3

private theorem wave_step : ∀ (z : Phase) (s t : F) (b : Bool),
    bump z * wave (turn b+z) s t =
      wave z s t + wave z (s-step b) t + wave z s (t-step b) := by decide +kernel

private theorem wave_one : ∀ (b : Bool) (s t : F),
    9*(ways [b] s t:ℤ) = 3 + wave (turn b) s t := by decide +kernel

private theorem scale_step (w : List Bool) :
    (3:ℤ)^((w.length+1)/2) = 3^(w.length/2)*bump (phase w) := by
  unfold bump
  rw [phase_parity]
  split_ifs with even
  · rw [show (w.length+1)/2=w.length/2 by omega,mul_one]
  · rw [show (w.length+1)/2=w.length/2+1 by omega,pow_succ]

/-- The entire nine-cell histogram has a closed form as soon as the
word is nonempty. The common phase records the signed excess modulo 12. -/
theorem histogram (w : List Bool) (ne : w≠[]) (s t : F) :
    9*(ways w s t:ℤ)=(3:ℤ)^w.length + 3^(w.length/2)*wave (phase w) s t := by
  induction w generalizing s t with
  | nil => contradiction
  | cons b w ih =>
    by_cases empty : w=[]
    · subst w; simpa [phase] using wave_one b s t
    · have h₀ := ih empty s t
      have h₁ := ih empty (s-step b) t
      have h₂ := ih empty s (t-step b)
      have stepEq := wave_step (phase w) s t b
      rw [transfer,Nat.cast_add,Nat.cast_add,List.length_cons,scale_step,pow_succ]
      change _=3^w.length*3+3^(w.length/2)*bump (phase w)*wave (turn b+phase w) s t
      linear_combination h₀ + h₁ + h₂ - (3:ℤ)^(w.length/2)*stepEq

/-- A nonsquare modulo three is exactly the residue two. -/
noncomputable def bad (n s t : F) : Bool := (n-s-t)^2-4*s*t == 2

private theorem support : ∀ (n s t : F), n≠0 →
    (if bad n s t then (1:ℕ) else 0) =
      (if (s,t)==(n,-n) then 1 else 0) + (if (s,t)==(-n,n) then 1 else 0) +
      (if (s,t)==(-n,-n) then 1 else 0) := by decide +kernel

private theorem count_support (zs : List (F×F)) (n : F) (nz : n≠0) :
    (zs.filter (fun z => bad n z.1 z.2)).length =
      zs.count (n,-n) + zs.count (-n,n) + zs.count (-n,-n) := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [List.filter_cons]
    simp only [List.count_cons]
    have eq := support n z.1 z.2 nz
    cases h : bad n z.1 z.2 <;> simp [h] at eq ⊢ <;> omega

/-- Reuse the same nine suffix counts at every prefix. Each of the three
bad endpoints translates by the two already assigned prefix sums. -/
theorem suffix_rejected (w : List Bool) (n s t : F) (nz : n≠0) :
    ((endpoints w).filter (fun z => bad n (z.1+s) (z.2+t))).length =
      ways w (n-s) (-n-t) + ways w (-n-s) (n-t) + ways w (-n-s) (-n-t) := by
  have eq := count_support ((endpoints w).map (translate (s,t))) n nz
  rw [List.filter_map,List.length_map,translate_count,translate_count,translate_count] at eq
  exact eq

/-- Exact number rejected among all three-way assignments. -/
noncomputable def rejected (w : List Bool) : ℕ := ((endpoints w).filter (fun z => bad (total w) z.1 z.2)).length

/-- Sign of the difference from one third for an input coprime to three. -/
noncomputable def orient (z : Phase) : ℤ := if z.val<3 ∨ 10≤z.val then -1 else 1

/-- When three divides the represented input the reduced discriminant is a
square for every coloring. The modulo-three sieve then removes nothing. -/
theorem rejected_zero (w : List Bool) (zero : total w=0) : rejected w=0 := by
  have all : ∀ s t : F, bad 0 s t=false := by decide
  simp [rejected,zero,all]

private theorem wave_bad : ∀ z : Phase, rem3 z≠0 →
    wave z (rem3 z) (-(rem3 z)) + wave z (-(rem3 z)) (rem3 z) +
      wave z (-(rem3 z)) (-(rem3 z)) =
      (if z.val%2=0 then 3 else 9)*orient z := by decide +kernel

private theorem sign_abs (z : Phase) : |orient z|=1 := by unfold orient; split_ifs <;> decide

/-- For a known signed word the correction to one third is signed and exact. -/
theorem exact_phase (w : List Bool) (nz : total w≠0) :
    (rejected w:ℤ) - 3^(w.length-1) = (3:ℤ)^((w.length-1)/2)*orient (phase w) := by
  have ne : w≠[] := by rintro rfl; exact nz rfl
  have pos := List.length_pos_iff.mpr ne
  have eq := count_support (endpoints w) (total w) nz
  change rejected w = ways w (total w) (-(total w)) + ways w (-(total w)) (total w) +
    ways w (-(total w)) (-(total w)) at eq
  have fixed := wave_bad (phase w) (phase_total w ▸ nz)
  rw [phase_total,phase_parity] at fixed
  have hh : 9*(rejected w:ℤ) = 3*3^w.length + (3:ℤ)^(w.length/2)*
      (if w.length%2=0 then 3 else 9)*orient (phase w) := by
    rw [eq,Nat.cast_add,Nat.cast_add]
    linear_combination histogram w ne (total w) (-(total w)) +
      histogram w ne (-(total w)) (total w) + histogram w ne (-(total w)) (-(total w)) +
      (3:ℤ)^(w.length/2)*fixed
  have pw : (3:ℤ)^w.length=3^(w.length-1)*3 := by
    conv_lhs => rw [show w.length=w.length-1+1 by omega,pow_succ]
  rw [pw] at hh
  by_cases even : w.length%2=0
  · rw [if_pos even, show w.length/2=(w.length-1)/2+1 by omega,pow_succ] at hh
    linarith
  · rw [if_neg even, show w.length/2=(w.length-1)/2 by omega] at hh
    linarith

/-- A fixed-word replacement for a uniformity heuristic. When the input
is a unit modulo three, the rejected count differs from 3^(h-1) by exactly
3^((h-1)/2), where h is the number of signed digits. -/
theorem exact_rejection (w : List Bool) (nz : total w≠0) :
    |(rejected w:ℤ) - 3^(w.length-1)| = (3:ℤ)^((w.length-1)/2) := by
  rw [exact_phase w nz,abs_mul,sign_abs,mul_one,abs_of_nonneg (by positivity)]

/-- The nonzero residue sign of an actual signed binary digit. -/
noncomputable def direction (digit : Digit) : Bool := decide ((term digit : F)=1)

private theorem step_direction (digit : Digit) : step (direction digit)=(term digit : F) := by
  have p : (2:F)≠0 := by decide
  have nz : (term digit : F)≠0 := by
    cases b : digit.2 <;> simp [term,sign,b,p]
  have cases₃ : ∀ x : F, x≠0 → x=1 ∨ x= -1 := by decide
  rcases cases₃ _ nz with h|h <;> simp [direction,step,h]; decide

/-- Reducing all integer mask endpoints modulo three gives exactly the
residue assignment list, preserving every multiplicity. -/
theorem reduce_integer (xs : List Digit) :
    (integerEndpoints xs).map (fun x => ((x.1:F),(x.2:F))) = endpoints (xs.map direction) := by
  induction xs with
  | nil => rfl
  | cons d xs ih =>
    simp only [integerEndpoints,List.map_append,List.map_map,List.map_cons,endpoints,←ih]
    simp [translate,Function.comp_def,step_direction]

theorem word_total (xs : List Digit) : total (xs.map direction)=(value xs:F) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change step (direction x)+total (xs.map direction)=((term x+value xs:ℤ):F)
    rw [Int.cast_add,step_direction,ih]

/-- Every canonical product-only word has the predicted rejection count
when three does not divide the input. The formula also holds with repeated
digit positions for any supplied word representing the same integer. -/
theorem public_word (N : ℕ) (nz : ¬3∣N) :
    |(rejected ((target N).map direction):ℤ) - 3^((target N).length-1)| =
      (3:ℤ)^(((target N).length-1)/2) := by
  have char : (N:F)≠0 := by simpa only [ne_eq,ZMod.natCast_zmod_eq_zero_iff_dvd] using nz
  have nonzero : total ((target N).map direction)≠0 := by
    rw [word_total,(target_spec N).1,Int.cast_natCast]; exact char
  simpa only [List.length_map] using exact_rejection _ nonzero

/-- All rejected colorings occupy both observed groups. Empty groups can
therefore be excluded from the starting count without changing the numerator. -/
theorem occupied : ∀ n s t : F, bad n s t=true → s≠0 ∧ t≠0 := by decide +kernel

/-- Rejection certifies that the original integer discriminant is a nonsquare. -/
theorem sound {N S T : ℤ} (reject : bad (N:F) (S:F) (T:F)=true) :
    ¬IsSquare (SignedBandQuadratic.discriminant N S T) := by
  rintro ⟨r,eq⟩
  have mark : (N-S-T:F)^2-4*(S:F)*T=2 := beq_iff_eq.mp reject
  have lift := congrArg (Int.castRingHom F) eq
  simp [SignedBandQuadratic.discriminant] at lift
  have impossible : ∀ x:F, x*x≠2 := by decide
  exact impossible r (lift.symm.trans mark)

end PrimeFactors.SignedBandResidueSieve
