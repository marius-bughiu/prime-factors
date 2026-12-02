import Mathlib.Tactic
import Mathlib.Data.Nat.ModEq

/-! # A multiple whose boundary is isolated from three shorter periods -/

namespace PrimeFactors.OddPrefixIsolatedMultipleCount
open Finset
open scoped Classical

private def det (k n h M : ℕ) : ℤ := (k:ℤ)*n-(h:ℤ)*M
private def near (M n T k : ℕ) : Prop :=
  ∃ h, 0<(det k n h M).natAbs ∧ (det k n h M).natAbs≤T

/-- After removing the common factor from n and M, a quotient bucket and
the signed determinant determine k. A nonzero determinant of absolute value
at most T therefore accounts for at most 2T positions over a full period. -/
theorem nonzero_count {M n : ℕ} (mp : 0<M) (T : ℕ) :
    ((range M).filter (near M n T)).card≤2*T := by
  classical
  let g:=M.gcd n
  let L:=M/g
  let w:=n/g
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ mp
  have full : L*g=M := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have short : w*g=n := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have cop : L.Coprime w := Nat.coprime_div_gcd_div_gcd gp
  have lp : 0<L := by
    apply Nat.pos_of_ne_zero
    intro z; rw [z,zero_mul] at full; exact mp.ne' full.symm
  let S:=(range M).filter (near M n T)
  let pos (k:S):=(mem_filter.mp k.2).2.choose
  let z (k:S):=det k.1 w (pos k) L
  have zinfo (k:S) : 0<(z k).natAbs ∧ (z k).natAbs≤T/g := by
    have old:=(mem_filter.mp k.2).2.choose_spec
    change 0<(det k.1 n (pos k) M).natAbs ∧ (det k.1 n (pos k) M).natAbs≤T at old
    have eq : det k.1 n (pos k) M=z k*(g:ℤ) := by
      dsimp [z,det]; rw [←short,←full]; push_cast; ring
    rw [eq,Int.natAbs_mul,Int.natAbs_ofNat] at old
    exact ⟨Nat.pos_of_mul_pos_right old.1,(Nat.le_div_iff_mul_le gp).mpr old.2⟩
  let code (k:S) : Fin g × Bool × Fin (T/g) :=
    (⟨k.1/L, (Nat.div_lt_iff_lt_mul lp).mpr (by rw [Nat.mul_comm g L,full]; exact mem_range.mp (mem_filter.mp k.2).1)⟩,
      decide (z k<0),⟨(z k).natAbs-1, by have := zinfo k; omega⟩)
  have inject : Function.Injective code := by
    intro k k' eq
    have bucket : k.1/L=k'.1/L := congrArg (fun v : Fin g×Bool×Fin (T/g)=>v.1.val) eq
    have sign : decide (z k<0)=decide (z k'<0) := congrArg (fun v : Fin g×Bool×Fin (T/g)=>v.2.1) eq
    have magnitude : (z k).natAbs-1=(z k').natAbs-1 := congrArg (fun v : Fin g×Bool×Fin (T/g)=>v.2.2.val) eq
    have abs : (z k).natAbs=(z k').natAbs := by have := zinfo k; have := zinfo k'; omega
    have ze : z k=z k' := by
      rcases Int.natAbs_eq_natAbs_iff.mp abs with h|h
      · exact h
      · by_cases s : z k<0 <;> by_cases s' : z k'<0 <;> simp [s,s'] at sign <;> omega
    have residues : k.1*w≡k'.1*w [MOD L] := by
      apply Nat.modEq_iff_dvd.mpr
      refine ⟨(pos k':ℤ)-pos k,?_⟩
      change det k.1 w (pos k) L=det k'.1 w (pos k') L at ze
      unfold det at ze
      push_cast; linear_combination -ze
    have same := Nat.ModEq.cancel_right_of_coprime cop residues
    change k.1%L=k'.1%L at same
    apply Subtype.ext
    exact (Nat.div_add_mod k.1 L).symm.trans (by rw [bucket,same,Nat.div_add_mod])
  have bound:=Fintype.card_le_of_injective code inject
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at bound
  change S.card≤_
  have total:=Nat.div_mul_le_self T g
  calc S.card ≤ g*(2*(T/g)) := bound
       _ = 2*(T/g*g) := by ring
       _ ≤ 2*T := Nat.mul_le_mul_left 2 total

/-- Within every five consecutive candidate positions, a fixed shorter
period can coincide exactly at most once. -/
private theorem exact_count {M n : ℕ} (np : 0<n) (less : n<M) (B : ℕ) :
    ((range (5*B)).filter (fun i=>M∣(6*i+1)*n)).card≤B := by
  let g:=M.gcd n
  let L:=M/g
  let w:=n/g
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ (np.trans less)
  have full : L*g=M := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have short : w*g=n := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have cop : L.Coprime w := Nat.coprime_div_gcd_div_gcd gp
  have gl : g≤n := Nat.le_of_dvd np (Nat.gcd_dvd_right ..)
  have large : 1<L := by
    by_contra! h
    have le:=Nat.mul_le_mul_right g h
    rw [full,one_mul] at le
    exact (not_le_of_gt less) (le.trans gl)
  have reduced (k : ℕ) (hit : M∣k*n) : L∣k := by
    apply cop.dvd_of_dvd_mul_right
    have eq : L*g∣(k*w)*g := by rwa [full,Nat.mul_assoc,short]
    exact Nat.dvd_of_mul_dvd_mul_right gp eq
  have unique {i j : ℕ} (left : M∣(6*i+1)*n) (right : M∣(6*j+1)*n)
      (ord : i<j) (same : i/5=j/5) : False := by
    have a:=reduced _ left
    have b:=reduced _ right
    have diff:=Nat.dvd_sub b a
    have span : 6*j+1-(6*i+1)=6 ∨ 6*j+1-(6*i+1)=12 ∨
        6*j+1-(6*i+1)=18 ∨ 6*j+1-(6*i+1)=24 := by omega
    have factor : 6*j+1-(6*i+1)∣216 := by
      rcases span with e|e|e|e <;> rw [e] <;> decide
    have cc : (6*i+1).Coprime 6 := by simp [Nat.Coprime,Nat.mul_comm 6 i]
    have cc' : (6*i+1).Coprime 216 := cc.pow_right 3
    exact (by omega : L≠1) (Nat.eq_one_of_dvd_coprimes cc' a (diff.trans factor))
  have card : ((range (5*B)).filter (fun i=>M∣(6*i+1)*n)).card≤(range B).card := by
    apply card_le_card_of_injOn (fun i=>i/5)
    · intro i hi; have := mem_range.mp (mem_filter.mp hi).1; exact mem_range.mpr (by omega)
    · intro i hi j hj same
      have a:=(mem_filter.mp hi).2
      have b:=(mem_filter.mp hj).2
      exact le_antisymm (le_of_not_gt (fun z=>unique b a z same.symm)) (le_of_not_gt (fun z=>unique a b z same))
  simpa only [card_range] using card

/-- The selected numerator is a positive k ≡ 1 mod 6 with 3k ≤ M.
At every rival n and for every integer multiple hM with h natural, the
strict near-determinant inequality is excluded. -/
def Isolated (d M : ℕ) (ns : List ℕ) (k : ℕ) : Prop :=
  ∀n∈ns,∀h : ℕ, ¬ ((k*n:ℤ)-(h*M:ℕ)).natAbs*d<M*n

/-- Each counted index i corresponds to the distinct multiple k=6i+1. -/
noncomputable def candidates (d M : ℕ) (ns : List ℕ) (B : ℕ) : Finset ℕ :=
  (range (5*B)).filter (fun i=>Isolated d M ns (6*i+1))

noncomputable def good (d M : ℕ) (ns : List ℕ) : Finset ℕ := candidates d M ns (M/90)

private theorem det_bound {s d M n k h : ℕ} (sp : 0<s) (width : s*M≤d) (short : n<M)
    (close : (det k n h M).natAbs*d<M*n) : (det k n h M).natAbs≤M/s := by
  let z:=(det k n h M).natAbs
  have tight : s*z*M<n*M := by
    calc s*z*M=z*(s*M) := by ring
         _ ≤ z*d := Nat.mul_le_mul_left _ width
         _ < n*M := by rwa [Nat.mul_comm n M]
  have low := Nat.lt_of_mul_lt_mul_right tight
  exact (Nat.le_div_iff_mul_le sp).mpr (by rw [Nat.mul_comm]; exact low.le.trans short.le)

private theorem div_of_exact {k n h M : ℕ} (zero : (det k n h M).natAbs=0) :
    M∣k*n := by
  have e:=Int.natAbs_eq_zero.mp zero
  have z : (k:ℤ)*n=(h:ℤ)*M := sub_eq_zero.mp e
  have zn : k*n=h*M := by exact_mod_cast z
  exact ⟨h,zn.trans (Nat.mul_comm h M)⟩

/-- A packet count at a freely chosen positive determinant threshold and
number of packets. Neither parameter needs to divide the domain width. -/
theorem packet_count {s d M B : ℕ} (sp : 0<s) (mp : 0<M) (width : s*M≤d) (fit : 30*B≤M)
    (ns : List ℕ) (size : ns.length≤3) (bounds : ∀n∈ns, 0<n ∧ n<M) :
    2*B-6*(M/s)≤(candidates d M ns B).card := by
  let T:=M/s
  let C:=range (5*B)
  let A (n : ℕ):=C.filter (fun i=>M∣(6*i+1)*n)
  let Q (n : ℕ):=C.filter (fun i=>near M n T (6*i+1))
  let bad:=ns.toFinset.biUnion (fun n=>A n ∪ Q n)
  have lim (i : ℕ) (hi : i∈C) : 6*i+1<M := by
    have cap:=mem_range.mp hi
    omega
  have qb (n : ℕ) : (Q n).card≤2*T := by
    have sub : (Q n).card≤((range M).filter (near M n T)).card := by
      apply card_le_card_of_injOn (fun i=>6*i+1)
      · intro i hi
        have h:=mem_filter.mp hi
        exact mem_filter.mpr ⟨mem_range.mpr (lim i h.1),h.2⟩
      · intro i _ j _ eq; change 6*i+1=6*j+1 at eq; omega
    exact sub.trans (nonzero_count mp T)
  have badBound : bad.card≤3*(B+2*T) := by
    calc bad.card ≤ ∑n∈ns.toFinset,(A n ∪ Q n).card := card_biUnion_le
         _ ≤ ∑_n∈ns.toFinset,(B+2*T) := by
           apply sum_le_sum
           intro n hn
           have h:=bounds n (List.mem_toFinset.mp hn)
           exact (card_union_le ..).trans (Nat.add_le_add (exact_count h.1 h.2 B) (qb n))
         _ ≤ 3*(B+2*T) := by
           simp only [sum_const,nsmul_eq_mul]
           exact Nat.mul_le_mul_right _ (ns.toFinset_card_le.trans size)
  have cover : C⊆bad∪candidates d M ns B := by
    intro i hi
    by_cases keep : Isolated d M ns (6*i+1)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,keep⟩)
    · unfold Isolated at keep
      push_neg at keep
      obtain ⟨n,hn,h,close⟩:=keep
      apply mem_union_left
      apply mem_biUnion.mpr
      refine ⟨n,List.mem_toFinset.mpr hn,?_⟩
      have held : (det (6*i+1) n h M).natAbs*d<M*n := by simpa [det] using close
      by_cases zero : (det (6*i+1) n h M).natAbs=0
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,div_of_exact zero⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,h,Nat.pos_of_ne_zero zero,
          det_bound sp width (bounds n hn).2 held⟩)
  have room := (card_le_card cover).trans (card_union_le ..)
  change (range (5*B)).card≤bad.card+(candidates d M ns B).card at room
  rw [card_range] at room
  change 2*B-6*T≤_
  omega

/-- The original one-third count. -/
theorem count_isolated {d M : ℕ} (big : 1024≤M) (width : 1024*M≤d) (ns : List ℕ)
    (size : ns.length≤3) (bounds : ∀n∈ns, 0<n ∧ n<M) :
    2*(M/90)-6*(M/1024)≤(good d M ns).card :=
  packet_count (by decide : 0<1024) (by omega) width (by omega) ns size bounds

theorem exists_isolated_multiple {d M : ℕ} (big : 1024≤M) (small : 1024*M≤d)
    (ns : List ℕ) (size : ns.length≤3) (bounds : ∀n∈ns, 0<n ∧ n<M) :
    ∃ k : ℕ, 0<k ∧ 3*k≤M ∧
      ∀n∈ns,∀h : ℕ, ¬ ((k*n:ℤ)-(h*M:ℕ)).natAbs*d<M*n := by
  have num:=count_isolated big small ns size bounds
  have enough : 0<(good d M ns).card := by omega
  obtain ⟨i,hi⟩:=card_pos.mp enough
  obtain ⟨bound,ok⟩:=mem_filter.mp hi
  have room:=mem_range.mp bound
  exact ⟨6*i+1,by omega,by omega,ok⟩

/-- Lower population of isolated candidate multiples not past the 1/H
cutoff. The hypothesis on the grid width is linear in H and M. -/
theorem early_count {d M H : ℕ} (hp : 0<H) (mp : 0<M) (width : (120*H)*M≤d)
    (ns : List ℕ) (size : ns.length≤3) (bounds : ∀n∈ns, 0<n ∧ n<M) :
    2*(M/(30*H))-6*(M/(120*H))≤(candidates d M ns (M/(30*H))).card := by
  have hp' : 0<30*H:=by omega
  have fit : 30*(M/(30*H))≤M := by
    have le:=Nat.mul_le_mul_right (M/(30*H)) (by omega : 30≤30*H)
    exact le.trans (Nat.mul_div_le _ _)
  exact packet_count (by omega) mp width fit ns size bounds

/-- Every counted index gives a genuine isolated numerator strictly before
the cutoff. Different indices give distinct numerators. -/
theorem early_member {d M H i : ℕ} (hp : 0<H) {ns : List ℕ}
    (mem : i∈candidates d M ns (M/(30*H))) :
    0<6*i+1 ∧ (6*i+1)%6=1 ∧ H*(6*i+1)<M ∧ Isolated d M ns (6*i+1) := by
  obtain ⟨idx,keep⟩:=mem_filter.mp mem
  have cap:=mem_range.mp idx
  refine ⟨by omega,by omega,?_,keep⟩
  have less : 6*i+1<30*(M/(30*H)) := by omega
  calc H*(6*i+1)<H*(30*(M/(30*H))) := Nat.mul_lt_mul_of_pos_left less hp
       _ = (30*H)*(M/(30*H)) := by ring
       _ ≤ M := Nat.mul_div_le _ _

/-- An isolated k occurs by M/H. Below the first full packet threshold,
k=1 suffices because every nonzero integer determinant is already too big. -/
private theorem early_witness {d M H : ℕ} (hp : 0<H) (room : H≤M) (width : (120*H)*M≤d)
    (ns : List ℕ) (size : ns.length≤3) (bounds : ∀n∈ns, 0<n ∧ n<M) :
    ∃ k : ℕ, 0<k ∧ H*k≤M ∧ (H<M → H*k<M) ∧ Isolated d M ns k := by
  have mp:=hp.trans_le room
  have sp : 0<120*H := by omega
  by_cases small : M<120*H
  · refine ⟨1,by decide,by simpa using room,by simp,?_⟩
    intro n hn h close
    have held : (det 1 n h M).natAbs*d<M*n := by simpa [det] using close
    have near:=det_bound sp width (bounds n hn).2 held
    rw [Nat.div_eq_of_lt small] at near
    have hit:=div_of_exact (Nat.eq_zero_of_le_zero near)
    exact Nat.not_dvd_of_pos_of_lt (bounds n hn).1 (bounds n hn).2 (by simpa using hit)
  · let T:=M/(120*H)
    let B:=M/(30*H)
    have tp : 0<T := Nat.div_pos (by omega) sp
    have room' : 4*T≤B := by
      apply (Nat.le_div_iff_mul_le (by omega : 0<30*H)).mpr
      calc 4*T*(30*H)=T*(120*H) := by ring
           _ ≤ M := Nat.div_mul_le_self ..
    have bound:=early_count hp mp width ns size bounds
    change 2*B-6*T≤(candidates d M ns B).card at bound
    obtain ⟨i,hi⟩:=card_pos.mp (by omega : 0<(candidates d M ns B).card)
    obtain ⟨positive,_,early,keep⟩:=early_member hp hi
    exact ⟨6*i+1,positive,early.le,fun _=>early,keep⟩

theorem early_exists {d M H : ℕ} (hp : 0<H) (room : H≤M) (width : (120*H)*M≤d)
    (ns : List ℕ) (size : ns.length≤3) (bounds : ∀n∈ns, 0<n ∧ n<M) :
    ∃ k : ℕ, 0<k ∧ H*k≤M ∧ Isolated d M ns k := by
  obtain ⟨k,positive,early,_,isolated⟩:=early_witness hp room width ns size bounds
  exact ⟨k,positive,early,isolated⟩

/-- Under strict room, the witness is strictly earlier than the cutoff. -/
theorem early_strict {d M H : ℕ} (hp : 0<H) (room : H<M) (width : (120*H)*M≤d)
    (ns : List ℕ) (size : ns.length≤3) (bounds : ∀n∈ns, 0<n ∧ n<M) :
    ∃ k : ℕ, 0<k ∧ H*k<M ∧ Isolated d M ns k := by
  obtain ⟨k,positive,_,early,isolated⟩:=early_witness hp room.le width ns size bounds
  exact ⟨k,positive,early room,isolated⟩

/-- Different candidate indices have disjoint pairs of neighboring grid
sites. If at least one of the two sites is observed for every candidate,
the observation set is at least as large as the candidate set. -/
theorem adjacent_count {M d : ℕ} (mp : 0<M) (wide : M≤d) (choices sites : Finset ℕ)
    (hits : ∀i∈choices,let t:=((6*i+1)*d-1)/M; t∈sites ∨ t+1∈sites) :
    choices.card≤sites.card := by
  let loc (i : ℕ):=((6*i+1)*d-1)/M
  let pick (i : ℕ):=if loc i∈sites then loc i else loc i+1
  have within (i : ℕ) : loc i≤pick i ∧ pick i≤loc i+1 := by dsimp [pick]; split_ifs <;> omega
  have far {i j : ℕ} (lt : i<j) : loc i+2≤loc j := by
    have gap : (6*i+1)*d+2*M≤(6*j+1)*d := by
      calc (6*i+1)*d+2*M ≤ (6*i+1)*d+2*d := Nat.add_le_add_left (Nat.mul_le_mul_left 2 wide) _
           _ = (6*i+3)*d := by ring
           _ ≤ (6*j+1)*d := Nat.mul_le_mul_right d (by omega)
    have pos : 0<(6*i+1)*d:=Nat.mul_pos (by omega) (mp.trans_le wide)
    have base:=Nat.div_mul_le_self ((6*i+1)*d-1) M
    apply (Nat.le_div_iff_mul_le mp).mpr
    change (loc i+2)*M≤(6*j+1)*d-1
    change loc i*M≤(6*i+1)*d-1 at base
    rw [Nat.add_mul]
    omega
  apply card_le_card_of_injOn pick
  · intro i hi
    have pair : loc i∈sites ∨ loc i+1∈sites:=hits i hi
    by_cases h : loc i∈sites <;> simp [pick,h,pair.resolve_left] at *
  · intro i _ j _ eq
    have a:=within i; have b:=within j
    rcases lt_trichotomy i j with ij|ij|ji
    · have h:=far ij; omega
    · exact ij
    · have h:=far ji; omega

end PrimeFactors.OddPrefixIsolatedMultipleCount
