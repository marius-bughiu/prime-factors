import PrimeFactors.CubicDiscriminantWindowCounts

/-! Literal short-window observations for the trace-three cubic, transported
to two translates per prime. -/
namespace PrimeFactors.CubicDiscriminantWindow

open Finset CubicDiscriminantGate CubicDiscriminantFiberThree CubicDiscriminantWindowCounts
open scoped Classical
variable {p q H : ℕ} [Fact p.Prime] [Fact q.Prime]

def offset {H : ℕ} (a : Slot H) := 4*a.1.val+(if a.2 then 27 else 0)

noncomputable def localCode (p H : ℕ) (a : Slot H) : ZMod p:=offset a

omit [Fact p.Prime] in
theorem separated (room : 4*(H-1)+27<p) : Function.Injective (localCode p H) := by
  intro a b eq
  have cap (u : Slot H) : offset u<p:=by
    have :=u.1.isLt
    unfold offset;split <;> omega
  have raw:=(ZMod.natCast_eq_natCast_iff' (offset a) (offset b) p).mp eq
  rw [Nat.mod_eq_of_lt (cap a),Nat.mod_eq_of_lt (cap b)] at raw
  rcases a with ⟨i,x⟩;rcases b with ⟨j,y⟩
  change 4*i.val+(if x then 27 else 0)=4*j.val+(if y then 27 else 0) at raw
  cases x <;> cases y <;> simp [Fin.ext_iff] at raw ⊢ <;> omega

/-- Each member is one of the H successive inverse coefficients whose
ordinary integer discriminant has Jacobi symbol zero at the entire product. -/
noncomputable def window (p q H : ℕ) [Fact p.Prime] [Fact q.Prime] (t : ZMod (p*q)) : Finset (Fin H) :=
  univ.filter fun i=>jacobiSym (disc 3 ((t.val:ℤ)+i.val)) (p*q)=0

private noncomputable def axis {p : ℕ} [Fact p.Prime] (op : p≠2) : ZMod p ≃ ZMod p :=
  (Equiv.subLeft (3:ZMod p)).trans (Equiv.mulLeft₀ 4 (by
    rw [show (4:ZMod p)=2*2 by norm_num];exact mul_ne_zero (two_ne op) (two_ne op)))

private noncomputable def coordinates (co : p.Coprime q) (op : p≠2) (oq : q≠2) :
    ZMod (p*q)≃ZMod p×ZMod q:=(ZMod.chineseRemainder co).toEquiv.trans ((axis op).prodCongr (axis oq))

private theorem local_zero (op : p≠2) (t : ZMod p) (i : Fin H) :
    disc 3 (t+i.val)=0 ↔ ∃b,localCode p H (i,b)=axis op t := by
  rw [factor,mul_eq_zero,pow_eq_zero_iff (by decide : 2≠0)]
  have four : (4:ZMod p)≠0:=by rw [show (4:ZMod p)=2*2 by norm_num];exact mul_ne_zero (two_ne op) (two_ne op)
  change _ ↔ ∃b,((offset (i,b):ℕ):ZMod p)=4*(3-t)
  constructor
  · rintro (a|a)
    · refine ⟨true,?_⟩;simp only [offset,if_true,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];linear_combination -a
    · refine ⟨false,?_⟩;simp only [offset,Bool.false_eq_true,if_false,Nat.add_zero,Nat.cast_mul,Nat.cast_ofNat]
      linear_combination 4*a
  · rintro ⟨b,h⟩
    cases b
    · right;simp only [offset,Bool.false_eq_true,if_false,Nat.add_zero,Nat.cast_mul,Nat.cast_ofNat] at h
      apply (mul_eq_zero.mp (show 4*(t+i.val-3)=0 by linear_combination h)).resolve_left four
    · left;simp only [offset,if_true,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
      linear_combination -h

private theorem castCRT (co : p.Coprime q) (x : ZMod (p*q)) :
    ZMod.chineseRemainder co x=((x.val:ZMod p),(x.val:ZMod q)):=by
  have eq:=congrArg (ZMod.chineseRemainder co) (ZMod.natCast_zmod_val x)
  rw [map_natCast] at eq;exact eq.symm

private theorem observed (co : p.Coprime q) (op : p≠2) (oq : q≠2) (t : ZMod (p*q)) :
    window p q H t=sites (localCode p H) (localCode q H) (coordinates co op oq t) := by
  ext i
  have E : coordinates co op oq t=(axis op (t.val:ZMod p),axis oq (t.val:ZMod q)):=by
    change (axis op (ZMod.chineseRemainder co t).1,axis oq (ZMod.chineseRemainder co t).2)=_
    rw [castCRT]
  simp only [window,mem_filter,mem_univ,true_and,sites,mem_union,localSites,E]
  rw [CubicDiscriminantPopulation.symbol_zero]
  simp only [CubicDiscriminantGate.regular_iff,not_not,Int.cast_ofNat,Int.cast_add,Int.cast_natCast,
    local_zero op,local_zero oq]

noncomputable def population (p q H k : ℕ) [Fact p.Prime] [Fact q.Prime]:=
  univ.filter fun t : ZMod (p*q)=>(window p q H t).card=k

private theorem sample (co : p.Coprime q) (op : p≠2) (oq : q≠2) (k : ℕ) :
    (population p q H k).card=(bucket (localCode p H) (localCode q H) k).card := by
  let e:=coordinates co op oq
  have E : (population p q H k).map e.toEmbedding=bucket (localCode p H) (localCode q H) k:=by
    ext z;obtain ⟨t,rfl⟩:=e.surjective z
    rw [mem_map_equiv,e.symm_apply_apply]
    simp only [population,bucket,mem_filter,mem_univ,true_and,observed co op oq,e]
  simpa only [card_map] using congrArg card E

/-- Distribution on every shift, before doing any sampling or approximation. -/
theorem law (co : p.Coprime q) (rp : 4*(H-1)+27<p) (rq : 4*(H-1)+27<q) :
    (∀t,(window p q H t).card≤2) ∧
    (population p q H 0).card=(p-2*H)*(q-2*H) ∧
    (population p q H 2).card=4*H*(H-1) := by
  have op : p≠2:=by omega
  have oq : q≠2:=by omega
  have fi:=separated rp;have gi:=separated rq
  refine ⟨fun t=>?_,?_,?_⟩
  · rw [observed co op oq];exact cap _ _ fi gi _
  · rw [sample co op oq,misses _ _ fi gi,ZMod.card,ZMod.card]
  · rw [sample co op oq,doubles _ _ fi gi]

end PrimeFactors.CubicDiscriminantWindow
