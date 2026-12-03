import PrimeFactors.CubicDiscriminantWindow

/-! Exact fixed-work comparison with ordinary nonunits on consecutive integers. -/
namespace PrimeFactors.CubicDiscriminantWindowBaseline

open Finset CubicDiscriminantWindow CubicDiscriminantWindowCounts
open scoped Classical
open private castCRT sample from PrimeFactors.CubicDiscriminantWindow
variable {p q H : ℕ} [Fact p.Prime] [Fact q.Prime]

noncomputable def plainMiss (p q L : ℕ) [Fact p.Prime] [Fact q.Prime] :=
  univ.filter fun t : ZMod (p*q)=>∀j<L,(t.val+j).Coprime (p*q)

private noncomputable def offsets (p L : ℕ) := (range L).image (fun j : ℕ=>(j:ZMod p))

private theorem offsets_size (p L : ℕ) [NeZero p] : (offsets p L).card=min L p:=by
  by_cases small:L≤p
  · rw [min_eq_left small,offsets,card_image_of_injOn,card_range]
    intro i hi j hj eq
    have iLt:=(mem_range.mp hi).trans_le small
    have jLt:=(mem_range.mp hj).trans_le small
    simpa only [Nat.mod_eq_of_lt iLt,Nat.mod_eq_of_lt jLt] using
      (ZMod.natCast_eq_natCast_iff' i j p).mp eq
  · have E : offsets p L=univ:=by
      refine eq_univ_of_forall (fun x=>mem_image.mpr ⟨x.val,mem_range.mpr (by have :=x.val_lt;omega),ZMod.natCast_zmod_val x⟩)
    rw [E,card_univ,ZMod.card,min_eq_right (by omega)]

private theorem loc (p L t : ℕ) [Fact p.Prime] :
    -(t:ZMod p)∉offsets p L ↔ ∀j<L,(t+j).Coprime p:=by
  simp only [offsets,mem_image,mem_range,not_exists,not_and]
  apply forall_congr' (fun j=>imp_congr_right (fun _=>?_))
  rw [Nat.coprime_comm,(Fact.out : p.Prime).coprime_iff_not_dvd,←ZMod.natCast_zmod_eq_zero_iff_dvd,Nat.cast_add]
  exact not_congr ⟨fun h=>by rw [h];ring,fun h=>by linear_combination h⟩

/-- This count remains valid when L reaches either modulus. -/
theorem plain_count (co : p.Coprime q) (L : ℕ) : (plainMiss p q L).card=(p-L)*(q-L) := by
  let e:=(ZMod.chineseRemainder co).toEquiv.trans ((Equiv.neg _).prodCongr (Equiv.neg _))
  have E : (plainMiss p q L).map e.toEmbedding=(offsets p L)ᶜ×ˢ(offsets q L)ᶜ:=by
    ext z;obtain ⟨t,rfl⟩:=e.surjective z
    rw [mem_map_equiv,e.symm_apply_apply]
    have pos : e t=(-(t.val:ZMod p),-(t.val:ZMod q)):=by
      change (-(ZMod.chineseRemainder co t).1,-(ZMod.chineseRemainder co t).2)=_
      rw [castCRT]
    rw [pos,mem_product,mem_compl,mem_compl,loc,loc]
    simp only [plainMiss,mem_filter,mem_univ,true_and,Nat.coprime_mul_iff_right]
    exact ⟨fun h=>⟨fun j hj=>(h j hj).1,fun j hj=>(h j hj).2⟩,
      fun h j hj=>⟨h.1 j hj,h.2 j hj⟩⟩
  have C:=congrArg card E
  simp only [card_map,card_product,card_compl,ZMod.card,offsets_size] at C
  have sub (n : ℕ) : n-min L n=n-L:=by omega
  rwa [sub,sub] at C

/-- For every window length the ordinary scan at twice the length has at
least the probability of detecting one or more zeros. At short lengths it
attains exactly the same probability. -/
theorem compare (co : p.Coprime q) (op : p≠2) (oq : q≠2) (H : ℕ) :
    (plainMiss p q (2*H)).card≤(population p q H 0).card ∧
    (4*(H-1)+27<p → 4*(H-1)+27<q → (plainMiss p q (2*H)).card=(population p q H 0).card) := by
  rw [plain_count co]
  constructor
  · rw [sample co op oq]
    simpa only [ZMod.card] using optimal (localCode p H) (localCode q H)
  · intro rp rq;exact (law co rp rq).2.1.symm

end PrimeFactors.CubicDiscriminantWindowBaseline
