import PrimeFactors.CubicPowerPermutationCriterion

/-! The two literal product-index values over Z/(pq) decompose as the
partner coefficient maps over the two prime fields. -/
namespace PrimeFactors.CubicPowerPermutation

open CubicIrreducibleFamily CubicCoefficientSampling CubicPartnerReadings

noncomputable def coefficientMap {n : ℕ} [NeZero n] (j : ℕ) (r : Row n) : Row n :=
  (moment r.1.val r.2.val j,moment r.2.val r.1.val j)

private theorem same_moment {R : Type*} [CommRing R] {a b c d : ℤ}
    (A : (a:R)=c) (B : (b:R)=d) (j : ℕ) :
    (moment a b j:R)=(moment c d j:R) := by
  suffices all : ∀j, ((terms a b j).1:R)=(terms c d j).1 ∧
      ((terms a b j).2.1:R)=(terms c d j).2.1 ∧ ((terms a b j).2.2:R)=(terms c d j).2.2 from (all j).1
  intro k;induction k with
  | zero=>simp only [terms,Int.cast_sub,Int.cast_pow,Int.cast_mul,A,B,and_self]
  | succ k h=>
    simp only [terms,Int.cast_add,Int.cast_sub,Int.cast_mul,h.1,h.2.1,h.2.2,A,B,and_self]

private theorem map_read {n m : ℕ} [NeZero n] [NeZero m] (f : ZMod n→+*ZMod m) (r s : ZMod n) (j : ℕ) :
    f (moment r.val s.val j:ZMod n)=(moment (f r).val (f s).val j:ZMod m) := by
  rw [map_intCast]
  have lift (x : ZMod n) : ((x.val:ℤ):ZMod m)=((f x).val:ℤ) := by
    rw [Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val,←map_natCast f x.val,ZMod.natCast_zmod_val]
  exact same_moment (lift _) (lift _) _

theorem crt {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (co : p.Coprime q) (r : Row (p*q)) :
    rowCRT co (coefficientMap (p*q) r)=
      (powerRow q (rowCRT co r).1,powerRow p (rowCRT co r).2) := by
  let e:=ZMod.chineseRemainder co
  let l:=(RingHom.fst (ZMod p) (ZMod q)).comp e.toRingHom
  let t:=(RingHom.snd (ZMod p) (ZMod q)).comp e.toRingHom
  have swap (s : Row q) : powerRow (p*q) s=powerRow p s:=
    (congrArg (fun k=>powerRow k s) (Nat.mul_comm p q)).trans (product_index _ _)
  rw [←product_index (rowCRT co r).1,←swap (rowCRT co r).2]
  apply Prod.ext <;> apply Prod.ext
  · exact map_read l r.1 r.2 _
  · exact map_read l r.2 r.1 _
  · exact map_read t r.1 r.2 _
  · exact map_read t r.2 r.1 _

/-- Equal product measurements force equality of both input coefficients
in every prime component whose partner-power map is injective. -/
theorem collision_inputs {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (co : p.Coprime q)
    {r s : Row (p*q)} (eq : coefficientMap (p*q) r=coefficientMap (p*q) s) :
    (Function.Injective (powerRow (p:=p) q) → (rowCRT co r).1=(rowCRT co s).1) ∧
    (Function.Injective (powerRow (p:=q) p) → (rowCRT co r).2=(rowCRT co s).2) := by
  have reduced:=congrArg (rowCRT co) eq
  rw [crt,crt] at reduced
  exact ⟨fun h=>h (congrArg Prod.fst reduced),fun h=>h (congrArg Prod.snd reduced)⟩

/-- All pq squared coefficient choices, with no restriction on
irreducibility or separability. -/
theorem product_bijective {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (ne : p≠q) :
    Function.Bijective (coefficientMap (n:=p*q) (p*q)) ↔
      Function.Bijective (powerRow (p:=p) q) ∧ Function.Bijective (powerRow (p:=q) p) := by
  let co:=(Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr ne
  let e:=rowCRT co
  let L:=powerRow (p:=p) q;let R:=powerRow (p:=q) p
  let F:=coefficientMap (n:=p*q) (p*q)
  have link (r : Row (p*q)) : e (F r)=Prod.map L R (e r):=crt co r
  have eq : Prod.map L R=e ∘ F ∘ e.symm:=by
    funext u;simp only [Function.comp_apply,link,Equiv.apply_symm_apply]
  have conjugate : Function.Bijective F ↔ Function.Bijective (Prod.map L R) := by
    rw [eq];constructor
    · exact fun h=>e.bijective.comp (h.comp e.symm.bijective)
    · intro h
      have hh:=e.symm.bijective.comp (h.comp e.bijective)
      have cancel : (e.symm ∘ ((e ∘ F ∘ e.symm) ∘ e))=F:=by funext u;simp
      rwa [cancel] at hh
  rw [conjugate]
  constructor
  · intro h
    have li : Function.Injective L:=by
      intro a b eq
      exact congrArg Prod.fst (h.1 (show Prod.map L R (a,0)=Prod.map L R (b,0) from Prod.ext eq rfl))
    have ri : Function.Injective R:=by
      intro a b eq
      exact congrArg Prod.snd (h.1 (show Prod.map L R (0,a)=Prod.map L R (0,b) from Prod.ext rfl eq))
    refine ⟨⟨li,?_⟩,⟨ri,?_⟩⟩
    · intro a;obtain ⟨x,hx⟩:=h.2 (a,0);exact ⟨x.1,congrArg Prod.fst hx⟩
    · intro a;obtain ⟨x,hx⟩:=h.2 (0,a);exact ⟨x.2,congrArg Prod.snd hx⟩
  · rintro ⟨left,right⟩;exact left.prodMap right

end PrimeFactors.CubicPowerPermutation
