import PrimeFactors.NinthPrefixStopping
import PrimeFactors.JointDyadicPrimeFrequency

/-! # Mean stopping fraction for the width-128 prefix policy on prime products

We average the fraction J/128 over actual products in the two separated
prime intervals, conditioning on their product being one modulo eight. Each
product has its own observed stopping numerator J. The two BMOR endpoint
estimates are explicit premises. -/

namespace PrimeFactors.NinthStoppingPrimeFrequency

open Finset JointDyadicPrimeFrequency NinthPrefixStopping
open private PrimeFactors.JointDyadicPrimeFrequency.loc PrimeFactors.JointDyadicPrimeFrequency.res_inj
  from PrimeFactors.JointDyadicPrimeFrequency
open private PrimeFactors.NinthPrefixStopping.member from PrimeFactors.NinthPrefixStopping
open private PrimeFactors.LastGridPrimeFrequency.center_pos from PrimeFactors.LastGridPrimeFrequency

set_option maxRecDepth 4096

attribute [local irreducible] LastGridPrimeFrequency.band

private theorem endings {z : Pair} {c : Cell} (h : z∈rectangle c) :
    z.1%128=residue c.1 ∧ z.2%128=residue c.2 := by
  rw [rectangle,mem_product] at h
  exact ⟨(PrimeFactors.JointDyadicPrimeFrequency.loc.mp h.1).2.1,
    (PrimeFactors.JointDyadicPrimeFrequency.loc.mp h.2).2.1⟩

private theorem disjoint {a b : Cell} (ne : a≠b) : Disjoint (rectangle a) (rectangle b) := by
  apply disjoint_left.mpr
  intro z za zb
  obtain ⟨ap,aq⟩:=endings za
  obtain ⟨bp,bq⟩:=endings zb
  exact ne (Prod.ext (PrimeFactors.JointDyadicPrimeFrequency.res_inj (ap.symm.trans bp))
    (PrimeFactors.JointDyadicPrimeFrequency.res_inj (aq.symm.trans bq)))

/-- Transfer any nonnegative integer weight which is constant on each
ordered residue cell. Both bounds use the same central prime-pair count. -/
theorem weighted_transfer {l r : ℝ} (left : LastGridPrimeFrequency.Endpoints false l)
    (right : LastGridPrimeFrequency.Endpoints true r) (C : Finset Cell) (w : Cell → ℕ) (f : Pair → ℕ)
    (locally : ∀ c∈C, ∀ z∈rectangle c, f z=w c) :
    let Z:=LastGridPrimeFrequency.center false*LastGridPrimeFrequency.center true
    ((∑ c∈C,w c : ℕ):ℝ)*(0.99808*Z) ≤ (∑ z∈population C,f z : ℕ) ∧
      ((∑ z∈population C,f z : ℕ):ℝ) ≤ (∑ c∈C,w c : ℕ)*(1.001921*Z) := by
  have exactSum : ∑ z∈population C,f z=∑ c∈C,w c*(rectangle c).card := by
    unfold population
    rw [sum_biUnion (fun a _ b _ h=>disjoint h)]
    apply sum_congr rfl
    intro c hc
    calc ∑ z∈rectangle c,f z = ∑ _z∈rectangle c,w c := sum_congr rfl (locally c hc)
         _ = _ := by simp [Nat.mul_comm]
  let Z:=LastGridPrimeFrequency.center false*LastGridPrimeFrequency.center true
  have box (c : Cell) : 0.99808*Z ≤ ((rectangle c).card:ℝ) ∧
      ((rectangle c).card:ℝ) ≤ 1.001921*Z := by
    simpa only [population,singleton_biUnion,card_singleton,Nat.cast_one,one_mul] using transfer left right {c}
  have lo := sum_le_sum (s:=C) fun c _=>mul_le_mul_of_nonneg_left (box c).1 (Nat.cast_nonneg (w c) (α:=ℝ))
  have hi := sum_le_sum (s:=C) fun c _=>mul_le_mul_of_nonneg_left (box c).2 (Nat.cast_nonneg (w c) (α:=ℝ))
  dsimp only
  rw [exactSum]
  push_cast
  simpa only [sum_mul] using And.intro lo hi

attribute [local irreducible] population rectangle

/-- Last numerator actually queried on the given product. -/
noncomputable def cutoff (N : ℕ) := ((policy N).run (observation N) 1).2

private noncomputable def cellCut (c : Cell) :=
  ((policy (residue c.1*residue c.2)).run (bit (residue c.1,residue c.2)) 1).2

private theorem cell_cut {c : Cell} (hc : c∈eligible) {z : Pair} (hz : z∈rectangle c) :
    cutoff (z.1*z.2)=cellCut c := by
  rcases z with ⟨p,q⟩
  have inside : (p,q)∈population eligible := by
    rw [population,mem_biUnion]; exact ⟨c,hc,hz⟩
  obtain ⟨pp,qp,_,_,_,_,one⟩:=JointDyadicPrimeFrequency.mem_sample.mp inside
  have run := run_residues pp qp (JointDyadicPrimeFrequency.full_size inside).2.1.ne one
  obtain ⟨pc,qc⟩:=endings hz
  change p%128=residue c.1 at pc
  change q%128=residue c.2 at qc
  have prod:=Nat.mul_mod p q 128
  rw [pc,qc] at prod run
  simpa only [cutoff,cellCut,policy,prod] using congrArg Prod.snd run

/-- Each hexadecimal digit records one last numerator. The table is checked
one decision tree at a time so its 64 inputs share the same tree reduction. -/
private noncomputable def digits : ℕ → ℕ
  | 0 => 0x5535763335764553364645433355737447375533345464633554675333675355
  | 1 => 0xff32f342244523775742734224392399993293422437247577325442243f23ff
  | 2 => 0x7264857378773266332488566888332662338886658842336623778737584627
  | 3 => 0x6465843284426533545424352445383443835442534245453356244823485646
  | 4 => 0x4c464c45c4364453434435475474347337434745745344343544634c54c464c4
  | 5 => 0x4327446567246434444342737444524444254447372434444346427656447234
  | 6 => 0xc9542c795752245654522756cc724959959427cc657225456542257597c2459c
  | 7 => 0x5483322584474725428584473225574334755223744858245274744852233845
  | 8 => 0x47a775a332777255a427752335477554455774533257724a552777233a577a74
  | 9 => 0x423a43a456356375754474aa6634532442354366aa474457573653654a34a324
  | 10 => 0xa56457a55776454536346a5a3757443553447573a5a64363545467755a75465a
  | 11 => 0x4465244624466545446444424442464664642444244446445456644264425644
  | 12 => 0x2232424424524452234423325424242222424245233244322544254244242322
  | 13 => 0x2479286989728832248828588682883223882868858288422388279896829742
  | 14 => 0xa993233a53322aa5377223335332399559932335333227735aa22335a332399a
  | _ => 0x2462522554452622225254456226254224526226544525222262544552252642

private noncomputable def digit (row p : ℕ) := (digits row >>> (4*(p/2)))%16

private noncomputable def check (row : ℕ) : Plan → ℕ → List Pair → Bool
  | .stop _ _,j,rows => rows.all fun r=>digit row r.1 == j-1
  | .ask e o,j,rows => check row e (j+1) (rows.filter fun r=> !bit r j) &&
      check row o (j+1) (rows.filter fun r=>bit r j)

private theorem check_sound (row : ℕ) (t : Plan) (j : ℕ) (rows : List Pair) (r : Pair) (hr : r∈rows)
    (ok : check row t j rows=true) : (t.run (bit r) j).2=digit row r.1 := by
  induction t generalizing j rows with
  | stop _ _ => exact (beq_iff_eq.mp ((List.all_eq_true.mp ok) r hr)).symm
  | ask e o ie io =>
    simp only [check,Bool.and_eq_true] at ok
    obtain ⟨he,ho⟩:=ok
    cases h : bit r j <;> simp only [Plan.run,h,↓reduceIte]
    · exact ie _ _ (List.mem_filter.mpr ⟨hr,by simp [h]⟩) he
    · exact io _ _ (List.mem_filter.mpr ⟨hr,h⟩) ho

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked : ∀ i : Fin 16, check i.val (policy (8*i.val+1)) 1 (panel (8*i.val+1))=true := by
  decide +kernel

private noncomputable def tabulated (c : Cell) :=
  digit ((residue c.1*residue c.2)%128/8) (residue c.1)

private theorem table_cut (c : Cell) (hc : c∈eligible) : cellCut c=tabulated c := by
  let p:=residue c.1
  let q:=residue c.2
  let n:=(p*q)%128
  change c∈univ.filter (fun k : Cell => (residue k.1*residue k.2)%8=1) at hc
  have one : (p*q)%8=1 := (mem_filter.mp hc).2
  have hi : n<128 := Nat.mod_lt _ (by decide)
  let i : Fin 16 := ⟨n/8,by omega⟩
  have eq : 8*i.val+1=n := by dsimp [i,n]; omega
  have ok:=checked i
  rw [eq] at ok
  have hr:=PrimeFactors.NinthPrefixStopping.member one
  have size (a : Fin 64) : residue a<128 := by have:=a.isLt; dsimp [residue]; omega
  rw [Nat.mod_eq_of_lt (size c.1 : p<128),Nat.mod_eq_of_lt (size c.2 : q<128)] at hr
  have ev := check_sound _ _ _ _ _ hr ok
  simpa only [cellCut,tabulated,p,q,n,i,policy,Nat.mod_mod] using ev

set_option maxRecDepth 8192 in
private theorem centered : (∑ c∈eligible,(256*cellCut c-1235))=240798 ∧
    (∑ c∈eligible,(1235-256*cellCut c))=240798 := by
  have pos := sum_congr (s₁:=eligible) rfl (fun c hc=>congrArg (fun j=>256*j-1235) (table_cut c hc))
  have neg := sum_congr (s₁:=eligible) rfl (fun c hc=>congrArg (fun j=>1235-256*j) (table_cut c hc))
  rw [pos,neg]
  decide +kernel

/-- On the stated prime population the mean stopping endpoint J/128 is
strictly between 3.7661% and 3.7717%. J is returned by the measured policy. -/
theorem frequency {l r : ℝ} (left : LastGridPrimeFrequency.Endpoints false l)
    (right : LastGridPrimeFrequency.Endpoints true r) :
    let S:=population eligible
    let T:=S.card
    let J:=∑ z∈S,cutoff (z.1*z.2)
    0<T ∧ 0.037661 < (J:ℝ)/(128*T) ∧ (J:ℝ)/(128*T) < 0.037717 := by
  let S:=population eligible
  let f (z : Pair):=cutoff (z.1*z.2)
  let pos (z : Pair):=256*f z-1235
  let neg (z : Pair):=1235-256*f z
  have upper := weighted_transfer left right eligible (fun c=>256*cellCut c-1235) pos
    (fun c hc z hz=>congrArg (fun j : ℕ =>256*j-1235) (cell_cut (c:=c) hc (z:=z) hz))
  have lower := weighted_transfer left right eligible (fun c=>1235-256*cellCut c) neg
    (fun c hc z hz=>congrArg (fun j : ℕ =>1235-256*j) (cell_cut (c:=c) hc (z:=z) hz))
  rw [centered.1] at upper
  rw [centered.2] at lower
  have sumEq : 256*(∑ z∈S,f z)+(∑ z∈S,neg z)=1235*S.card+(∑ z∈S,pos z) := by
    calc _ = ∑ z∈S,(256*f z+neg z) := by rw [sum_add_distrib,mul_sum]
         _ = ∑ z∈S,(1235+pos z) := by
           apply sum_congr rfl
           intro z _
           dsimp only [pos,neg]; omega
         _ = _ := by simp [sum_add_distrib,Nat.mul_comm]
  have eq:=congrArg (Nat.cast : ℕ → ℝ) sumEq
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at eq
  have total:=transfer left right eligible
  have count : eligible.card=1024 := by decide +kernel
  rw [count] at total
  norm_num only [Nat.cast_ofNat] at upper lower total
  have zp:=mul_pos (PrimeFactors.LastGridPrimeFrequency.center_pos false)
    (PrimeFactors.LastGridPrimeFrequency.center_pos true)
  change _ ≤ (S.card:ℝ) ∧ _ at total
  change _ ≤ ((∑ z∈S,pos z : ℕ):ℝ) ∧ _ at upper
  change _ ≤ ((∑ z∈S,neg z : ℕ):ℝ) ∧ _ at lower
  have tp : (0:ℝ)<S.card := by nlinarith only [total.1,zp]
  have dp : 0<128*(S.card:ℝ) := mul_pos (by norm_num) tp
  change 0<S.card ∧ 0.037661 < ((∑ z∈S,f z : ℕ):ℝ)/(128*S.card) ∧
    ((∑ z∈S,f z : ℕ):ℝ)/(128*S.card)<0.037717
  refine ⟨by exact_mod_cast tp,(lt_div_iff₀ dp).mpr ?_,(div_lt_iff₀ dp).mpr ?_⟩ <;>
    nlinarith only [eq,upper.1,upper.2,lower.1,lower.2,total.1,zp]

end PrimeFactors.NinthStoppingPrimeFrequency
