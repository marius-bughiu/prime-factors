import PrimeFactors.FixedRatioPublicEdge
import PrimeFactors.FixedRatioBandExamples
import PrimeFactors.FixedRatioBandRanks
import PrimeFactors.FixedEndpointPartners

/-! Positive and negative controls for a thin public edge slab. The prime factors were chosen on known grids and multiplied to produce independent
decimal inputs. The primality certificates use orders whose factored parts exceed
the square roots of the corresponding primes. The changed-partner control has a
nonsquare at the public label. The shared-partner control has a square at that
label, outside the row enclosure. -/
namespace PrimeFactors.FixedRatioDyadicExample

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096
open Finset QuotientStripFixedRationalPrimeBand
open private PrimeFactors.FixedEndpointPartners.ordinary_miss from PrimeFactors.FixedEndpointPartners
open private PrimeFactors.FixedRatioBandExamples.eligible_pair PrimeFactors.FixedRatioBandExamples.fixture_primes from PrimeFactors.FixedRatioBandExamples

abbrev U : ℕ := 2^1024
abbrev p : ℕ := (2^1025+20*2^519)/3-243*2^490+1
abbrev q : ℕ := U-4265*2^483+1
abbrev N : ℕ := p*q

private theorem quotient_unit {n e r : ℕ} {z : ZMod n} (value : z^e=(r : ZMod n))
    (unit : Nat.Coprime ((r:ZMod n)-1).val n) : Nat.Coprime (z^e-1).val n := by
  rwa [value]

theorem p_prime : Nat.Prime p := by
  let z : ZMod p := 114274697823237163232773128102834029121762990077531322527780270644245089492036362450665111666940437917137884022107472914079979570713271504197899362278864065553165280566360720454535808645851421405173293924330167158301496385689370665874481591568298191045853669463783924470630694717661413104558872982957118301369
  apply prime_of_partial_order_cover z (F:=551451694415824776230979238385216914938737551815048442248484886170110826852842269513930181049394801705155891291282190401121293760044222115678519788444844032) (ps:=[2,28183,6121])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact (Covers.cons 490 (by norm_num : Nat.Prime 2) (Covers.cons 1 (by norm_num : Nat.Prime 28183) (Covers.cons 1 (by norm_num : Nat.Prime 6121) covers_one)))
  · unfold z p
    reduce_mod_char
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · apply quotient_unit (r:=119846208990821060515287012719268315574531798596153771515620054105155117203667308755138984881605024014080075919914262238439193179209611081661898287092994190913835355697496397706614136454308951980276925637370051183580157282289804180555479754309211240796367666807734611998558181150665894592015864990899877445632)
      · unfold z p
        simp only [Nat.reduceDiv]
        reduce_mod_char
      · decide +kernel
    · apply quotient_unit (r:=98956122005405100453126819413540849437696232534979595753588421263200599936071742093963650669424899116581524761237712711414625280585452602239056028359769377240246528559710255571885958075355338560199082516925680748077349600293488342708167409288089789025695215644596727450549951214409186372704789657732457983110)
      · unfold z p
        simp only [Nat.reduceDiv]
        reduce_mod_char
      · decide +kernel
    · apply quotient_unit (r:=101163355317943766330954042268885433428641978378895517508108468391326492032020257852524172871125594138219151653059249196581645893252863272685654599617575256081078839924235846553303559725048860622400177276847401798577548001028665970694157780023633174946207580927799759291667467053995713994833912213607870951588)
      · unfold z p
        simp only [Nat.reduceDiv]
        reduce_mod_char
      · decide +kernel

theorem q_prime : Nat.Prime q := by
  let z : ZMod q := 134963101882952371514887667417801559604341242694932131167162092594446077175189464970121449698097489244055613489642179361494120784915112957098276606361935686524171104376399926231000715217773154504059964797772833421431377342616270569606919979488233552805849091266053087634794177114814242047603322311087183860062
  apply prime_of_partial_order_cover z (F:=237693611516398164283156685725880044264354495065358474794716769648435873664582831878139984227632262162984597656857836855864867059501100330700592879010578432) (ps:=[2,582511,16339])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact (Covers.cons 483 (by norm_num : Nat.Prime 2) (Covers.cons 1 (by norm_num : Nat.Prime 582511) (Covers.cons 1 (by norm_num : Nat.Prime 16339) covers_one)))
  · unfold z q U
    reduce_mod_char
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · apply quotient_unit (r:=179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377661379364328703621367479503765551285100940783457276953170836246880045197745382707582322392926824164628613003350084851965287031374658040034973603332096)
      · unfold z q U
        simp only [Nat.reduceDiv]
        reduce_mod_char
      · decide +kernel
    · apply quotient_unit (r:=1599054506526263506854479019123524705361618830975065485037462429272085203376023190130227564854741277650173448296492348081904850467191828865944177161819944728430894325903781380471491780330724817107451831530948821429428154404019593620317326192475395519517778930727274333597116324649970608446442142945850599337)
      · unfold z q U
        simp only [Nat.reduceDiv]
        reduce_mod_char
      · decide +kernel
    · apply quotient_unit (r:=43135196469921593292687888976254455394900669285683420670852071261593463763432096877420944712771716171542562630446697936831899975310447451906415223354071889108619578000867415011939603385705489407152030307436157198442038654781373994405805816004926479481601536445278365601891936053473157211686669064252666702293)
      · unfold z q U
        simp only [Nat.reduceDiv]
        reduce_mod_char
      · decide +kernel


abbrev D : ℕ := 2^524
abbrev C : ℕ := 3*2^523-15*2^19

/-- C/D is the lower edge, and (C+1)/D is the upper edge of the thin slice. -/
theorem certificate :
    2^1023≤p ∧ p<q ∧ q<U ∧ 2^2047≤N ∧ N<2^2048 ∧
    U^2*D≤(C+1)*N ∧ C*p≤q*D ∧ q*D≤(C+1)*p ∧
    U-2^496≤q ∧ q<U-2^495 ∧
    (U*D-2^498*C)≤p*C ∧ p*C≤U*D-2^496*C ∧
    3*p+2*q=2*U+3*N/U+1 := by decide +kernel

theorem real_location :
    let l := (3:ℝ)/2-15/2^505
    let d := 1/(2:ℝ)^524
    (U:ℝ)^2≤(l+d)*N ∧ l≤(q:ℝ)/p ∧ (q:ℝ)/p≤l+d := by
  norm_num [p,q,N,U]

attribute [local irreducible] hits MixedPrefixSample.eligible MixedPrefixSample.primes

theorem hit : (p,q) ∈ hits 15 := by
  apply mem_hits.mpr
  refine ⟨PrimeFactors.FixedRatioBandExamples.eligible_pair p_prime q_prime (by decide +kernel),?_⟩
  norm_num [Set.mem_Icc,radius,p,q,U]

/-- At the public dyadic endpoint the integer expression equals the chosen true sum. -/
theorem public_label : 2*U+3*N/U+1=3*p+2*q := by decide +kernel

/-- The true sum belongs to the row and is the only label in it with square discriminant. -/
theorem unique_square :
    let z := (FixedRatioPublicEdge.forcedLabel N:ℤ)
    z∈labels N 15 ∧ IsSquare (z^2-24*(N:ℤ)) ∧
    ∀ t∈labels N 15, IsSquare (t^2-24*(N:ℤ)) → t=z := by
  let z := (FixedRatioPublicEdge.forcedLabel N:ℤ)
  have eq : z=((3*p+2*q:ℕ):ℤ) := congrArg (fun n : ℕ => (n:ℤ)) public_label
  change z∈labels N 15 ∧ IsSquare (z^2-24*(N:ℤ)) ∧ _
  refine ⟨eq ▸ true_label (by decide) hit,?_,?_⟩
  · refine ⟨3*(p:ℤ)-2*(q:ℤ),?_⟩
    rw [eq]
    change (((3*p+2*q:ℕ):ℤ))^2-24*((p*q:ℕ):ℤ)=_
    push_cast
    ring
  · intro t lab disc
    exact FixedRatioPublicEdge.every_square (mem_hits.mp hit).1 real_location.1 lab disc


/-- Standalone decimal input matching the isolated JSON fixture. -/
def supplied : ℕ := 21544670714207338200476584459113301306962735113143656021420230285016436759245260595464800941015275642459145307281265346329413039433660614063392101590967578880205815713160483963374144738945947003471822572949060138069531995378432358979116034758655686525632885427985274993579292757244846804168329167137490808376685852102787251968054452784122333644291046359555781113613312864431341047992701615335778848329668242732110771581938639939026353602193047054943919946897611463315198186661923953175971116849908869877479552256449771876614258932582357150001155396737600935016927022860542876186218530809833862089981735099225761382401

/-- Both operations inside the numerator take place before natural-number division. -/
def labelFromInput : ℕ := 2*U+(3*supplied)/U+1

def discFromInput : ℕ := labelFromInput^2-24*supplied

def pairFromInput : ℕ×ℕ :=
  let gap := discFromInput.sqrt
  ((labelFromInput+gap)/6,(labelFromInput-gap)/4)

theorem input_product : supplied=p*q := by decide +kernel

theorem positive_slab : FixedRatioPublicEdge.Edge supplied ∧
    FixedRatioPublicEdge.lower*(supplied:ℝ)<(U:ℝ)^2 := by
  norm_num [FixedRatioPublicEdge.Edge,FixedRatioPublicEdge.lower,FixedRatioPublicEdge.delta,
    FixedRatioPublicEdge.U,U,radius,supplied]

theorem exact_gap : discFromInput.sqrt=34323986183308363831785877107450355395753370628895345195599644398799353109322146175673847762988936535454671165977829295504839521423621026731514902752425672705 := by
  rw [show discFromInput=(34323986183308363831785877107450355395753370628895345195599644398799353109322146175673847762988936535454671165977829295504839521423621026731514902752425672705:ℕ)^2 by decide +kernel,Nat.sqrt_eq']

/-- Evaluation of the displayed decimal input returns both certified prime factors. -/
theorem recovered : pairFromInput=(p,q) ∧ pairFromInput.1.Prime ∧ pairFromInput.2.Prime ∧
    pairFromInput.1*pairFromInput.2=supplied := by
  have pair : pairFromInput=(p,q) := by
    unfold pairFromInput
    rw [exact_gap]
    decide +kernel
  exact ⟨pair,pair ▸ p_prime,pair ▸ q_prime,pair ▸ input_product.symm⟩

theorem unfiltered_rank : FixedRatioBandRanks.position p q 15=819200 :=
  (FixedRatioBandRanks.position_of_offset (k:=819199) hit (Or.inr rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).1

abbrev midpoint : ℕ := (p+q)/2

theorem start : ceilSqrt supplied=146781029817232642961671128961069831000420866943064412500660477867015095931555338746784528101330661420413407408146761676129920082423834446063210426280296613852105519668188112165121229720567881354863288860779131678328828101009910868990088466864113429851715251554131945879940957809550667354638456674841476338307 := by
  have up := ceilSqrt_le_iff.mpr (by decide +kernel : supplied≤(146781029817232642961671128961069831000420866943064412500660477867015095931555338746784528101330661420413407408146761676129920082423834446063210426280296613852105519668188112165121229720567881354863288860779131678328828101009910868990088466864113429851715251554131945879940957809550667354638456674841476338307:ℕ)^2)
  have down : ¬ceilSqrt supplied≤146781029817232642961671128961069831000420866943064412500660477867015095931555338746784528101330661420413407408146761676129920082423834446063210426280296613852105519668188112165121229720567881354863288860779131678328828101009910868990088466864113429851715251554131945879940957809550667354638456674841476338306 :=
    fun h => (not_le_of_gt (by decide +kernel : (146781029817232642961671128961069831000420866943064412500660477867015095931555338746784528101330661420413407408146761676129920082423834446063210426280296613852105519668188112165121229720567881354863288860779131678328828101009910868990088466864113429851715251554131945879940957809550667354638456674841476338306:ℕ)^2<supplied)) (ceilSqrt_le_iff.mp h)
  omega

/-- Exact one-based rank for ascending Fermat with each successive integer midpoint tested. -/
theorem fermat_count : midpoint-ceilSqrt supplied+1 = 3026731421293682682437636938015563467743881302127801893864589764428800573028797197139203000675618597186687491746066121919071391588179406014162432585937543793642847862724438498869578258469370277825644349634532390046668663575013820160342764081653387009880664164041861794380558748425795628698495838095264050559 := by
  rw [start]
  decide +kernel

theorem midpoint_hit : IsSquare (midpoint^2-supplied) :=
  ⟨(q-p)/2,by decide +kernel⟩

theorem no_earlier {a : ℕ} (from_start : ceilSqrt supplied≤a) (earlier : a<midpoint) :
    ¬IsSquare (a^2-supplied) := by
  rintro ⟨d,hd⟩
  have le := ceilSqrt_le_iff.mp from_start
  have eq : a^2=p*q+d^2 := by rw [←input_product,pow_two d]; omega
  exact PrimeFactors.FixedEndpointPartners.ordinary_miss p_prime q_prime (by decide +kernel)
    (by decide +kernel) (by decide +kernel : p+q=2*midpoint) earlier ⟨d,eq⟩


/-- A changed-partner control reuses the certified larger prime from the public interior fixture.
Its product lies between the same two cutoffs. -/
abbrev missP : ℕ := 1287739406180917706777915145176923947863751180752246717622690064669328213167743837653863777098639898734177222219070690875238368816443371874645623912007311943432541*2^485+1
abbrev missQ : ℕ := FixedRatioBandExamples.interiorLarger
def missInput : ℕ := 21544670714207338200476584459113301306962735113143656021420230285016436759245260595464800941015275642459145307281265346329413039433660614063392101590967578880288791776680697527599323342306330143929672198307494295938567321745499076350630112416266075033588583880743581562676962493016781830590970689602787322027106348705273348853042867007356132870011201034884371257190334447620743798231759863800683868310828458993469011066986754330238174763104462094550980897896335608788516899606901233592715829897584842188104311581183069185570654029783890102267604153316911326665467580403593862666956707388683539541992036817662006788097

/-- A second control keeps q fixed and moves the smaller prime just beyond the ratio edge. -/
abbrev sameP : ℕ := (2^1025+20*2^519)/3+2469*2^482+1
def sameInput : ℕ := 21544670714207338200476584459113301306962735113143656021420230285016436759245260595464800941015275642459145307281265346329413039433660614063392101590967578880351001244124742672115284547362400446828440350554958187084236020264794289792740610129275143837738873071885486760639037545266233910849126132706804106559072414453995866739968219740509789994355020498015443411798125821449217981573467495728815859561541631582592264112773148751547536224850403218556064014795848763136691292595569788556011877013706265735150513194356911229597952090971741723202192217084414242792824482276746243372873390359731415722707194730504179941377

theorem missQ_prime : missQ.Prime := PrimeFactors.FixedRatioBandExamples.fixture_primes.2.2.2

theorem missP_prime : Nat.Prime missP := by
  let z : ZMod missP := 12751924071804258980178517044520109996987296692999054242106837493509991351139014521469422903330641016109526893390514930110452881371551106187745610152591620185260592943693465887722553329998377774632691980947250814532620279204498556917305189557155429932179649832941546430157922905411497388497102683310153919234
  apply prime_of_partial_order_cover z (F:=26964558029527123347474440849739577264442920588978822596461840641989560680228480270593432857178699137450978296820168165603773197772452355656322510254768128) (ps:=[2,180071,1499])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact (Covers.cons 485 (by norm_num : Nat.Prime 2) (Covers.cons 1 (by norm_num : Nat.Prime 180071) (Covers.cons 1 (by norm_num : Nat.Prime 1499) covers_one)))
  · unfold z missP
    reduce_mod_char
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · apply quotient_unit (r:=128639955981761809190412894155692615459455515474278262088045005664233584923013966630254004736649417809662471427664784624907477794036312104425349943378637820657392943629607246393913027169063636808034472533832253740379807042777365057637983975103755996429693721825353523814702978802601942633948080737280864550912)
      · unfold z missP
        simp only [Nat.reduceDiv]
        reduce_mod_char
      · decide +kernel
    · apply quotient_unit (r:=122646420658827776280453750820281920052890594310508722758685586710406370708145663911698229647542346643388034411808216344730816413009317637079063487857424129491520341377593545874700253564634191446980411956257789061100964947776015734594479255944199369251136430768389758826126862941072259787898491990780433424020)
      · unfold z missP
        simp only [Nat.reduceDiv]
        reduce_mod_char
      · decide +kernel
    · apply quotient_unit (r:=81232539033353521322114486464466468207690755947979350556621315687685517641396389435120809434739387907971030228554327240824376109091750373454649403529465581898012438909545978311755682077107366273288382883959545095346980248841640170971816222273226380802920420719240556901271821738900273692491244435868278835105)
      · unfold z missP
        simp only [Nat.reduceDiv]
        reduce_mod_char
      · decide +kernel

theorem sameP_prime : Nat.Prime sameP := by
  let z : ZMod sameP := 75409290396364608805110756680584355206135512338379026085235226240617796521500563192282564123379400007303504485493390176357896156399023254600910646293329456799405869083782433331824369978649844518684824055589134379240236410566871620788665097345213555628517886870796321532455471334337996998938557007547300223363
  apply prime_of_partial_order_cover z (F:=488480562833761281711064157029082445208127297547864066452284110097618549871773436305408084324818094878579326816008494141531884733417908689491144964988469248) (ps:=[2,617479,63353])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact (Covers.cons 482 (by norm_num : Nat.Prime 2) (Covers.cons 1 (by norm_num : Nat.Prime 617479) (Covers.cons 1 (by norm_num : Nat.Prime 63353) covers_one)))
  · unfold z sameP
    reduce_mod_char
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · apply quotient_unit (r:=119846208990821060515287012719268315574531798596153771515620054105155117203667308755138984881605024014080075919914262238439193179209611081661898287092994190914642977021451547424810406710434282448904533965662620540076628061000564852362063678359295392107717547682551117695115045746701449484053178705919596298240)
      · unfold z sameP
        simp only [Nat.reduceDiv]
        reduce_mod_char
      · decide +kernel
    · apply quotient_unit (r:=11802894006070271737735179446055122882180226892205072354067190810000625501354396254815095253618696080316510230386186488081652576099982316141286567894691421196784074803508210240400030773415149006068626610418604075215024151465847783815527946647613947452869402437478520216018439481675224275314996601587030921530)
      · unfold z sameP
        simp only [Nat.reduceDiv]
        reduce_mod_char
      · decide +kernel
    · apply quotient_unit (r:=118462659485581410078061129360464314143435141973950538618339983701105854631237250364182409093805988600327927642379681753556629050119047695027413912646553587505737486358050382582168280858574825449486615741095988621052458380033502605048430051216387019763266808610648806524736473412575913826559969786983700097646)
      · unfold z sameP
        simp only [Nat.reduceDiv]
        reduce_mod_char
      · decide +kernel

theorem miss_product : missInput=missP*missQ := by decide +kernel
theorem same_product : sameInput=sameP*q := by decide +kernel

private theorem square_gap {s t : ℤ} (nn : 0≤s) (before : s^2<t) (after : t<(s+1)^2) :
    ¬IsSquare t := by
  rintro ⟨u,sq⟩
  have eq : t=|u|^2 := by rw [sq_abs,pow_two]; exact sq
  rw [eq] at before after
  have lo := (sq_lt_sq₀ nn (abs_nonneg u)).mp before
  have hi := (sq_lt_sq₀ (abs_nonneg u) (by omega : 0≤s+1)).mp after
  omega

/-- The index certificate is computed from this standalone decimal input. -/
theorem miss_discriminant :
    ¬IsSquare ((FixedRatioPublicEdge.forcedLabel missInput:ℤ)^2-24*(missInput:ℤ)) := by
  apply square_gap (s:=(34324003949312729833456795775838981683565346817574386587865093356004896416347785485823485640703706243315746642799552754108453109572552271404195055217146863199:ℤ)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem miss_eligible : (missP,missQ)∈MixedPrefixSample.eligible :=
  PrimeFactors.FixedRatioBandExamples.eligible_pair missP_prime missQ_prime (by decide +kernel)

theorem miss_slab : FixedRatioPublicEdge.Edge missInput ∧
    FixedRatioPublicEdge.lower*(missInput:ℝ)<(U:ℝ)^2 ∧
    (missQ:ℝ)/missP<FixedRatioPublicEdge.lower := by
  norm_num [FixedRatioPublicEdge.Edge,FixedRatioPublicEdge.lower,FixedRatioPublicEdge.delta,
    FixedRatioPublicEdge.U,U,radius,missInput,missP,missQ,FixedRatioBandExamples.interiorLarger]

/-- This eligible input meets both public slab cutoffs and has no square label in the row. -/
theorem miss_row {z : ℤ} (hz : z∈labels missInput 15) : ¬IsSquare (z^2-24*(missInput:ℤ)) := by
  intro sq
  have eq : z=(FixedRatioPublicEdge.forcedLabel missInput:ℤ) := by
    rw [miss_product] at hz sq ⊢
    exact FixedRatioPublicEdge.every_square miss_eligible (miss_product ▸ miss_slab.1) hz sq
  exact miss_discriminant (eq ▸ sq)

theorem same_eligible : (sameP,q)∈MixedPrefixSample.eligible :=
  PrimeFactors.FixedRatioBandExamples.eligible_pair sameP_prime q_prime (by decide +kernel)

theorem same_slab : FixedRatioPublicEdge.Edge sameInput ∧
    FixedRatioPublicEdge.lower*(sameInput:ℝ)<(U:ℝ)^2 ∧
    (q:ℝ)/sameP<FixedRatioPublicEdge.lower := by
  norm_num [FixedRatioPublicEdge.Edge,FixedRatioPublicEdge.lower,FixedRatioPublicEdge.delta,
    FixedRatioPublicEdge.U,U,radius,sameInput,sameP,q]

/-- The suggested label still equals the true sum on the shared-q control. -/
theorem same_value : FixedRatioPublicEdge.forcedLabel sameInput=3*sameP+2*q := by decide +kernel

theorem same_discriminant :
    IsSquare ((FixedRatioPublicEdge.forcedLabel sameInput:ℤ)^2-24*(sameInput:ℤ)) :=
  ⟨3*(sameP:ℤ)-2*(q:ℤ),by decide +kernel⟩

/-- The genuine sum of the shared-q control falls outside the rounded enclosure. -/
theorem same_outside : (FixedRatioPublicEdge.forcedLabel sameInput:ℤ)∉labels sameInput 15 := by
  intro inside
  rw [same_value,same_product] at inside
  have low := (QuotientStripFixedRationalMirror.necessary sameP_prime.pos q_prime.pos inside).1
  exact (not_le_of_gt same_slab.2.2) low

theorem same_row {z : ℤ} (hz : z∈labels sameInput 15) : ¬IsSquare (z^2-24*(sameInput:ℤ)) := by
  intro sq
  have eq : z=(FixedRatioPublicEdge.forcedLabel sameInput:ℤ) := by
    rw [same_product] at hz sq ⊢
    exact FixedRatioPublicEdge.every_square same_eligible (same_product ▸ same_slab.1) hz sq
  exact same_outside (eq ▸ hz)

end PrimeFactors.FixedRatioDyadicExample
