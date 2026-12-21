module

public import SATDotMiddlePaddedInputs
public import SATDotMomentCoverage
public import SATDotNorthOutward
@[expose] public section

noncomputable section
namespace Response.SATSign.Middle.NorthFinite
open MeasureTheory Finset
open Response.SAT Response.SATSign.DotMoment
open Response.SATModel.Boundary (prior rate)

/-! The proof uses the old *actual* anchors only: convex chords above,
the next anchor below.  There is no Lagrange remainder in this box. -/
open Response.SATModel.Field (Row endpoints)
open Response.SATModel.Boundary (in_box)

abbrev RayBand := (ℤ × ℤ) × ℕ

def rayBands : List RayBand :=
  [((31500,35000),0),((35000,37300),0),((37300,38400),12),((38400,38800),17),
   ((38800,39000),22),((39000,39150),25),((39150,39250),27),((39250,39300),29)]

theorem ray_cover {x : ℝ} (hl : 0.315 ≤ x) (hr : x ≤ 0.393) :
    ∃ q ∈ rayBands, 0 ≤ q.1.1 ∧ (q.1.1:ℝ) / 100000 ≤ x ∧ x ≤ (q.1.2:ℝ) / 100000 := by
  have hc : intervalChain Prod.fst 39300 31500 rayBands = true := by decide +kernel
  have hn : rayBands.all (fun q => decide (0 ≤ q.1.1)) = true := by decide +kernel
  have hp : (31500:ℝ) ≤ x * 100000 ∧ x * 100000 ≤ 39300 :=
    ⟨by linarith only [hl],by linarith only [hr]⟩
  obtain ⟨q,hq,ha,hb⟩ := intervalChain_real hc (by decide) hp
  exact ⟨q,hq,of_decide_eq_true (List.all_eq_true.mp hn q hq),
    (div_le_iff₀ (by norm_num)).mpr ha,(le_div_iff₀ (by norm_num)).mpr hb⟩

def rayLower (k : ℕ) : ℕ := (43330534547637485130053599154218549712050488591355261964084972584357914168105182811145100065586301613777131978709584688809701922994360942479876410089791714340244271407836284113849559175138223309926582129474612276427999186337156830529075188833497066141758772170527642679892779058359752960601711577970815214326794726456472856415708023117155215693486480969138829015727008674885659480786227843557263408683791470426694360043274690381593391024650000254447485152370186558013328612912237108646417843076203006212422420017446777897604168067657557838224379480026492881962507727375215751597310978629347980991583062738891693161885486509293315144373466811786914203893474136864474211462521061369066006339817986169374688459380456982590808627090384552520525776034470247346603030040332781666206176680592272495825833497341789829330618176744105631844822059178063241942639415227407262389444886273283105967753553218526440749271014546348360583250545042147818119353641338594991207935632696832701457392040973303107885871629540774570591380053949210349717320506414974521868021956850500592824546490191061191270089884748624077635857155088847942015606476862362411052368387987863900604805902976956913250626836985677566179314414806182003151700750051642530850255387168990569147018359007167115775792456225781599954367673608920660024800957728032294081807 / 2^(36*(k-1))) % 2^36
def rayUpper (k : ℕ) : ℕ := (49556236226247563680734067228500322225563196252113072890436511649111251405964589022489572859203518366549471259233929030823566225682145245597676661961069942757131647609156387232671124875806776714842325017448277881650420350125407982709807625243768010507896534582771954511475677093880751094774036275003175223998812034641470892150847997299548064363336346852940989330384622283930568085182156742174726843380269052934090754584457120155268174354115387045799388842174850071144217807529081637889844895787432221971738565736505420075742995948336946961164258423468553687879439565826017546876233044378874255568438981945991626889103285979648407786712416927472489111703062397561785077870880049291608705436325464109415377794101015460344019869558231083315085863470269334198851794248446034501536330807595086178861778936028590181062819185601001785269803680002081572293262753944736875001269217869011846329864059191517901379414070024819662747007822878647530265502774899050460857938774667495598974573988578796669932348829808501956779485501725081369635397395897024652929593801767456768118196393171375914111831972705080784943889537920008692522192406203543687845340227914532416864021136421248748322143835487937614374653662071633151439125419138204736647017973947866176019812898470772400109103057528602982663204635235006097869706495959125724408113 / 2^(36*(k-1))) % 2^36

private def rayTest (k : ℕ) (rs : Row × Row) : Bool :=
  let r := rs.1
  let s := rs.2
  decide (0 < r.1 ∧ r.1 < s.1 ∧ r.1 ≤ k ∧ k ≤ s.1 ∧
    ((s.1-k:ℕ):ℤ) * r.2.2 + ((k-r.1:ℕ):ℤ) * s.2.2 ≤
       ((s.1-r.1:ℕ):ℤ) * (rayUpper k:ℤ))

private def rayCheck (k : ℕ) : Bool :=
  decide (0 < rayLower k ∧ rayLower k = compactOldUnits k) &&
    (orbitRows.zip orbitRows.tail).any (rayTest k)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem all_ray_checks :
    (List.range 122).all (fun i => rayCheck (i+1)) = true := by decide +kernel

theorem ray_prior {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 122) :
    0 < rayLower k ∧ (rayLower k:ℝ)/10^10 ≤ gramOldMoment prior k ∧
      gramOldMoment prior k ≤ (rayUpper k:ℝ)/10^10 := by
  have h : rayCheck k = true := by
    have he := List.all_eq_true.mp all_ray_checks (k-1) (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel hk] using he
  obtain ⟨hl,hu⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hpos,heq⟩ := of_decide_eq_true hl
  refine ⟨hpos,by rw [heq]; exact actual_compact_old_from_box in_box _,?_⟩
  obtain ⟨⟨r,s⟩,hp,ht⟩ := List.any_eq_true.mp hu
  have hr : r ∈ orbitRows := (List.of_mem_zip hp).1
  have hs : s ∈ orbitRows := List.mem_of_mem_tail (List.of_mem_zip hp |>.2)
  unfold rayTest at ht
  dsimp only at ht
  obtain ⟨ha,hb,h₁,h₂,hU⟩ := of_decide_eq_true ht
  have hc := curve_moment_chord prior (i:=k-r.1) (b:=s.1-r.1) ha (by omega) (by omega)
  rw [Nat.add_sub_of_le h₁,Nat.add_sub_of_le hb.le] at hc
  have h₃ := mul_le_mul_of_nonneg_left (endpoints in_box hr).2 (Nat.cast_nonneg (s.1-k) (α:=ℝ))
  have h₄ := mul_le_mul_of_nonneg_left (endpoints in_box hs).2 (Nat.cast_nonneg (k-r.1) (α:=ℝ))
  have h₅ : ((s.1-k:ℕ):ℝ) * (r.2.2:ℝ) + ((k-r.1:ℕ):ℝ) * (s.2.2:ℝ) ≤
       ((s.1-r.1:ℕ):ℝ) * (rayUpper k:ℝ) := by exact_mod_cast hU
  have h₆ : (0:ℝ) < (s.1-r.1:ℕ) := by exact_mod_cast (Nat.sub_pos_of_lt hb)
  change Response.SATModel.moment prior k ≤ _
  apply le_of_mul_le_mul_left _ h₆
  rw [Nat.cast_sub h₂] at h₃ h₅
  rw [Nat.cast_sub h₁] at h₄ h₅ hc
  rw [Nat.cast_sub hb.le] at h₅ hc ⊢
  linarith only [h₃,h₄,h₅,hc]

/-- Flatten with the exported s-major order.  Row s=0 is posterior degree two. -/
abbrev RayIndex := Fin 2496
def rayS (i : RayIndex) := i.val / 26
def rayT (i : RayIndex) := i.val % 26
def rayK (i : RayIndex) := rayS i + 2 + rayT i
def rayY : ℤ := 1000000000000
def rayV (i : RayIndex) : ℤ := ((rayS i + 2) * (rayS i + 1) : ℕ)
def rayN (i : RayIndex) : ℤ := 100 * (rayUpper (rayK i) : ℤ)
def rayD (i : RayIndex) : ℤ := 100 * (rayLower (rayK i) : ℤ)
def rayPrice (q : RayBand) (i : RayIndex) : ℤ :=
  100 * (q.2:ℤ) * (betaUnits (rayS i) (rayT i):ℤ)
def rayCap (q : RayBand) (i : RayIndex) : ℤ :=
  min (q.1.2 * 10000000) (min (100 * (rayUpper (rayT i+1):ℤ))
    (if 3 ≤ rayS i then 361000000000 else if 1 ≤ rayS i then 380100000000 else 393000000000))
def rayLo (q : RayBand) (i : RayIndex) : ℤ :=
  if i.val=0 then ((q.1.1 * 10000000)^2 - rayN i ^ 2) / rayY else 0
def rayHi (q : RayBand) (i : RayIndex) : ℤ :=
  -((rayD i ^ 2 - rayCap q i ^ 2) / rayY)

#print axioms ray_prior
#print axioms ray_cover

end Response.SATSign.Middle.NorthFinite

