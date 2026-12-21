module

public import SATEnergyCanonicalBankTransport
public import SATEnergyStoredFailure
public import SATEnergyFiniteClockBank
public import SATEnergyWarnings
@[expose] public section

/- SATEnergyClockPrefixBank -/
/-! 

Legal repair reads only the first caps.length private rows; excluded
rows cannot change the capped histories or branch tie bits. This lets
a physical infinite product tape be read through exactly the finite
bank in the packet test (not an independently redrawn copy). -/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge

theorem clockBit_congr_prefix_rows (L : ℕ) {a b : BinaryRequests}
    {t u : ℕ → Bool} {x y : Bool}
    (hr : ∀ k<L,∀ s,a k s=b k s) (ht : ∀ k<L,t k=u k) (hf : x=y) :
    clockBit L a t x = clockBit L b u y := by
  rw [clockBit_congr_prefix L hr, hf]
  unfold clockBit
  split_ifs with h
  · unfold chooseRequested
    rw [ht _ h]
  · rfl

namespace RepairClockInput
variable {V C : Type} (W : RepairClockInput V C)

def prefixRowsReset (row : V → ℕ → Option Bool×Bool) (fb : V → Bool) :
    RepairClockInput V C := {W with row := row,fallback := fb}

variable (row : V → ℕ → Option Bool×Bool) (fb : V → Bool)

theorem resetPrivate_request_of_rows (H : Hist C) (e : C×Fin 3) (k : ℕ)
    (b : Bool) (h : ∀ v,row v k=W.row v k) :
    (W.prefixRowsReset row fb).request H e k b=W.request H e k b := by
  unfold request proposal
  simp only [prefixRowsReset,h,route]

theorem resetPrivate_ready_of_prefix (H : Hist C) (e : C×Fin 3) (r : ℕ) (k : Fin 3)
    (h : ∀ v q,q<r → row v q=W.row v q) (hf : fb=W.fallback) :
    (W.prefixRowsReset row fb).ready H r e k = W.ready H r e k := by
  let T := W.prefixRowsReset row fb
  have hReq (u : C×Fin 3) (q : ℕ) (hq : q<r) (b : Bool) :
      T.request H u q b=W.request H u q b :=
    W.resetPrivate_request_of_rows row fb H u q b (fun v=>h v q hq)
  have hFirst (u : C×Fin 3) :
      firstClock r (T.request H u)=firstClock r (W.request H u) :=
    firstClock_congr_prefix r (fun q hq b=>hReq u q hq b)
  have hClock (u : C×Fin 3) :
      clockBit r (T.request H u) (T.tie u) (T.default u) =
        clockBit r (W.request H u) (W.tie u) (W.default u) := by
    apply clockBit_congr_prefix_rows r (fun q hq b=>hReq u q hq b)
    · intro q hq
      change frameBit (W.port u.1 u.2).2 (row (W.port u.1 u.2).1 q).2 =
        frameBit (W.port u.1 u.2).2 (W.row (W.port u.1 u.2).1 q).2
      rw [h _ q hq]
    · simp only [T,default,prefixRowsReset,hf]
  change T.ready H r e k=_
  unfold ready
  simp only [hFirst,hClock]
  rfl

theorem resetPrivate_write_of_prefix (H : Hist C) (r m : ℕ)
    (h : ∀ v q,q≤r → row v q=W.row v q) (hf : fb=W.fallback) :
    (W.prefixRowsReset row fb).write r m H = W.write r m H := by
  let T := W.prefixRowsReset row fb
  have hr (e : C×Fin 3) (k : Fin 3) :
      T.ready H r e k=W.ready H r e k :=
    W.resetPrivate_ready_of_prefix row fb H e r k (fun v q hq=>h v q hq.le) hf
  have hs : T.seed H r=W.seed H r := by
    funext e
    unfold seed
    simp only [hr]
    simp only [T,proposal,prefixRowsReset,h _ r le_rfl]
  have ht : T.follow H r=W.follow H r := by
    funext v e
    unfold follow
    simp only [hr]
    rfl
  change T.write r m H=_
  funext e t
  unfold write
  rw [hs,ht]

theorem resetPrivate_replay_of_prefix (caps : List ℕ) (r : ℕ) (H : Hist C)
    (h : ∀ v q,q<r+caps.length → row v q=W.row v q) (hf : fb=W.fallback) :
    (W.prefixRowsReset row fb).replay r caps H = W.replay r caps H := by
  induction caps generalizing r H with
  | nil => rfl
  | cons m caps ih =>
    have hw := W.resetPrivate_write_of_prefix row fb H r m
      (fun v q hq=>h v q (by simp only [List.length_cons]; omega)) hf
    simp only [replay,hw]
    apply ih
    intro v q hq
    exact h v q (by simp only [List.length_cons]; omega)

theorem resetPrivate_assign_of_prefix (caps : List ℕ) (v : V)
    (h : ∀ x q,q<caps.length → row x q=W.row x q) (hf : fb=W.fallback) :
    (W.prefixRowsReset row fb).assign caps v = W.assign caps v := by
  let T := W.prefixRowsReset row fb
  have hR : T.replay 0 caps (fun _ _=>False)=W.replay 0 caps (fun _ _=>False) :=
    W.resetPrivate_replay_of_prefix row fb caps 0 _ (by simpa only [zero_add] using h) hf
  change T.assign caps v=_
  unfold assign assignFrom
  rw [hR]
  change (match W.hard v with
    | some z=>z
    | none=>clockBit caps.length (T.variableReq _ v) (fun t=>(row v t).2) (fb v)) = _
  cases W.hard v with
  | some z => rfl
  | none =>
    apply clockBit_congr_prefix_rows caps.length
    · intro q hq b
      unfold variableReq proposal
      simp only [T,prefixRowsReset,h v q hq]
    · intro q hq
      rw [h v q hq]
    · rw [hf]

theorem resetPrivate_clauseFailure_of_prefix (caps : List ℕ) (c : C)
    (h : ∀ v q,q<caps.length → row v q=W.row v q) (hf : fb=W.fallback) :
    (W.prefixRowsReset row fb).clauseFailure caps c=W.clauseFailure caps c := by
  unfold clauseFailure
  change (∀ j,(W.prefixRowsReset row fb).assign caps (W.port c j).1 ≠ (W.port c j).2) = _
  simp only [W.resetPrivate_assign_of_prefix row fb caps _ h hf]

end RepairClockInput

#print axioms RepairClockInput.resetPrivate_replay_of_prefix
#print axioms RepairClockInput.resetPrivate_clauseFailure_of_prefix
end Response.SATModel.EnergyBridge
end

/- SATEnergyTrueClockWindowBank -/
/-! 
The actual capped clause test uses one concrete finite window and
one literal restriction of its original iid bank. The geometry and
address embedding are chosen before the private labels. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Finset Response.ER
namespace Response.SATModel.EnergyBridge
open RepairClockInput

def trueClockWindow (x : RootClauseScene) (caps : List ℕ) : Finset PhysicalRootClause :=
  let w : RootClockWorld := (x,(fun _ _=>(none,false),fun _=>false))
  {none} ∪ (univ : Finset (Fin 3)).biUnion (fun j =>
    (actualTreeClockInput w).finiteClauseBall (treeActiveClauseList w)
      (namedRootPort none j).1 caps.sum)

theorem trueClockWindow_root (x : RootClauseScene) (caps : List ℕ) :
    (none : PhysicalRootClause)∈trueClockWindow x caps :=
  mem_union_left _ (mem_singleton_self _)

theorem treeFiniteClauseBall_privateLabels (x : RootClauseScene) (z y : ClockSiteLabels)
    (v : PhysicalRootVariable) (d : ℕ) :
    (actualTreeClockInput (x,z)).finiteClauseBall (treeActiveClauseList (x,z)) v d =
      (actualTreeClockInput (x,y)).finiteClauseBall (treeActiveClauseList (x,y)) v d := by
  induction d generalizing v with
  | zero => rfl
  | succ d ih =>
    unfold finiteClauseBall
    rw [ih]
    rfl

theorem trueClockWindow_covers (w : RootClockWorld) (caps : List ℕ) (j : Fin 3) :
    (actualTreeClockInput w).clauseBall (namedRootPort none j).1 caps.sum ⊆
      (trueClockWindow w.1 caps : Set PhysicalRootClause) := by
  intro c hc
  have hm := (treeFiniteClauseBall_exact w (namedRootPort none j).1 caps.sum c).mpr hc
  rw [treeFiniteClauseBall_privateLabels w.1 w.2 (fun _ _=>(none,false),fun _=>false)] at hm
  exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,hm⟩)

def blankActualClock (x : RootClauseScene) :
    RepairClockInput PhysicalRootVariable PhysicalRootClause :=
  actualTreeClockInput (x,(fun _ _=>(none,false),fun _=>false))

abbrev trueClockWindowVar (x : RootClauseScene) (caps : List ℕ) :=
  {v // v∈(blankActualClock x).storedVars (trueClockWindow x caps) ∅}

def trueClockWindowEmbed (x : RootClauseScene) (caps : List ℕ) :
    trueClockWindowVar x caps ↪ PhysicalRootVariable :=
  ⟨Subtype.val,Subtype.val_injective⟩

def cachedPrivateRow {I : Type} {L : ℕ} (z : FiniteClockBank I L) (v : I) (q : ℕ) :
    Option Bool×Bool := if h : q<L then z.1 (v,⟨q,h⟩) else (none,false)

def treeFiniteBankFailure (x : RootClauseScene) (caps : List ℕ)
    (z : FiniteClockBank (trueClockWindowVar x caps) caps.length) : Prop :=
  let W := (blankActualClock x).storedClock (trueClockWindow x caps) ∅
  (W.prefixRowsReset (cachedPrivateRow z) z.2).clauseFailure caps ⟨none,trueClockWindow_root x caps⟩

theorem trueClockWindow_bankFailure (x : RootClauseScene) (caps : List ℕ) (z : ClockSiteLabels) :
    (x,z) ∈ cappedRootFailure caps ↔
      treeFiniteBankFailure x caps (readClockBank (trueClockWindowEmbed x caps) caps.length z) := by
  let w : RootClockWorld := (x,z)
  let Q := trueClockWindow x caps
  let C := actualTreeClockInput w
  let T := C.storedClock Q ∅
  let Z := readClockBank (trueClockWindowEmbed x caps) caps.length z
  let c : {c // c∈Q} := ⟨none,trueClockWindow_root x caps⟩
  have hB : C.clauseFailure caps none = T.clauseFailure caps c :=
    C.clauseFailure_from_stored_window Q ∅ caps none c.property (trueClockWindow_covers w caps)
  have hRow (v : trueClockWindowVar x caps) (q : ℕ) (hq : q<caps.length) :
      cachedPrivateRow Z v q=T.row v q := by
    simp only [cachedPrivateRow,dite_eq_left hq]
    rfl
  have hF : Z.2=T.fallback := rfl
  have hP := T.resetPrivate_clauseFailure_of_prefix (cachedPrivateRow Z) Z.2 caps c hRow hF
  have hJ : (T.prefixRowsReset (cachedPrivateRow Z) Z.2).clauseFailure caps c =
      treeFiniteBankFailure x caps Z := rfl
  change physicalFailureFrom w (replayClockCaps w 0 caps (actualClockHistory w 0)) caps.length = true ↔ _
  unfold physicalFailureFrom
  rw [decide_eq_true_eq]
  simp_rw [← actualTreeClockInput_assign w caps]
  change C.clauseFailure caps none ↔ treeFiniteBankFailure x caps Z
  rw [hB,← hP,hJ]


/-- A restriction of the physical bank has the exact finite average, even
for a test which is just a proposition about that bank. -/
theorem bank_read_exact_real {I : Type} [Fintype I] (δ : UnitInterval)
    (f : I ↪ PhysicalRootVariable) (L : ℕ) (P : FiniteClockBank I L → Prop) :
    (actualClockLabelLaw δ).real {z | P (readClockBank f L z)} =
      privateBankAvg δ L (fun z => if P z then (1:ℝ) else 0) := by
  have hRead : Measurable (readClockBank f L) := by
    apply Measurable.prodMk
    · exact Measurable.of_eval (fun i => (measurable_pi_apply i.2.val).comp
        ((measurable_pi_apply (f i.1)).comp measurable_fst))
    · exact Measurable.of_eval (fun i =>
        (measurable_pi_apply (f i)).comp measurable_snd)
  have hs : MeasurableSet {z | P z} := (Set.to_countable _).measurableSet
  change ((actualClockLabelLaw δ) (readClockBank f L ⁻¹' {z | P z})).toReal = _
  rw [← Measure.map_apply hRead hs,readClockBank_exact,probeMeasure_apply]
  rw [ENNReal.toReal_ofReal (Probe.nonneg _ (fun _ => by split <;> norm_num))]
  apply congrArg (Probe.avg _)
  funext z
  exact ite_congr (show (z ∈ {z | P z}) = P z from rfl) (fun _ => rfl) (fun _ => rfl)

theorem trueClockWindow_conditional_failureLaw (δ : UnitInterval) (x : RootClauseScene) (caps : List ℕ) :
    (actualClockLabelLaw δ).real {z | (x,z)∈cappedRootFailure caps} =
      privateBankAvg δ caps.length (fun z => if treeFiniteBankFailure x caps z then (1:ℝ) else 0) := by
  have he : {z | (x,z)∈cappedRootFailure caps} = {z |
      treeFiniteBankFailure x caps (readClockBank (trueClockWindowEmbed x caps) caps.length z)} := by
    ext z
    exact trueClockWindow_bankFailure x caps z
  rw [he]
  exact bank_read_exact_real δ (trueClockWindowEmbed x caps) caps.length (treeFiniteBankFailure x caps)

#print axioms trueClockWindow_bankFailure
#print axioms trueClockWindow_conditional_failureLaw
end Response.SATModel.EnergyBridge
end

/- SATEnergyLiteralGauge -/
/-! The rooted clock proof uses a variable's parent literal as its local
truth frame. Global absolute signs can be installed by one flip per
physical variable without changing any literal truth, proposal law,
or legal hard mark. The clash-free hypothesis for hard marks is real:
arbitrary two-sign conflict with a deterministic priority need not flip. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Response.ER Response.SATGraph Set
namespace Response.SATModel.EnergyBridge

def frameGauge (e b : Bool) : Bool := if e then !b else b

@[simp] theorem frameGauge_twice (e b : Bool) : frameGauge e (frameGauge e b)=b := by
  cases e <;> cases b <;> rfl

theorem frameGauge_eq_iff (e a b : Bool) : frameGauge e a=frameGauge e b ↔ a=b :=
  ⟨fun h=>by simpa only [frameGauge_twice] using congrArg (frameGauge e) h,congrArg (frameGauge e)⟩

def formulaGauge {n m : ℕ} (η : Fin n→Bool) (F : Formula n m) : Formula n m :=
  fun i j => ((F i j).1,frameGauge (η (F i j).1) (F i j).2)

def assignmentGauge {n : ℕ} (η : Fin n→Bool) (σ : Assignment n) : Assignment n :=
  fun x=>frameGauge (η x) (σ x)

theorem violations_of_gauge {n m : ℕ} (η : Fin n→Bool) (F : Formula n m) (σ : Assignment n) :
    violations (formulaGauge η F) (assignmentGauge η σ)=violations F σ := by
  unfold violations
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]
  refine and_congr_right (fun _ => forall_congr' (fun j=>?_))
  exact not_congr (frameGauge_eq_iff (η (F i j).1) (σ (F i j).1) (F i j).2)

theorem gauge_seen {n m : ℕ} (η : Fin n→Bool) (F : Formula n m) (hit : Fin m→Fin 3→Bool)
    (x : Fin n) (b : Bool) :
    sees (formulaGauge η F) hit x (frameGauge (η x) b) ↔ sees F hit x b := by
  constructor
  · rintro ⟨i,j,hi,hj,hHit⟩
    change (F i j).1=x at hi
    change frameGauge (η (F i j).1) (F i j).2=frameGauge (η x) b at hj
    rw [hi,frameGauge_eq_iff] at hj
    exact ⟨i,j,hi,hj,hHit⟩
  · rintro ⟨i,j,hi,hj,hHit⟩
    refine ⟨i,j,hi,?_ ,hHit⟩
    change frameGauge (η (F i j).1) (F i j).2=frameGauge (η x) b
    rw [hi,hj]

theorem gauge_hard_without_clash {n m : ℕ} (η : Fin n→Bool) (F : Formula n m)
    (hit : Fin m→Fin 3→Bool) (x : Fin n) (h : ¬(sees F hit x true ∧ sees F hit x false)) :
    markFromHits (formulaGauge η F) hit x = (markFromHits F hit x).map (frameGauge (η x)) := by
  have hT := gauge_seen η F hit x true
  have hF := gauge_seen η F hit x false
  cases he : η x
  · simp only [he,frameGauge,Bool.false_eq_true,ite_false] at hT hF
    unfold markFromHits
    rw [show sees (formulaGauge η F) hit x true = sees F hit x true from propext hT,
      show sees (formulaGauge η F) hit x false = sees F hit x false from propext hF]
    split_ifs <;> simp [frameGauge]
  · simp only [he,frameGauge,ite_true,Bool.not_true,Bool.not_false] at hT hF
    unfold markFromHits
    rw [show sees (formulaGauge η F) hit x false = sees F hit x true from propext hT,
      show sees (formulaGauge η F) hit x true = sees F hit x false from propext hF]
    by_cases h0 : sees F hit x true
    · have h1 : ¬sees F hit x false := fun q=>h ⟨h0,q⟩
      simp [h0,h1,frameGauge]
    · by_cases h1 : sees F hit x false <;> simp [h0,h1,frameGauge]

def clockBankGauge {I : Type} (η : I→Bool) (L : ℕ) :
    FiniteClockBank I L→FiniteClockBank I L :=
  fun z=>(fun i=>((z.1 i).1.map (frameGauge (η i.1)),frameGauge (η i.1) (z.1 i).2),
          fun i=>frameGauge (η i) (z.2 i))

theorem clockBankGauge_twice {I : Type} (η : I→Bool) (L : ℕ) :
    Function.Involutive (clockBankGauge η L) := by
  intro z
  apply Prod.ext
  · funext i
    apply Prod.ext
    · cases h : (z.1 i).1 <;> simp [clockBankGauge,h]
    · exact frameGauge_twice (η i.1) _
  · funext i
    exact frameGauge_twice (η i) _

theorem clockBankGauge_weight {I : Type} [Fintype I] (η : I→Bool) (L : ℕ) (δ : UnitInterval)
    (z : FiniteClockBank I L) :
    (finiteClockBankLaw δ I L).w (clockBankGauge η L z) = (finiteClockBankLaw δ I L).w z := by
  have hFair (e b : Bool) : fairBitLaw.w (frameGauge e b)=fairBitLaw.w b := by
    cases e <;> cases b <;> norm_num [frameGauge,fairBitLaw,booleanProbe]
  have hProposal (e : Bool) (b : Option Bool) :
      (actualProposalLaw δ).w (b.map (frameGauge e))=(actualProposalLaw δ).w b := by
    cases b <;> rfl
  unfold finiteClockBankLaw clockBankGauge
  simp only [Response.SATGraph.joint,Response.ER.Probe.iid,roundLabelLaw,hFair,hProposal]

theorem clockBankGauge_preserves {I : Type} [Fintype I] (η : I→Bool) (L : ℕ) (δ : UnitInterval) :
    MeasurePreserving (clockBankGauge η L) (probeMeasure (finiteClockBankLaw δ I L))
      (probeMeasure (finiteClockBankLaw δ I L)) := by
  let _ : MeasurableSpace I := ⊤
  let _ : DiscreteMeasurableSpace I := inferInstanceAs (@DiscreteMeasurableSpace I ⊤)
  have hM : Measurable (clockBankGauge η L) := measurable_of_finite _
  refine ⟨hM,Measure.ext_of_singleton (fun x=>?_ )⟩
  rw [Measure.map_apply hM (measurableSet_singleton _)]
  have hSet : clockBankGauge η L ⁻¹' {x}={clockBankGauge η L x} := by
    ext w
    constructor
    · intro h
      change clockBankGauge η L w=x at h
      change w=clockBankGauge η L x
      rw [← h]
      exact (clockBankGauge_twice η L w).symm
    · intro hw
      change clockBankGauge η L w=x
      rw [Set.mem_singleton_iff.mp hw,clockBankGauge_twice]
  rw [hSet,probeMeasure_singleton_weight,probeMeasure_singleton_weight,clockBankGauge_weight]

#print axioms violations_of_gauge
#print axioms gauge_hard_without_clash
#print axioms clockBankGauge_preserves
end Response.SATModel.EnergyBridge
end

/- SATEnergyLiteralGaugeReplay -/
/-! 
The physical variable's root-relative signs can be converted to the
original formula signs without changing the measured capped repair.
One flip is shared by all its ports, hard value and private labels. -/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge.RepairClockInput

variable {V C : Type} (W : RepairClockInput V C) (η : V→Bool)

def literalGauge : RepairClockInput V C where
  port c j := ((W.port c j).1,frameGauge (η (W.port c j).1) (W.port c j).2)
  active := W.active
  hard v := (W.hard v).map (frameGauge (η v))
  row v r := ((W.row v r).1.map (frameGauge (η v)),frameGauge (η v) (W.row v r).2)
  fallback v := frameGauge (η v) (W.fallback v)

theorem gauge_frameBit (e s b : Bool) :
    frameBit (frameGauge e s) b=frameGauge e (frameBit s b) := by
  cases e <;> cases s <;> cases b <;> rfl

theorem gauge_frameBit_joint (e s b : Bool) :
    frameBit (frameGauge e s) (frameGauge e b)=frameBit s b := by
  cases e <;> cases s <;> cases b <;> rfl

theorem gauge_option_eq (e b : Bool) (x : Option Bool) :
    x.map (frameGauge e)=some (frameGauge e b) ↔ x=some b := by
  cases x <;> simp [frameGauge_eq_iff]

theorem literalGauge_proposal (v : V) (r : ℕ) (b : Bool) :
    (W.literalGauge η).proposal v r (frameGauge (η v) b)=W.proposal v r b :=
  propext (gauge_option_eq _ _ _)

theorem literalGauge_route (v e : C×Fin 3) (b : Bool) :
    (W.literalGauge η).route v e b=W.route v e b := by
  unfold route
  change (_ ∧ (W.port v.1 v.2).1=(W.port e.1 e.2).1 ∧ _) = _
  apply propext
  refine and_congr_right (fun _=>and_congr_right (fun h=>?_))
  simp only [literalGauge,gauge_frameBit,h,frameGauge_eq_iff]

theorem literalGauge_request (H : Hist C) (e : C×Fin 3) :
    (W.literalGauge η).request H e=W.request H e := by
  funext r b
  unfold request
  change ((W.literalGauge η).proposal (W.port e.1 e.2).1 r
    (frameBit (frameGauge (η (W.port e.1 e.2).1) (W.port e.1 e.2).2) b) ∨ _) = _
  simp only [gauge_frameBit,W.literalGauge_proposal η,W.literalGauge_route η]

theorem literalGauge_ready (H : Hist C) (r : ℕ) (e : C×Fin 3) (k : Fin 3) :
    (W.literalGauge η).ready H r e k=W.ready H r e k := by
  let T := W.literalGauge η
  have ht (u : C×Fin 3) : T.tie u=W.tie u := by
    funext q
    exact gauge_frameBit_joint _ _ _
  have hf (u : C×Fin 3) : T.default u=W.default u := gauge_frameBit_joint _ _ _
  have hn (c : C) : T.noHard c=W.noHard c := by
    apply propext
    unfold noHard
    exact forall_congr' (fun _=>not_congr (gauge_option_eq _ _ _))
  have hs (u : C×Fin 3) : T.soft u=W.soft u := by
    unfold soft
    change (Option.map (frameGauge (η (W.port u.1 u.2).1)) (W.hard (W.port u.1 u.2).1)=none)=_
    cases W.hard (W.port u.1 u.2).1 <;> simp
  change T.ready H r e k=_
  unfold ready
  have hr (u : C × Fin 3) : T.request H u=W.request H u := W.literalGauge_request η H u
  simp only [hr,ht,hf,hn,hs]
  rfl

theorem literalGauge_replay (r : ℕ) (caps : List ℕ) (H : Hist C) :
    (W.literalGauge η).replay r caps H=W.replay r caps H := by
  have hSeed (D : Hist C) (t : ℕ) : (W.literalGauge η).seed D t=W.seed D t := by
    funext e
    simp only [seed,W.literalGauge_ready η]
    apply propext
    refine exists_congr (fun j => and_congr Iff.rfl ?_)
    change (W.literalGauge η).proposal (W.port e.1 j).1 t (frameBit (frameGauge (η (W.port e.1 j).1) (W.port e.1 j).2) false) ↔ _
    rw [gauge_frameBit,W.literalGauge_proposal η]
  have hFollow (D : Hist C) (t : ℕ) : (W.literalGauge η).follow D t=W.follow D t := by
    funext v e
    simp only [follow,W.literalGauge_ready η,W.literalGauge_route η]
  induction caps generalizing r H with
  | nil => rfl
  | cons m caps ih =>
    have hw : (W.literalGauge η).write r m H=W.write r m H := by
      funext e t
      unfold write
      rw [hSeed,hFollow]
    simpa only [replay,hw] using ih (r+1) (W.write r m H)

theorem literalGauge_variableReq (H : Hist C) (v : V) :
    (W.literalGauge η).variableReq H v =
      frameRequests (!η v) (W.variableReq H v) := by
  have hb (s : Bool) : frameBit (!η v) s=frameGauge (η v) s := by cases η v <;> rfl
  funext r b
  unfold variableReq frameRequests
  have hh := W.literalGauge_proposal η v r (frameGauge (η v) b)
  rw [frameGauge_twice] at hh
  rw [hb,hh]
  apply propext
  apply or_congr Iff.rfl
  refine exists_congr (fun e=>?_ )
  change ((W.port e.1 e.2).1=v ∧ frameGauge (η (W.port e.1 e.2).1) (W.port e.1 e.2).2=b ∧ _) ↔ _
  refine and_congr_right (fun he=>and_congr_left (fun _=>?_))
  rw [he,← frameGauge_eq_iff (η v) (frameGauge (η v) _) b,frameGauge_twice]

theorem literalGauge_assign (caps : List ℕ) (v : V) :
    (W.literalGauge η).assign caps v=frameGauge (η v) (W.assign caps v) := by
  unfold assign
  rw [W.literalGauge_replay η]
  unfold assignFrom
  rw [show (W.literalGauge η).hard v = (W.hard v).map (frameGauge (η v)) from rfl]
  cases W.hard v with
  | some b => rfl
  | none =>
    have hb (b : Bool) : frameBit (!η v) b=frameGauge (η v) b := by cases η v <;> rfl
    change clockBit caps.length ((W.literalGauge η).variableReq _ v)
      (fun t=>frameGauge (η v) (W.row v t).2) (frameGauge (η v) (W.fallback v)) = _
    rw [W.literalGauge_variableReq η]
    simpa only [hb] using clockBit_frame caps.length (!η v)
      (W.variableReq (W.replay 0 caps (fun _ _=>False)) v)
      (fun t=>(W.row v t).2) (W.fallback v)

theorem literalGauge_clauseFailure (caps : List ℕ) (c : C) :
    (W.literalGauge η).clauseFailure caps c=W.clauseFailure caps c := by
  apply propext
  unfold clauseFailure
  exact forall_congr' (fun j=>by
    change (W.literalGauge η).assign caps (W.port c j).1 ≠
      frameGauge (η (W.port c j).1) (W.port c j).2 ↔ _
    simp only [W.literalGauge_assign η,ne_eq,frameGauge_eq_iff])

#print axioms literalGauge_replay
#print axioms literalGauge_clauseFailure
end Response.SATModel.EnergyBridge.RepairClockInput
end

/- SATEnergyFiniteBankGaugeReplay -/
/-!  The true tested clause and the finite bank packet may
use different literal truth frames, but must flip each physical
variable's *same* private bank, not sample another independent bank. -/
noncomputable section
open scoped Classical
open Response.ER
namespace Response.SATModel.EnergyBridge
open RepairClockInput

def clockBankGaugeEquiv {V : Type} (η : V→Bool) (L : ℕ) :
    FiniteClockBank V L ≃ FiniteClockBank V L :=
  (clockBankGauge_twice η L).toPerm _

theorem finiteBankAvg_gauge {V : Type} [Fintype V] (η : V→Bool) (δ : UnitInterval) (L : ℕ)
    (f : FiniteClockBank V L→ℝ) :
    Probe.avg (finiteClockBankLaw δ V L) (fun z=>f (clockBankGauge η L z)) =
      Probe.avg (finiteClockBankLaw δ V L) f := by
  unfold Probe.avg
  refine Fintype.sum_equiv (clockBankGaugeEquiv η L) _ _ (fun z=>?_ )
  change (finiteClockBankLaw δ V L).w z * f (clockBankGauge η L z) =
    (finiteClockBankLaw δ V L).w (clockBankGauge η L z) * f (clockBankGauge η L z)
  rw [clockBankGauge_weight]

theorem cachedPrivateRow_gauge_prefix {V : Type} {L : ℕ} (η : V→Bool)
    (z : FiniteClockBank V L) (v : V) (q : ℕ) (hq : q<L) :
    cachedPrivateRow (clockBankGauge η L z) v q =
      ((cachedPrivateRow z v q).1.map (frameGauge (η v)),
        frameGauge (η v) (cachedPrivateRow z v q).2) := by
  simp only [cachedPrivateRow,dite_eq_left hq,clockBankGauge]

theorem finiteClockTest_gauge {V C : Type} (W : RepairClockInput V C) (η : V→Bool)
    (caps : List ℕ) (c : C) (z : FiniteClockBank V caps.length) :
    ((W.literalGauge η).prefixRowsReset (cachedPrivateRow (clockBankGauge η caps.length z))
      (clockBankGauge η caps.length z).2).clauseFailure caps c =
      (W.prefixRowsReset (cachedPrivateRow z) z.2).clauseFailure caps c := by
  let W₀ := W.prefixRowsReset (cachedPrivateRow z) z.2
  let T := W₀.literalGauge η
  let zg := clockBankGauge η caps.length z
  have he : (W.literalGauge η).prefixRowsReset (cachedPrivateRow zg) zg.2 =
      T.prefixRowsReset (cachedPrivateRow zg) zg.2 := rfl
  change ((W.literalGauge η).prefixRowsReset (cachedPrivateRow zg) zg.2).clauseFailure caps c=_
  rw [he]
  exact (T.resetPrivate_clauseFailure_of_prefix (cachedPrivateRow zg) zg.2 caps c
    (fun v q hq=>cachedPrivateRow_gauge_prefix η z v q hq) rfl).trans
      (W₀.literalGauge_clauseFailure η caps c)

theorem finiteClockAvg_same_literalFrame {V C : Type} [Fintype V] (W : RepairClockInput V C)
    (η : V→Bool) (δ : UnitInterval) (caps : List ℕ) (c : C) :
    Probe.avg (finiteClockBankLaw δ V caps.length) (fun z=>
      if ((W.literalGauge η).prefixRowsReset (cachedPrivateRow z) z.2).clauseFailure caps c
        then (1:ℝ) else 0) =
    Probe.avg (finiteClockBankLaw δ V caps.length) (fun z=>
      if (W.prefixRowsReset (cachedPrivateRow z) z.2).clauseFailure caps c then (1:ℝ) else 0) := by
  let f : FiniteClockBank V caps.length→ℝ:= fun z=>
    if ((W.literalGauge η).prefixRowsReset (cachedPrivateRow z) z.2).clauseFailure caps c
    then 1 else 0
  change Probe.avg _ f=_
  rw [← finiteBankAvg_gauge η δ caps.length f]
  simp only [f,finiteClockTest_gauge]

#print axioms finiteClockTest_gauge
#print axioms finiteClockAvg_same_literalFrame
end Response.SATModel.EnergyBridge
end
