module

public import SATEnergyFixedWindowStream
public import SATEnergyFixedWindowBridge
public import SATEnergyActualClauseRootProduct
public import SATEnergyFixedWindowNative
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import SATEnergyFixedWindowFitClock
@[expose] public section

/- RootLimit -/
/-! Test a genuine uniformly chosen root clause and all three branches
(including the distinguished first position). There is no density bias
and no excluded port at this initial node. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Filter
set_option Elab.async false
set_option maxHeartbeats 200000
namespace Response.SATModel.EnergyBridge.StreamTest
open WindowTrace

def payment (P : RootGate) (G : Fin 3 → UnitProbe) (w : SignedClauseWorld) : ℝ :=
  if P (nativeMarked 0 w) then trueClauseRootProduct G w else 0

theorem payment_int (P : RootGate) {G : Fin 3 → UnitProbe} (h : ∀ j, Measurable (G j)) :
    Integrable (payment P G) actualClauseSignedWordBase := by
  let _ := base_prob
  have hm : Measurable (trueClauseRootProduct G) :=
    Finset.measurable_prod _ (fun j _ =>
      measurable_subtypeVal.comp ((h j).comp
        (actualClauseNamedStream_measurable.comp (measurable_id.prodMk measurable_const))))
  have hP : Measurable (fun w => P (nativeMarked 0 w)) :=
    (measurable_of_countable P).comp (nativeMarked_meas 0)
  refine (integrable_const (1:ℝ)).mono'
    (Measurable.ite (hP.eq measurable_const).setOf hm measurable_const).aestronglyMeasurable ?_
  refine Eventually.of_forall fun w => ?_
  unfold payment
  split
  · have hn : 0 ≤ trueClauseRootProduct G w :=
      Finset.prod_nonneg (fun j _ => (G j _).property.1)
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact Finset.prod_le_one₀ (fun j _ => (G j _).property.1) (fun j _ => (G j _).property.2)
  simp

theorem root_limit (P : RootGate) (T : Fin 3 → Cyl) (G : Fin 3 → UnitProbe)
    (h : ∀ i, Law (T i) false (G i)) :
    Tendsto (fun n => ∫ w, payment P (fun j => read (T j) false n) w ∂actualClauseSignedWordBase)
      atTop (𝓝 (∫ w, payment P G w ∂actualClauseSignedWordBase)) := by
  let F := fun n j => read (T j) false n
  have hF (n : ℕ) (j : Fin 3) : Measurable (F n j) := atDepth_measurable _ _ _
  have hG (j : Fin 3) := (h j).measurable
  have hLim := trueClauseRoot_product_small F G hF hG (fun j => (h j).converges)
  apply tendsto_integral_of_L1 (payment P G) (payment_int P hG).aestronglyMeasurable
    (Eventually.of_forall fun n => payment_int P (hF n))
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hLim ε hε] with n hn
  refine le_trans (lintegral_mono ?_) hn
  intro w
  simp only [payment]
  split
  · rw [Real.eNorm_eq_ofReal_abs]
  simp

def rootRead (n : ℕ) (P : RootGate) (T : Fin 3 → Cyl) (p : AtWordPort (Level n)) : ℝ≥0∞ :=
  if h : p.1.1=3 then
    if gateAt n P p then
      ∏ j : Fin 3, wordCylinderRead (actualSignedWordSide n)
        ((T j).pull (openMap n)) false (p.1.2 (Fin.cast h.symm j))
    else 0
  else 0

theorem rootRead_int (n : ℕ) (P : RootGate) (T : Fin 3 → Cyl) :
    (∫⁻ p, rootRead n P T p ∂nativeRoot n).toReal =
      ∫ w, payment P (fun j => read (T j) false n) w ∂actualClauseSignedWordBase := by
  rw [nativeRoot,lintegral_map (measurable_of_countable _) (nativeMarked_meas n)]
  have hL (w : SignedClauseWorld) (i : Fin 3) :
      (actualClauseNamedStream (w,i.val)).val n = (actualClauseSignedWord n w).2 i := by
    change atPortLabel (readNamedPhysicalPort (actualClauseSignedWord n)
      (defaultWordPort (defaultSignedEdge n)) (w,i.val)) = _
    rw [readNamedPhysicalPort,dite_eq_left (show i.val < (actualClauseSignedWord n w).1 from i.isLt)]
    rfl
  have hP (w : SignedClauseWorld) :
      gateAt n P (nativeMarked n w) = P (nativeMarked 0 w) := by
    rfl
  have hu (i : Fin 3) (a : Level n) := wordCylinderRead_le_one
    _ (actualSignedWordSide_socket_finite n) ((T i).pull (openMap n)) false a
  have hf (w : SignedClauseWorld) : rootRead n P T (nativeMarked n w) ≠ ⊤ := by
    simp only [rootRead,dite_eq_left (show (nativeMarked n w).1.1 = 3 from rfl)]
    split
    · exact ne_of_lt (lt_of_le_of_lt (Finset.prod_le_one (fun i _ => hu i _)) ENNReal.one_lt_top)
    exact ENNReal.zero_ne_top
  have hm : Measurable (fun w => rootRead n P T (nativeMarked n w)) :=
    (measurable_of_countable (rootRead n P T)).comp (nativeMarked_meas n)
  rw [← integral_toReal hm.aemeasurable
    (Eventually.of_forall fun w => lt_top_iff_ne_top.mpr (hf w))]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [rootRead,dite_eq_left (show (nativeMarked n w).1.1 = 3 from rfl),hP,payment]
  split
  · rw [ENNReal.toReal_prod]
    unfold trueClauseRootProduct
    exact Finset.prod_congr rfl fun j _ => by simp only [read,atDepth,hL]; rfl
  exact ENNReal.toReal_zero

#print axioms root_limit
#print axioms rootRead_int
end Response.SATModel.EnergyBridge.StreamTest
end

/- Forest -/
/-! Compile a completed breadth-first queue into a forest of ordered
word queries. The unique incoming index is omitted, even for equal
letters. No truncation of arities is imposed. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Filter
set_option Elab.async false
set_option maxHeartbeats 210000
namespace Response.SATModel.EnergyBridge.StreamTest
open WindowTrace
attribute [local instance] listSpace listSingle

theorem write_once {A B : Type} [Nonempty B] (L : List A) (h : L.Nodup)
    (T : List B) (hT : T.length = L.length) : ∃ f : A → B, L.map f = T := by
  induction L generalizing T with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp hT
    exact ⟨fun _ => Classical.arbitrary _,rfl⟩
  | cons a L ih =>
    cases T with
    | nil => simp at hT
    | cons b T =>
      obtain ⟨hn,h⟩ := List.nodup_cons.mp h
      obtain ⟨f,hf⟩ := ih h T (Nat.succ.inj hT)
      refine ⟨fun i => if i=a then b else f i,?_⟩
      rw [List.map_cons,ite_eq_left rfl,← hf]
      apply congrArg (List.cons b)
      exact List.map_congr_left (fun i hi => ite_eq_right (by rintro rfl; contradiction))

abbrev Task (n : ℕ) := Bool × Level n × ℕ
abbrev down (n : ℕ) (v : Task n) : Task 0 := (v.1,openMap n v.2.1,v.2.2)
abbrev node (n : ℕ) := projectWordPort (openMap n)
def branch (n : ℕ) (T : Cyl) (v : Task n) :=
  wordCylinderRead (actualSignedWordSide n) (T.pull (openMap n)) v.1 v.2.1
def forest (n : ℕ) (Ts : List Cyl) (l : List (Task n)) :=
  (List.zipWith (branch n) Ts l).prod

def ports (p : AtWordPort (Level 0)) :=
  (List.finRange p.1.1).filter fun i => decide (i ≠ p.2)

theorem noDup_ports (p : AtWordPort (Level 0)) : (ports p).Nodup :=
  (List.nodup_finRange _).filter _

theorem ports_set (p : AtWordPort (Level 0)) :
    (ports p).toFinset = Finset.univ.erase p.2 := by
  ext i
  simp [ports]

def heirs {n : ℕ} (b : Bool) (d : ℕ) (p : AtWordPort (Level n)) : List (Task n) :=
  if d = 0 then [] else children (!b) (d-1) p false

theorem heirs_map {n : ℕ} (b : Bool) (d : ℕ) (p : AtWordPort (Level n)) :
    (heirs b d p).map (down n) = heirs b d (node n p) := by
  unfold heirs
  split
  · rfl
  simp only [children,List.map_map,Function.comp_def,down,node,projectWordPort,rawRead]
  rfl

theorem cost_arms (n : ℕ) (b : Bool) (d : ℕ) (p : AtWordPort (Level n))
    (G : Fin p.1.1 → Cyl) :
    forest n ((ports (node n p)).map G) (children (!b) d p false) =
      ∏ j ∈ Finset.univ.erase p.2, branch n (G j) (!b,p.1.2 j,d) := by
  have he := List.prod_toFinset (fun j => branch n (G j) (!b,p.1.2 j,d))
    (noDup_ports (node n p))
  erw [ports_set (node n p)] at he
  erw [he]
  change (List.zipWith (branch n) ((ports (node n p)).map G)
    ((ports (node n p)).map (fun i => (!b,p.1.2 i,d)))).prod = _
  erw [List.zipWith_map,List.zipWith_self]

def gate (p : AtWordPort (Level 0)) : RootGate := fun q => decide (q = p)
def openSingle (p : AtWordPort (Level 0)) (G : Fin p.1.1 → Cyl) : Cyl :=
  .openWord p.1.1 (gate p) G

def bankTerm (n : ℕ) (b : Bool) (p : AtWordPort (Level 0))
    (G : Fin p.1.1 → Cyl) (q : AtWordPort (Level n)) :=
  cylinderNodeRead (actualSignedWordSide n) b p.1.1 (gateAt n (gate p))
    (fun j => (G j).pull (openMap n)) q

theorem bankTerm_eq (n : ℕ) (b : Bool) (p : AtWordPort (Level 0))
    (G : Fin p.1.1 → Cyl) (q : AtWordPort (Level n)) (h : node n q = p) (d : ℕ) :
    bankTerm n b p G q =
      forest n ((ports p).map G) (children (!b) d q false) := by
  subst p
  erw [cost_arms n b d q G]
  unfold bankTerm cylinderNodeRead
  rw [dite_eq_left (show q.1.1 = (node n q).1.1 from rfl),ite_eq_left (show gateAt n (gate (node n q)) q = true
    from decide_eq_true rfl)]
  rfl

theorem bankTerm_ne (n : ℕ) (b : Bool) (p : AtWordPort (Level 0))
    (G : Fin p.1.1 → Cyl) (q : AtWordPort (Level n)) (h : node n q ≠ p) :
    bankTerm n b p G q = 0 := by
  have hn : gateAt n (gate p) q = false := decide_eq_false h
  simp only [bankTerm,cylinderNodeRead,hn,Bool.false_eq_true,ite_false,dite_eq_ite,ite_self]

theorem encode_children (p : AtWordPort (Level 0)) (b : Bool) (d : ℕ)
    (Ts : List Cyl) (ht : Ts.length = (heirs b d p).length) :
    ∃ G : Fin p.1.1 → Cyl, ∀ n q, node n q = p →
      bankTerm n b p G q = forest n Ts (heirs b d q) := by
  cases d with
  | zero =>
    refine ⟨fun _ => .any,?_⟩
    intro n q he
    subst p
    erw [bankTerm_eq _ _ _ _ _ rfl 0,cost_arms n b 0 q (fun _ => .any)]
    simp [heirs,forest,branch,WordCylinder.pull,wordCylinderRead]
  | succ d =>
    have hh : Ts.length = (ports p).length := by
      simpa only [heirs, Nat.succ_ne_zero,ite_false,children,List.length_map,ports,Bool.false_or] using ht
    let _ : Nonempty Cyl := ⟨.any⟩
    obtain ⟨G,hG⟩ := write_once _ (noDup_ports p) Ts hh
    refine ⟨G,fun n q he => ?_⟩
    rw [bankTerm_eq _ _ _ _ _ he d,hG]
    rfl

#print axioms encode_children
end Response.SATModel.EnergyBridge.StreamTest
end

/- Compile -/
/-! Exact atom compiler. A projected complete breadth-first transcript
factors into one finite query per pending port; this identity is exact
at every resolution, with queries independent of that resolution. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Filter
set_option Elab.async false
set_option maxHeartbeats 280000
namespace Response.SATModel.EnergyBridge.StreamTest
open WindowTrace
attribute [local instance] listSpace listSingle

def weight (r n : ℕ) (q : Queue (Level n)) (l : PlainWindow 0) :=
  complete (native n (defaultSignedEdge n)) r q ((List.map (node n)) ⁻¹' {l})

theorem weight_cons (r n : ℕ) (q : Queue (Level n)) (hq : q ≠ some [])
    (p : AtWordPort (Level 0)) (l : PlainWindow 0) :
    weight r n q (p::l) =
      ∫⁻ z, (if node n z = p then weight r n (expand r q z) l else 0)
        ∂native n (defaultSignedEdge n) q := by
  have hm := (measurable_of_countable (List.map (node n))) (measurableSet_singleton (p::l))
  rw [weight,complete_cons _ _ _ hq, Measure.sum_apply _ hm,lintegral_countable']
  apply tsum_congr
  intro z
  rw [_root_.smul_apply,smul_eq_mul,Measure.map_apply (measurable_of_countable _) hm,mul_comm]
  by_cases hz : node n z = p
  · have he : List.cons z ⁻¹' (List.map (node n) ⁻¹' {p::l}) =
        List.map (node n) ⁻¹' {l} := by ext; simp [hz]
    rw [he,ite_eq_left hz]
    rfl
  have he : List.cons z ⁻¹' (List.map (node n) ⁻¹' {p::l}) = ∅ := by ext; simp [hz]
  rw [he,ite_eq_right hz,measure_empty]

theorem step_eq {n : ℕ} (r : ℕ) (b : Bool) (a : Level n) (d : ℕ)
    (q : List (Task n)) (p : AtWordPort (Level n)) :
    expand r (some ((b,a,d)::q)) p = some (q ++ heirs b d p) := by
  cases d <;> simp [expand,heirs]

theorem one_read (n : ℕ) (b : Bool) (a : Level n) (d : ℕ)
    (q : List (Task n)) (p : AtWordPort (Level 0)) (G : Fin p.1.1 → Cyl) :
    branch n (openSingle p G) (b,a,d) =
      ∫⁻ z, bankTerm n b p G z ∂native n (defaultSignedEdge n) (some ((b,a,d)::q)) := by
  cases b <;> rfl

theorem compile (r : ℕ) (u : List (Task 0)) (l : PlainWindow 0) (ht : terminal r (some u) l) :
    ∃ Ts : List Cyl, Ts.length = u.length ∧
      ∀ n (q : List (Task n)), q.map (down n) = u → weight r n (some q) l = forest n Ts q := by
  induction l generalizing u with
  | nil =>
    simp [terminal] at ht
    subst u
    refine ⟨[],rfl,fun n q hq => ?_⟩
    simp only [List.map_eq_nil_iff] at hq
    subst q
    rw [weight,complete_empty,Measure.dirac_apply' _
      ((measurable_of_countable _) (measurableSet_singleton _))]
    simp [forest]
  | cons p l ih =>
    rcases u with _|⟨⟨b,a,d⟩,u⟩
    · exact (ht.1 rfl).elim
    rw [terminal,step_eq] at ht
    obtain ⟨Ts,hT,hf⟩ := ih _ ht.2
    rw [List.length_append] at hT
    let old := Ts.take u.length
    let extra := Ts.drop u.length
    have ho : old.length = u.length := by simp [old,hT]
    have hx : extra.length = (heirs b d p).length := by simp [extra,hT]
    have hsplit : old ++ extra = Ts := List.take_append_drop _ _
    obtain ⟨G,hG⟩ := encode_children p b d extra hx
    refine ⟨openSingle p G :: old,by simp [ho],?_⟩
    rintro n (_|⟨⟨c,x,t⟩,q⟩) hq
    · contradiction
    simp only [List.map_cons,List.cons.injEq,down,Prod.mk.injEq] at hq
    rcases hq with ⟨⟨rfl,rfl,rfl⟩,hq⟩
    have hlen : old.length = q.length := ho.trans (by simpa using (congrArg List.length hq).symm)
    rw [weight_cons r n _ (by simp),forest,List.zipWith_cons_cons,List.prod_cons,one_read _ _ _ _ q,
      ← lintegral_mul_const _ (measurable_of_countable _)]
    apply lintegral_congr
    intro z
    by_cases hz : node n z = p
    · rw [ite_eq_left hz,step_eq,hf n _ (by rw [List.map_append,heirs_map,hz];exact congrArg (· ++ _) hq),
        hG n z hz,← hsplit,forest,List.zipWith_append hlen,List.prod_append,mul_comm]
      rfl
    rw [ite_eq_right hz,bankTerm_ne _ _ _ _ _ hz,zero_mul]

#print axioms compile
end Response.SATModel.EnergyBridge.StreamTest
end

/- RootCompiler -/
/-! A fixed projected transcript of the actual clock tree has three
ordered children at the root, regardless of the degree of each later
variable. All three are included and the dummy root port is kept. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Filter
set_option Elab.async false
set_option maxHeartbeats 320000
namespace Response.SATModel.EnergyBridge.StreamTest
open WindowTrace
attribute [local instance] listSpace listSingle

theorem root_arms (n r : ℕ) (T : Fin 3 → Cyl) (q : AtWordPort (Level n))
    (h : q.1.1=3) :
    forest n ((List.finRange 3).map T) (children false r q true) =
      ∏ j : Fin 3, branch n (T j) (false,q.1.2 (Fin.cast h.symm j),r) := by
  rcases q with ⟨⟨k,t⟩,j⟩
  change k=3 at h
  subst k
  have he := List.prod_toFinset (fun i => branch n (T i) (false,t i,r)) (List.nodup_finRange 3)
  rw [show (List.finRange 3).toFinset = Finset.univ from by ext; simp] at he
  simp only [forest,children,Bool.true_or, List.filter_true,List.zipWith_map,List.zipWith_self]
  exact he.symm

theorem root_map (n r : ℕ) (q : AtWordPort (Level n)) :
    (children false r q true).map (down n) = children false r (node n q) true := by
  simp only [children,List.map_map,Function.comp_def,down,node,projectWordPort,rawRead]
  rfl

def Compiled (r : ℕ) (p : AtWordPort (Level 0)) (l : PlainWindow 0) (T : Fin 3 → Cyl) :=
  ∀ n (q : List (Task n)), q.map (down n) = children false r p true →
    weight r n (some q) l = forest n ((List.finRange 3).map T) q

theorem compile_root (r : ℕ) (p : AtWordPort (Level 0)) (l : PlainWindow 0)
    (hp : p.1.1=3) (ht : terminal r none (p::l)) :
    ∃ T, Compiled r p l T := by
  have hr : terminal r (some (children false r p true)) l := ht.2
  obtain ⟨Ts,hLen,hf⟩ := compile _ _ _ hr
  have hL : Ts.length = (List.finRange 3).length := by
    simpa [children,hp] using hLen
  let _ : Nonempty Cyl := ⟨.any⟩
  obtain ⟨T,ht⟩ := write_once _ (List.nodup_finRange 3) Ts hL
  refine ⟨T,?_⟩
  unfold Compiled
  rw [ht]
  exact hf

theorem weight_root (r n : ℕ) (p : AtWordPort (Level 0)) (l : PlainWindow 0)
    (hp : p.1.1=3) (T : Fin 3 → Cyl) (hf : Compiled r p l T) :
    (projected r n) {p::l} = ∫⁻ z, rootRead n (gate p) T z ∂nativeRoot n := by
  rw [projected,Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  change weight r n none (p::l) = _
  rw [weight_cons r n none (by simp)]
  change (∫⁻ z, (if node n z=p then weight r n (some (children false r z true)) l else 0)
    ∂nativeRoot n) = _
  apply lintegral_congr
  intro z
  by_cases hz : node n z = p
  · have hm := root_map n r z
    rw [hz] at hm
    have hk : z.1.1=3 := (congrArg (fun x => x.1.1) hz).trans hp
    have hg : gateAt n (gate p) z = true := decide_eq_true hz
    rw [ite_eq_left hz,hf n _ hm,root_arms _ _ _ _ hk,rootRead,dite_eq_left hk,ite_eq_left hg]
    rfl
  have hg : gateAt n (gate p) z = false := decide_eq_false hz
  simp [rootRead,hg,hz]

theorem limit_atom (r : ℕ) (p : AtWordPort (Level 0)) (l : PlainWindow 0)
    (hp : p.1.1=3) (T : Fin 3 → Cyl) (hf : Compiled r p l T)
    (G : Fin 3 → UnitProbe) (hg : ∀ i, Law (T i) false (G i)) :
    Tendsto (fun n => (projected r n).real {p::l}) atTop
      (𝓝 (∫ w, payment (gate p) G w ∂actualClauseSignedWordBase)) := by
  simp only [Measure.real,weight_root r _ p l hp T hf,rootRead_int]
  exact root_limit _ _ G hg

#print axioms limit_atom
end Response.SATModel.EnergyBridge.StreamTest
end

/- Scene -/
/-! A coupling of signed transcripts and actual scenes can choose
orientations and entry slots in an arbitrary dependent way, conditional
on the entire scene, before the iid clocks are read. Only the *physical*
scene marginal and the visible ordered transcript marginal matter. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 200000
open scoped Classical ENNReal Topology
open MeasureTheory Filter Response.ER Response.SATGraph Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn Schedule RepairClockInput FixedBank
attribute [local instance 2500] FixedBank.bankFin
attribute [local instance] listSpace listSingle

section
variable {I Ω Ω' Ω'' : Type} [Fintype I] [MeasurableSpace Ω]
  [MeasurableSpace Ω'] [MeasurableSpace Ω''] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (ν : Measure Ω') [IsProbabilityMeasure ν] (ρ : Measure Ω'') [IsProbabilityMeasure ρ]
  (X : Ω → Ω') (hx : MeasurePreserving X μ ν)
  (p : Probe.Law I) (E : I → Set Ω) (hE : ∀ i, MeasurableSet (E i)) (S : Set (Ω' × Ω''))

include hx hE in
theorem compare_banks
    (h : ∀ᵐ w ∂μ, Probe.avg p (fun i => if w ∈ E i then (1:ℝ) else 0) ≤
      ρ.real {y | (X w,y) ∈ S}) :
    Probe.avg p (fun i => μ.real (E i)) ≤ (ν.prod ρ).real S := by
  let A := toMeasurable (ν.prod ρ) S
  have ha : MeasurableSet A := measurableSet_toMeasurable _ _
  let g (x : Ω') := ρ (Prod.mk x ⁻¹' A)
  have hg : Measurable g := measurable_measure_prodMk_left ha
  have he : (ν.prod ρ) S = ∫⁻ w, g (X w) ∂μ := by
    rw [← measure_toMeasurable (μ:=ν.prod ρ) S,Measure.prod_apply ha,
      ← lintegral_map hg hx.measurable,hx.map_eq]
  let J (i : I) (w : Ω) : ℝ := if w ∈ E i then 1 else 0
  have hJ (i : I) : Integrable (fun w => p.w i * J i w) μ :=
    ((integrable_const (1:ℝ)).indicator (hE i)).const_mul _
  have eq : Probe.avg p (fun i => μ.real (E i)) = ∫ w, ∑ i, p.w i * J i w ∂μ := by
    rw [integral_finsetSum _ (fun i _ => hJ i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul]
    have hh : J i = (E i).indicator (fun _ => (1:ℝ)) := by
      funext w
      simp only [J,Set.indicator]
    rw [hh,integral_indicator (hE i),setIntegral_const]
    simp
  have hm : AEMeasurable (fun w => g (X w)) μ := (hg.comp hx.measurable).aemeasurable (μ:=μ)
  have hf : (∫⁻ w, g (X w) ∂μ) ≠ ⊤ := by rw [← he]; exact measure_ne_top _ _
  rw [eq,Measure.real,he,← integral_toReal hm (Eventually.of_forall fun _ => measure_lt_top _ _)]
  refine integral_mono_ae (integrable_finsetSum _ (fun i _ => hJ i))
    (integrable_toReal_of_lintegral_ne_top hm hf) ?_
  filter_upwards [h] with w hw
  refine hw.trans (measureReal_mono ?_)
  intro y hy
  exact subset_toMeasurable (ν.prod ρ) S hy
end

def PhysicalFit (caps : List ℕ) (x : RootClauseScene) (l : PlainWindow 0) : Prop :=
  match l with
  | [] => False
  | p::tail => Fits caps x (labelled frontier (opening (2*caps.sum+2) p) tail)

def CoupledWindows : Prop :=
  ∀ caps : List ℕ, ∃ ν : Measure (RootClauseScene × PlainWindow 0), IsProbabilityMeasure ν ∧
    MeasurePreserving Prod.fst ν rootedClauseWarningLaw ∧
    (∀ᵐ w ∂ν, PhysicalFit caps w.1 w.2) ∧
    ∀ x, Tendsto (fun d => (projected (2*caps.sum+2) d).real {x})
      atTop (𝓝 ((ν.map Prod.snd).real {x}))

theorem actual_of_coupled (h : CoupledWindows) : ActualWindows := by
  intro caps
  obtain ⟨ν,hν,hfst,hfit,ha⟩ := h caps
  refine ⟨ν.map Prod.snd,(Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 hν,
    ha,?_⟩
  intro δ _ L
  let U (i : Bank caps L) := observe (2*caps.sum+2) (FixedBank.test δ caps L (visibleHit 0) i)
  have hm (i) : MeasurableSet (U i) := trivial
  have he (i) : (ν.map Prod.snd).real (U i) = ν.real (Prod.snd ⁻¹' U i) := by
    rw [Measure.real,Measure.real,Measure.map_apply measurable_snd (hm i)]
  change Probe.avg _ (fun i => (ν.map Prod.snd).real (U i)) ≤ _
  simp_rw [he]
  apply compare_banks ν rootedClauseWarningLaw (actualClockLabelLaw δ) _ hfst _
    (fun i => Prod.snd ⁻¹' U i) (fun i => measurable_snd (hm i)) (cappedRootFailure caps)
  filter_upwards [hfit] with w hw
  rcases w with ⟨x,_|⟨p,l⟩⟩
  · exact hw.elim
  exact fits_test δ caps x L p _ hw

theorem realization_of_coupled (h : CoupledWindows) (p : Redraw.PriceOffer newDraw) :
    Boundary.Realization 0 :=
  new_realization (native_transport (comparison_of_windows (actual_of_coupled h))) p

#print axioms compare_banks
#print axioms realization_of_coupled
end Response.SATModel.EnergyBridge.WindowTrace
end
