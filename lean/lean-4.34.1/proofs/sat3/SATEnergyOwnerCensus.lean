module

public import SATEnergyFrameAccess
public import SATEnergyActiveWords
public import SATEnergyNonnegativeHead
@[expose] public section

noncomputable section
open scoped Classical Topology ENNReal
open Filter Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open ReverseReport CensusReturn Boundary
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
variable {d : ℕ} {e : LiteralEdgeReport d ↪ ℕ} {F : Filter (Witness e)} {Γ : SignedReports d}

def clauseT : PublicType := ⟨3,fun _=>false⟩

theorem active_type {s : Bool} {t : PublicType} (i : ActiveWord d s t) :
    publicSigns s ⟨t.1,i.val⟩ = t.2 := by
  by_contra! h
  exact i.property (by rw [wordRate,ite_eq_right h])

theorem clause_active {t : PublicType} (i : ActiveWord d true t) : t = clauseT := by
  have ht := active_type i
  have he : t.1 = 3 := by
    by_contra hn
    let _ : MeasurableSingletonClass (CountedReport (SignedLiteralEdgeReport d)) := countedReport_singleton
    have hem : actualClauseSignedWord d ⁻¹' {⟨t.1,i.val⟩} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      exact hn (congrArg Sigma.fst (show actualClauseSignedWord d x = ⟨t.1,i.val⟩ from hx)).symm
    apply i.property
    rw [wordRate,ite_eq_left ht,nativeLiteralWordSides_apply_clause,actualClauseSignedWordLaw,
        _root_.smul_apply,smul_eq_mul,Measure.map_apply (actualClauseSignedWord_measurable d)
          (measurableSet_singleton _),hem,measure_empty,mul_zero]
  refine Eq.trans (b := (⟨t.1,fun _=>false⟩ : PublicType)) ?_
    (congrArg (fun n => (⟨n,fun _=>false⟩ : PublicType)) he)
  exact congrArg (Sigma.mk t.1) ht.symm

def Size.frame (x : Size e) := fittedFrame d x.D x.N (keep_meas d e x.m) x.hs
def Size.freq (x : Size e) {s : Bool} {t : PublicType} (w : ActiveWord d s t) : ℝ :=
  let u := rawRead (encode e x.m) ⟨t.1,w.val⟩
  ((if s then x.frame.clCount u else x.frame.vrCount u : ℕ) : ℝ) / x.N

theorem freq_limit (hk : Tendsto Witness.key F threeCutoff)
    {s : Bool} {t : PublicType} (ht : 0 < t.1) (w : ActiveWord d s t) :
    Tendsto (fun x : Witness e => x.toSize.freq w) F (𝓝 (activeRate w)) := by
  let m := fun x : Witness e => x.toSize.m
  let D := fun x : Witness e => x.toSize.D
  let N := fun x : Witness e => x.toSize.N
  let ok := fun x : Witness e => x.toSize.hs
  let : ∀ x, NeZero (MacroN d e (m x) (N x)) := fun x => x.toSize.hm
  rw [activeRate,wordRate,ite_eq_left (active_type w)]
  cases s
  · exact vrCount_limit m D N ok hk ⟨t.1,w.val⟩ ht
  · exact clCount_limit m D N ok hk ⟨t.1,w.val⟩ (congrArg Sigma.fst (clause_active w))

def Witness.dictionary (x : Witness e) {s : Bool} {t : PublicType}
    (S : Finset (ActiveWord d s t)) :=
  finiteSaving (fun i : S => i.val.val) (fun i : S => x.toSize.freq i.val)
    (fun j => column e j x.toSize.m x.toSize.N) (visits x.reports s t)

theorem nonnegative_freq (x : Size e) {s : Bool} {t : PublicType} (w : ActiveWord d s t) :
    0 ≤ x.freq w := by
  unfold Size.freq
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem cost_curve {X : Type} {G : Filter X} (u : X → ℕ) (v : X → ℕ) (w : X → ℕ)
    (f : ℕ → ℕ → ℝ) (b : ℝ)
    (h : Tendsto (fun z : ℕ × ℕ × ℕ => f z.1 z.2.2) threeCutoff (𝓝 b))
    (hk : Tendsto (fun x => (u x,v x,w x)) G threeCutoff) :
    Tendsto (fun x => f (u x) (w x)) G (𝓝 b) := h.comp hk

theorem column_cost (hk : Tendsto Witness.key F threeCutoff) (j : SignedLiteralEdgeReport d) :
    Tendsto (fun x => column e j x.toSize.m x.toSize.N) F (𝓝 (portPrior j)) :=
  cost_curve (fun x : Witness e=>x.toSize.m) (fun x=>x.toSize.D) (fun x=>x.toSize.N)
    (column e j) (portPrior j) (column_filter e j) hk

theorem visit_cost (hr : Tendsto Witness.reports F (𝓝 Γ)) (s : Bool) :
    Tendsto (fun x => x.reports (!s)) F (𝓝 (Γ (!s))) :=
  tendsto_pi_nhds.mp hr (!s)

set_option maxHeartbeats 220000 in
theorem dictionary_limit (hk : Tendsto Witness.key F threeCutoff)
    (hr : Tendsto Witness.reports F (𝓝 Γ))
    {s : Bool} {t : PublicType} (ht : 0<t.1) (S : Finset (ActiveWord d s t)) :
    Tendsto (fun x => Witness.dictionary x S) F (𝓝 (finiteSaving
      (fun i : S => i.val.val) (fun i : S => activeRate i.val) portPrior (visits Γ s t))) := by
  unfold Witness.dictionary
  refine finiteSaving_limit (J:=SignedLiteralEdgeReport d) (K:=Fin t.1) (W:=S) F (fun i : S => i.val.val) (fun x i => x.toSize.freq i.val)
    (fun i => activeRate i.val) ?_ ?_ ?_
    (fun x j => column e j x.toSize.m x.toSize.N) portPrior
    ?_ ?_
    (fun x => visits x.reports s t) (visits Γ s t) ?_
  · exact fun i => freq_limit hk ht i.val
  · exact fun _ => ENNReal.toReal_nonneg
  · exact Eventually.of_forall fun x i => nonnegative_freq x.toSize i.val
  · exact column_cost hk
  · exact fun i => positive_prior s t i.val.val i.val.property
  · exact fun _ => visit_cost hr s

def Size.held (x : Size e) {s : Bool} {t : PublicType}
    (S : Finset (ActiveWord d s t)) := ∀ i : S, ∀ k,e (i.val.val k).2 < x.m

theorem all_held (hk : Tendsto Witness.key F threeCutoff)
    {s : Bool} {t : PublicType} (S : Finset (ActiveWord d s t)) :
    ∀ᶠ x in F, x.toSize.held S :=
  eventually_all.mpr fun i => eventually_all.mpr fun k =>
    hk.eventually (cutoff_event (P:=fun m _ => e (i.val.val k).2 < m)
      ((eventually_gt_atTop _).mono fun _ h => Eventually.of_forall (fun _=>h)))

#print axioms dictionary_limit
#print axioms all_held
end Response.SATModel.EnergyBridge.WindowTrace
