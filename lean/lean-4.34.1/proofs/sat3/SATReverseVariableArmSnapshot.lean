module

public import SATEnergyVariableDepthSufficiency
public import SATEnergyActualNamedWordWorld
public import SATEnergyWholeEdgeLastWord
@[expose] public section

/-! A variable reads exactly the ordered incoming clause shapes and
their conjunction bits. In particular, no separate observation of
the two children of any one incoming clause is needed. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

abbrev ClausePanel (d : ℕ) :=
    ((k : Fin (d+1))→BareShape k.val × BareShape k.val) × Bool
abbrev ArmPanel (d : ℕ) := CountedReport (ClausePanel d)
abbrev StarPanel (d : ℕ) := ArmPanel d × ArmPanel d

def armPanel (d : ℕ) (s : Bool) (w : RootVariableWorld) : ArmPanel d :=
  let a := originalSignArm w.1 s
  ⟨a.1,fun i=>(fun k=>bareChildShape k.val (a.2 i),namedRootClauseHit s i.val w.2)⟩

def starPanel (d : ℕ) (w : RootVariableWorld) : StarPanel d :=
  (armPanel d true w,armPanel d false w)

theorem armPanel_measurable (d : ℕ) (s : Bool) : Measurable (armPanel d s) := by
  let F : RootVariableWorld×ℕ→ArmPanel d := fun p=>⟨p.2,fun i=>
    (fun k=>bareChildShape k.val (rawClauseAt i.val (originalSignArm p.1.1 s)),
      namedRootClauseHit s i.val p.1.2)⟩
  have hF : Measurable F := by
    apply measurable_from_prod_countable_left
    intro n
    apply (measurable_sigma_mk_of n).comp
    refine Measurable.of_eval fun i : Fin n=>Measurable.prodMk ?_
      ((namedRootClauseHit_measurable s i.val).comp measurable_snd)
    refine Measurable.of_eval fun k : Fin (d+1)=>?_
    have h : Measurable (fun p : WholeHalf=>readBareShape k.val (p k.val)) :=
      (readBareShape_measurable k.val).comp (measurable_pi_apply k.val)
    exact ((h.comp measurable_fst).prodMk (h.comp measurable_snd)).comp
      ((rawClauseAt_measurable i.val).comp ((originalSignArm_measurable s).comp measurable_fst))
  have hK : Measurable (fun w : RootVariableWorld => (originalSignArm w.1 s).1) :=
    countedDegreeNat_measurable.comp ((originalSignArm_measurable s).comp measurable_fst)
  have he : armPanel d s=F∘(fun w=>(w,(originalSignArm w.1 s).1)) := by
    funext w
    refine congrArg (Sigma.mk (β:=fun n=>Fin n→ClausePanel d) _) ?_
    funext i
    have hi : rawClauseAt i.val (originalSignArm w.1 s)=(originalSignArm w.1 s).2 i := by
      simp [rawClauseAt,pickCounted,i.isLt]
    simp only [hi]
  rw [he]
  exact hF.comp (measurable_id.prodMk hK)

theorem starPanel_measurable (d : ℕ) : Measurable (starPanel d) :=
  (armPanel_measurable d true).prodMk (armPanel_measurable d false)

theorem variableWord_panel_congr {d : ℕ} {v w : RootVariableWorld}
    (h : starPanel d v=starPanel d w) :
    actualVariableSignedWord d v=actualVariableSignedWord d w := by
  have ha (s : Bool) : armPanel d s v=armPanel d s w := by
    cases s
    · exact congrArg Prod.snd h
    · exact congrArg Prod.fst h
  have hB : armBareAgree d v.1 w.1 := by
    intro k hk s
    exact congrArg (rawRead (fun a : ClausePanel d=>a.1 ⟨k,Nat.lt_succ_of_le hk⟩)) (ha s)
  have hH : rootHitsAgree v w := by
    intro s j hj
    let H : ArmPanel d→Bool := fun a=>if h':j<a.1 then (a.2 ⟨j,h'⟩).2 else false
    have hk : j<(originalSignArm w.1 s).1 := armBareAgree_length hB s ▸ hj
    simpa only [H,armPanel,dite_eq_left hj,dite_eq_left hk] using congrArg H (ha s)
  have aux {m n : ℕ} (hm : m=n) (X Y : ℕ→LiteralEdgeReport d)
      (hXY : ∀ j,j<m→X j=Y j) :
      (⟨m,fun i=>X i.val⟩:CountedReport (LiteralEdgeReport d))=⟨n,fun i=>Y i.val⟩ := by
    subst n
    apply congrArg (Sigma.mk (β:=fun n=>Fin n→LiteralEdgeReport d) m)
    funext i
    exact hXY i.val i.isLt
  have hW (s : Bool) : actualVariableArmWord d s v=actualVariableArmWord d s w :=
    aux (armBareAgree_length hB s)
      (fun j=>(variablePortSymbol d s j v).2) (fun j=>(variablePortSymbol d s j w).2)
      (fun j hj=>congrArg Prod.snd (variablePortSymbol_visible_agree hB hH s j hj))
  unfold actualVariableSignedWord
  rw [hW,hW]

def panelWord (d : ℕ) (p : StarPanel d) : CountedReport (SignedLiteralEdgeReport d) :=
  if h : ∃ w,starPanel d w=p then actualVariableSignedWord d h.choose else ⟨0,Fin.elim0⟩

theorem panelWord_actual (d : ℕ) (w : RootVariableWorld) :
    panelWord d (starPanel d w)=actualVariableSignedWord d w := by
  have h : ∃ v,starPanel d v=starPanel d w := ⟨w,rfl⟩
  rw [panelWord,dite_eq_left h]
  exact variableWord_panel_congr h.choose_spec

#print axioms panelWord_actual
#print axioms armPanel_measurable
end Response.SATModel.ReverseReport
