module

public import TrueFourCycleNativeRowRemovedFactor
public import BookPrivateCavityPairCalibration
@[expose] public section

/-! A retained side assay is a singleton at an actual private child
history. Its ordinary parent is present in the graph's catalogue but
omitted in exactly this row. It is not globally disabled at repeated
physical occurrences in the private unfolding. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Eager
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
noncomputable section
variable {R : Type*} [Fintype R] {g : Graph} {os : List Offer} {B : ℕ}
local instance : DecidableEq Offer := Classical.decEq _

theorem retained_physical_singleton_omit_exact
    (hw : ∀ a∈os.toFinset,Eligible g a) (c : Call R g os B)
    (e : CutEdge g) (p : CutFace os.toFinset) (he : c.focus={e}) (hp : c.parent=some p)
    (n : ℕ) (hCap : n=0 ∨ c.history.back.length+(n-1)≤B)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    let C := physicalCatalog g os.toFinset hw
    (callMass c n t).toReal=C.omit (C.depthHit n) e p t := by
  classical
  intro C
  have hD : DisjointFocus hw c := by
    intro f f' hf hf' hne
    exact (hne ((Finset.mem_singleton.mp (he ▸ hf)).trans (Finset.mem_singleton.mp (he ▸ hf')).symm)).elim
  unfold callMass
  rw [physical_eager_probability_of_disjoint hw n c hD hCap t ht,physicalTapePass,he,hp,
    Finset.prod_singleton,tape_survival_omit C n e p t ht,
    ENNReal.toReal_ofReal (bounded_finite_omit C n e p ht)]

theorem retained_physical_singleton_omit_upper
    (hw : ∀ a∈os.toFinset,Eligible g a) (c : Call R g os B)
    (e : CutEdge g) (p : CutFace os.toFinset) (he : c.focus={e}) (hp : c.parent=some p)
    (n : ℕ) (hCap : n=0 ∨ c.history.back.length+(n-1)≤B)
    (C : Catalog (E:=CutEdge g) (T:=CutFace os.toFinset)) (hC : C=physicalCatalog g os.toFinset hw)
    (hPE : p∈C.offers e)
    (M : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ)) (hM : Tendsto C.depthMap atTop (nhds M))
    (hV : C.pairedOnUnit (extendMap M))
    (hchild : ∀ e a,a∈C.offers e→((C.offers (C.left e a)).erase a).Nonempty)
    {D α L γ : ℝ} (hD : 0<D) (hα : α<1) (hL : 0≤L)
    (hCount : ∀ e,((C.offers e).card:ℝ)≤L)
    (hWin : ∀ s∈Icc 0 (normalizedFinalTime D),‖incZ C M D s‖+‖incU C M D s‖≤α)
    (hDepth : Real.exp α/(1-α)+L*depthEnvelope L n/benchmark D 1≤γ)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    (callMass c n t).toReal≤γ*benchmark D t := by
  subst C
  let C := physicalCatalog g os.toFinset hw
  rw [retained_physical_singleton_omit_exact hw c e p he hp n hCap ht]
  have hInf := (cavity_omit_uniform_upper C M hM hV hchild hD hα hWin e p hPE ht).1
  have hErr := (abs_le.mp (finite_omit_error C M hM hV hL hCount n e p ht)).2
  have hq := benchmark_pos hD.le ht.1
  have hq1 := benchmark_pos hD.le (by norm_num : (0:ℝ)≤1)
  have hErrFloor : L*depthEnvelope L n≤L*depthEnvelope L n/benchmark D 1*benchmark D t := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hq1).mpr
    exact mul_le_mul_of_nonneg_left (benchmark_decreasing_to_final hD.le ht)
      (by unfold depthEnvelope; positivity)
  have hm := mul_le_mul_of_nonneg_right hDepth hq.le
  rw [add_mul] at hm
  linarith

end
end JSP960.TrueFourCycle

