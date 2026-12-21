module

public import ERResidualRate
public import ERReportOpen
@[expose] public section

/-! Identify the predictor on the raw empirical channel with a
finite independent draw of real addresses. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩
open Response.ER.Pins

variable {I S L W U V J : Type} {rev : A → A} {h t : ℕ}
  [Fintype I] [Fintype S] [Fintype W] [Fintype U] [Fintype V] [Fintype J] [DecidableEq J]
  [Nonempty A] [Nonempty I] [Nonempty S]
  (M : SingleWindowData rev I S L W U V h)
  (p : Probe.Law A) (sym : ∀ a, p.w (rev a) = p.w a)
  {root : J} (fresh : Probe.Law (J → A)) (e : Fin t ≃ OtherPorts root)

def beliefVector (q : Probe.Law W) (x : I) : Posterior A :=
  ⟨(M.empirical q x).w,(M.empirical q x).nonneg,(M.empirical q x).total⟩

def independentTest (root : J) (F : (A → ℝ) →ᵇ ℝ) (q : Probe.Law W) :=
  avg (Probe.iid (uniform I) (OtherPorts root)) (fun x =>
    massTest (factoryRaw p rev fresh root) F (fun b => beliefVector M q (x b)))

include sym in
omit [Fintype S] [Nonempty S] [Nonempty A] in
theorem predict_read (test : UnitTest A) (F : (A → ℝ) →ᵇ ℝ)
    (hF : ∀ x, F x = test.val x) (v : Probe.Law W) :
    (openPacket rev fresh e).predict (fun w => w root) test p.w (fun a => (M.empirical v a).w) =
      independentTest M p fresh root F v := by
  let eq : (Fin t → I) ≃ (OtherPorts root → I) := e.arrowCongr (Equiv.refl I)
  have same (x : Fin t → I) :
      (Probe.iid (uniform I) (OtherPorts root)).w (eq x) = (uniform (Fin t → I)).w x := by
    unfold Probe.iid Probe.uniform
    dsimp only
    rw [← e.prod_comp]
    simp
  unfold Packet.predict independentTest avg
  refine Fintype.sum_equiv eq _ _ (fun x => ?_)
  rw [same]
  apply congrArg (fun y : ℝ => (uniform (Fin t → I)).w x * y)
  exact openPacket_project p rev sym fresh e (beliefVector M v) test F hF x

#print axioms predict_read
end Response.ERLower.Macro
