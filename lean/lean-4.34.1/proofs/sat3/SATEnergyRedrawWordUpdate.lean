module

public import SATEnergyRedrawUpdate
public import SATEnergyRedrawWords
@[expose] public section

/-! Public row and clause samplers, including repeated records. The
punctured slot contributes exactly one factor, hence its report can be
integrated as a dummy coordinate at any degree. -/
noncomputable section
open scoped Classical
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.ReverseReport
variable {X X' K A : Type} [Fintype A] [Fintype K] [Fintype X] [Fintype X']

def fromWords (μ : Probe.Law X) (w : X → K → A) (p : Probe.Law A)
    (i : K) (f : UnitTest A) (x : K → SimplexRow A) :=
  f.project μ (fun z => w z i)
    (fun z => ∏ k, if k=i then (1:ℝ) else (x k).val (w z k) / p.w (w z k))

theorem fromWords_eq (μ : Probe.Law X) (ν : Probe.Law X') (w : X → K → A) (w' : X' → K → A)
    (he : ∀ g : (K → A) → ℝ, avg μ (fun z => g (w z)) = avg ν (fun z => g (w' z)))
    (p : Probe.Law A) (i : K) (f : UnitTest A) (x : K → SimplexRow A) :
    fromWords μ w p i f x = fromWords ν w' p i f x := by
  let h := fun a : K → A => ∏ k, if k=i then (1:ℝ) else (x k).val (a k) / p.w (a k)
  have he' (a : A) := he (fun z => h z * (atom (z i)).w a)
  change f.project μ (fun z => (w z) i) (fun z => h (w z)) =
    f.project ν (fun z => (w' z) i) (fun z => h (w' z))
  rw [UnitTest.project, UnitTest.project,he h]
  simp_rw [he']

end Response.SATModel.ReverseReport

namespace Response.SATModel.EnergyBridge.WindowTrace.Frame
open CensusReturn ReverseReport
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
variable {Y : Type} [Fintype Y] (s : Frame Y)

theorem cavityProject_eq (o : s.Site) (i : Fin (s.n o)) (f : UnitTest s.colours)
    (x : s.ReportsAt o) :
    s.cavityProject ⟨o,i⟩ f o x =
      fromWords (Probe.uniform s.Fresh) (fun z k => s.letter o k z) (newSample s).garden.p i f x := by
  unfold cavityProject fromWords
  apply congrArg (f.project _ (s.letter o i))
  funext z
  refine prod_congr rfl fun k _ => ?_
  have he : (s.addr ⟨o,k⟩ = s.addr ⟨o,i⟩) ↔ k=i := by simp
  simp only [he]

theorem update_at_clause (v : ReportLaw s.colours) (f : UnitTest s.colours)
    (j : Fin s.u) (i : Fin 3) :
    s.localUpdate v f ⟨.inl j,i⟩ =
      ∫ x, fromWords (Probe.uniform (Fin s.u)) s.clauseWord (newSample s).garden.p i f x
        ∂Measure.pi (fun _ => (v true : Measure (SimplexRow s.colours))) := by
  unfold localUpdate
  apply integral_congr_ae
  filter_upwards with x
  exact (s.cavityProject_eq (.inl j) i f x).trans (fromWords_eq
    (Probe.uniform s.Fresh) (Probe.uniform (Fin s.u))
    (fun z k => s.letter (.inl j) k z) s.clauseWord (s.letter_left_avg j)
    (newSample s).garden.p i f x)

theorem update_at_variable (v : ReportLaw s.colours) (f : UnitTest s.colours)
    (j : s.V) (i : Fin (s.deg j)) :
    s.localUpdate v f ⟨.inr j,i⟩ =
      ∫ x, fromWords (Probe.uniform (RowOf s.deg s.r j)) (s.typedWord j) (newSample s).garden.p i f x
        ∂Measure.pi (fun _ => (v false : Measure (SimplexRow s.colours))) := by
  unfold localUpdate
  apply integral_congr_ae
  filter_upwards with x
  exact (s.cavityProject_eq (.inr j) i f x).trans (fromWords_eq
    (Probe.uniform s.Fresh) (Probe.uniform (RowOf s.deg s.r j))
    (fun z k => s.letter (.inr j) k z) (s.typedWord j) (s.letter_right_avg j)
    (newSample s).garden.p i f x)

#print axioms update_at_clause
#print axioms update_at_variable
end Response.SATModel.EnergyBridge.WindowTrace.Frame
