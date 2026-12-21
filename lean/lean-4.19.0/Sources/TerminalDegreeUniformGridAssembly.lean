module

public import TerminalDegreeGridEventTransfer
public import TerminalDegreeCensoredIndicators
@[expose] public section

/-! A usable finite wrapper for the uniform terminal degree gate.
The only allowed comparison with a discrete clock mesh is the single
global rank error. It is not charged separately to each processed seed,
historical transcript, or anchor. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
noncomputable section
variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

def degreeRatioBad (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (q δ : ℝ) : Prop :=
  ∃ u : V,
    ((degreeSite H u).card:ℝ)≤(1-3*δ)*q*(degreeSite G u).card ∨
    (1+3*δ)*q*(degreeSite G u).card≤(degreeSite H u).card

omit [DecidableEq V] in
theorem terminal_uniform_degree_rank_gate_from_mesh
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (m R : ℕ) (q δ : ℝ)
    (T : (E→Fin (m+1))→SimpleGraph V) (S : GridRank E→SimpleGraph V)
    [∀ x,DecidableRel (T x).Adj] [∀ e,DecidableRel (S e).Adj]
    (hRank : ∀ x e,gridChamber e x→T x=S e)
    (hMesh : probability (gridLaw (E:=E) m) (fun x=>degreeRatioBad G (T x) q δ)≤
      (Fintype.card V:ℝ)*4*Real.exp (-(R:ℝ)*q*δ^2/16)) :
    probability (uniformFinite (GridRank E)) (fun e=>degreeRatioBad G (S e) q δ)≤
      (Fintype.card V:ℝ)*4*Real.exp (-(R:ℝ)*q*δ^2/16)+(Fintype.card E:ℝ)^2/(m+1:ℝ) := by
  have hEq (x) (e) (he : gridChamber e x) :
      degreeRatioBad G (T x) q δ ↔ degreeRatioBad G (S e) q δ := by
    have hh := hRank x e he
    unfold degreeRatioBad
    apply exists_congr
    intro u
    have hcount : (degreeSite (T x) u).card=(degreeSite (S e) u).card := by
      congr 1
      unfold degreeSite hostHits
      ext y
      simp [hh]
    rw [hcount]
  have h := grid_event_to_uniform_rank m _ _ hEq
  have hL := (abs_le.mp h).1
  linarith

theorem terminal_uniform_degree_mesh_from_trials {B C : Type*}
    [Fintype B] [DecidableEq B] [Fintype C]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (m R : ℕ) (q δ : ℝ) (hq : 0≤q) (hδ : 0≤δ) (hδ3 : δ≤1/3)
    (T : (E→Fin (m+1))→SimpleGraph V) [∀ x,DecidableRel (T x).Adj]
    (hu : ∀ u,(degreeSite G u).Nonempty)
    (hSub : ∀ x,0<(gridLaw m).mass x→T x≤G)
    (F : V→FiniteLaw C) (k : V→List B→FiniteLaw B)
    (L U : V→List B→B→Bool)
    (truth : V→C→(E→Fin (m+1))×Path V R)
    (record : V→C→Path B R)
    (hSeed : ∀ u,mapLaw (F u) (truth u)=
       terminalSeedWitnessLaw (gridLaw m) (uniformRootLaw (degreeSite G u) (hu u)) R)
    (hRead : ∀ u,mapLaw (F u) (record u)=pathLaw (k u) [] R)
    (hLower : ∀ u a,(1-δ)*q≤probability (k u a) (fun z=>L u a z=true))
    (hUpper : ∀ u a,probability (k u a) (fun z=>U u a z=true)≤(1+δ)*q)
    (hBracket : ∀ u z,0<(F u).mass z →
      degreeTrialCount (L u) R [] (record u z)≤
        terminalTruthTrialCount (fun y v=>decide ((T y).Adj u v)) R (truth u z) ∧
      terminalTruthTrialCount (fun y v=>decide ((T y).Adj u v)) R (truth u z)≤
        degreeTrialCount (U u) R [] (record u z)) :
    probability (gridLaw (E:=E) m) (fun x=>degreeRatioBad G (T x) q δ) ≤
      (Fintype.card V:ℝ)*4*Real.exp (-(R:ℝ)*q*δ^2/16) := by
  classical
  apply terminal_degree_uniform_ratio_gate (gridLaw m) G T hu hSub R q δ
  intro u
  exact terminal_degree_double_chernoff_from_censored_joint (gridLaw m)
    (uniformRootLaw (degreeSite G u) (hu u)) (F u) (k u) (L u) (U u)
    (fun y v=>decide ((T y).Adj u v)) R q δ hq hδ hδ3
    (truth u) (record u) (hSeed u) (hRead u) (hLower u) (hUpper u) (hBracket u)

#print axioms terminal_uniform_degree_rank_gate_from_mesh
#print axioms terminal_uniform_degree_mesh_from_trials
end
end JSP960.TerminalDegreeAdaptive
