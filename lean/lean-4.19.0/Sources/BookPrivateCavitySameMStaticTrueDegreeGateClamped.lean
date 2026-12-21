module

public import BookPrivateCavitySameMStaticTrueDegreeGateIncidence
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter intervalIntegral
open JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped ENNReal BigOperators Topology Classical
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

def degreeGateWindowClamp (S s : ℝ) : ℝ := min S (max 0 s)

theorem degree_gate_windowClamp_eq {S s : ℝ} (hs : s∈Icc 0 S) :
    degreeGateWindowClamp S s=s := by simp [degreeGateWindowClamp,max_eq_right hs.1,min_eq_right hs.2]

theorem degree_gate_normal_time_in_closed_early (h S s : ℝ) (hh : 0<h)
    (hCut : S<degreeGateNormHorizon h) (hs : s∈Icc 0 S) :
    degreeGateTime h s∈Set.Ico (0:ℝ) 1 := by
  rcases hs.1.eq_or_lt with h0|hp
  · rw [←h0,degree_gate_normal_time_zero]
    simp
  · have H := degree_gate_normal_time_interval h s hh ⟨hp,hs.2.trans_lt hCut⟩
    exact ⟨H.1.le,H.2⟩

def Catalog.degreeGateCavityZ (C : Catalog (E := E) (T := T))
    (M : C(ClockWindow,(E×T)→ℝ)) (h S s : ℝ) : E→ℝ :=
  fun e=>C.degreeGateNormalLog M h e (degreeGateWindowClamp S s)

def Catalog.degreeGateCavityU (C : Catalog (E := E) (T := T))
    (M : C(ClockWindow,(E×T)→ℝ)) (h S s : ℝ) : C.GateMark→ℝ :=
  fun i=>degreeGateNormalHit M h i.1.1 i.1.2 (degreeGateWindowClamp S s)

omit [DecidableEq T] [Fintype E] [Fintype T] in
theorem degree_gate_continuous_normal_hit (M : C(ClockWindow,(E×T)→ℝ)) (h : ℝ) (e : E) (q : T) :
    Continuous (degreeGateNormalHit M h e q) := by
  unfold degreeGateNormalHit
  exact (continuous_extendMap M e q).comp (by unfold degreeGateTime; fun_prop)

theorem degree_gate_continuous_clamped (C : Catalog (E := E) (T := T))
    (τ : T) (a : ℝ≥0∞) [Fact (a≤1)]
    (M : C(ClockWindow,(E×T)→ℝ)) (hM : Tendsto (C.degreeGateDepthMap τ a) atTop (𝓝 M))
    (h S : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h) :
    Continuous (C.degreeGateCavityU M h S) ∧ Continuous (C.degreeGateCavityZ M h S) := by
  have hCl : Continuous (degreeGateWindowClamp S) := by unfold degreeGateWindowClamp; fun_prop
  have hR (s : ℝ) : degreeGateWindowClamp S s∈Icc 0 S :=
    ⟨le_min hS (le_max_left _ _),min_le_left _ _⟩
  have hHit (e : E) (q : T) : Continuous (fun s=>degreeGateNormalHit M h e q (degreeGateWindowClamp S s)) :=
    (degree_gate_continuous_normal_hit M h e q).comp hCl
  have hI (e : E) (q : T) (s : ℝ) : degreeGateNormalHit M h e q (degreeGateWindowClamp S s)<1 := by
    have ht := degree_gate_normal_time_in_closed_early h S _ hh hCut (hR s)
    exact (degree_gate_limit_hit_bounds C τ a M hM e q ⟨_,ht.1,ht.2.le⟩).2.trans_lt ht.2
  constructor
  · exact continuous_pi (fun i=>hHit i.1.1 i.1.2)
  · apply continuous_pi
    intro e
    change Continuous (fun s=>degreeGateWindowClamp S s+
      Real.log (∏ q∈C.offers e,(1-degreeGateNormalHit M h e q (degreeGateWindowClamp S s))))
    apply hCl.add
    have hCont : Continuous (fun s=>∏ q∈C.offers e,(1-degreeGateNormalHit M h e q (degreeGateWindowClamp S s))) :=
      continuous_finset_prod _ (fun q _=>continuous_const.sub (hHit e q))
    exact hCont.log (fun s=> (Finset.prod_pos (fun q _=>sub_pos.mpr (hI e q s))).ne')

end
end JSP960.BookPrivateCavity
