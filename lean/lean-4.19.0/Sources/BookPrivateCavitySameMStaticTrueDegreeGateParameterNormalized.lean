module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterNativeLimit
public import BookPrivateCavitySameMStaticTrueDegreeGateParameterLog
public import BookPrivateCavitySameMStaticTrueDegreeGateParameterEndpoint
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped ENNReal Classical BigOperators Topology
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

def Catalog.degreeGateParameterNormalLog (C : Catalog (E:=E) (T:=T))
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T)) (h s : ℝ) (e : E) :
    DegreeGateParameterJet :=
  DegreeGateParameterJet.affineSum s (C.offers e)
    (fun q=>(degreeGateParameterLimitAt M e q (degreeGateTime h s)).logOneSub)

theorem degree_gate_parameter_normal_strict_hit (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (h s : ℝ) (ht : degreeGateTime h s∈Ico (0:ℝ) 1) (e : E) (q : T)
    (a : ℝ) (ha : a∈Icc (0:ℝ) 1) :
    (degreeGateParameterLimitAt M e q (degreeGateTime h s)).v a<1 := by
  have hA : ENNReal.ofReal a≤1 := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal ha.2
  letI : Fact (ENNReal.ofReal a≤1) := ⟨hA⟩
  obtain ⟨K,hK⟩ := degree_gate_depth_map_limit C τ (.ofReal a) (B:=Fintype.card T)
    (by positivity) (fun _=>by exact_mod_cast Finset.card_le_univ _)
  have hW : degreeGateTime h s∈Icc (0:ℝ) 1 := ⟨ht.1,ht.2.le⟩
  rw [degree_gate_parameter_normal_hit_value C τ M hM a ha K hK e q h s hW]
  unfold degreeGateNormalHit
  exact (degree_gate_limit_hit_bounds C τ (.ofReal a) K hK e q ⟨degreeGateTime h s,hW⟩).2.trans_lt ht.2

theorem degree_gate_parameter_normal_log_wellFormed (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (h s : ℝ) (ht : degreeGateTime h s∈Ico (0:ℝ) 1) (e : E) :
    (C.degreeGateParameterNormalLog M h s e).WellFormed (Ioo (0:ℝ) 1) := by
  apply DegreeGateParameterJet.affineSum_wellFormed
  intro q _
  apply DegreeGateParameterJet.logOneSub_wellFormed
  · exact degree_gate_parameter_limit_wellFormed C τ M hM e q _ ⟨ht.1,ht.2.le⟩
  · exact fun a ha=>degree_gate_parameter_normal_strict_hit C τ M hM h s ht e q a (Ioo_subset_Icc_self ha)

theorem degree_gate_parameter_normal_log_value (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (a : ℝ) (ha : a∈Icc (0:ℝ) 1) [Fact (ENNReal.ofReal a≤1)]
    (K : C(ClockWindow,(E×T)→ℝ)) (hK : Tendsto (C.degreeGateDepthMap τ (.ofReal a)) atTop (𝓝 K))
    (e : E) (h s : ℝ) (ht : degreeGateTime h s∈Ico (0:ℝ) 1) :
    (C.degreeGateParameterNormalLog M h s e).v a=C.degreeGateNormalLog K h e s := by
  unfold Catalog.degreeGateParameterNormalLog
  rw [degree_gate_parameter_log_normalized]
  · unfold Catalog.degreeGateNormalLog degreeGateRegularLog degreeGateRegularProduct
    congr 2
    apply Finset.prod_congr rfl
    intro q _
    dsimp only
    rw [degree_gate_parameter_normal_hit_value C τ M hM a ha K hK e q h s ⟨ht.1,ht.2.le⟩]
  · exact fun q _=>degree_gate_parameter_normal_strict_hit C τ M hM h s ht e q a ha

end
end JSP960.BookPrivateCavity
