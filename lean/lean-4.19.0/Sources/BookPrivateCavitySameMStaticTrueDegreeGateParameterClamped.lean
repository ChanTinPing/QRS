module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterForce
public import BookPrivateCavitySameMStaticTrueDegreeGateParameterUniqueness
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set Finset
noncomputable section

theorem DegreeGateParameterJet.comp_time_joint (F : ℝ→DegreeGateParameterJet) (g : ℝ→ℝ)
    (hF : JointContinuous F) (hg : Continuous g) :
    JointContinuous (fun s=>F (g s)) := by
  have H : Continuous (fun p : ℝ×ℝ=>(p.1,g p.2)) :=
    continuous_fst.prodMk (hg.comp continuous_snd)
  exact ⟨hF.1.comp H,hF.2.1.comp H,hF.2.2.1.comp H,hF.2.2.2.comp H⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

namespace JSP960.BookPrivateCavity
open Set Finset Filter JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped ENNReal Classical Topology
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

def degreeGateParameterClampedHit (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (h S s : ℝ) (e : E) (q : T) : DegreeGateParameterJet :=
  degreeGateParameterLimitAt M e q (degreeGateTime h (degreeGateWindowClamp S s))

def Catalog.degreeGateParameterClampedLog (C : Catalog (E:=E) (T:=T))
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T)) (h S s : ℝ)
    (e : E) : DegreeGateParameterJet :=
  C.degreeGateParameterNormalLog M h (degreeGateWindowClamp S s) e

omit [DecidableEq T] [Fintype E] [Fintype T] in
theorem degree_gate_parameter_clamped_hit_joint (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (h S : ℝ) (e : E) (q : T) :
    DegreeGateParameterJet.JointContinuous (fun s=>degreeGateParameterClampedHit M h S s e q) := by
  apply DegreeGateParameterJet.comp_time_joint
  · exact degree_gate_parameter_limit_joint M e q
  · unfold degreeGateTime degreeGateWindowClamp; fun_prop

theorem degree_gate_parameter_clamped_hit_lt_one (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (h S : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h) :
    ∀ s e q a,(degreeGateParameterClampedHit M h S s e q).v a<1 := by
  intro s e q a
  let u := degreeGateWindowClamp S s
  have hu : u∈Icc (0:ℝ) S := ⟨le_min hS (le_max_left _ _),min_le_left _ _⟩
  have ht := degree_gate_normal_time_in_closed_early h S u hh hCut hu
  have H := degree_gate_parameter_normal_strict_hit C τ M hM h u ⟨ht.1,ht.2⟩ e q
    (clipTime a) (clipTime a).2
  unfold degreeGateParameterClampedHit degreeGateParameterLimitAt
  change M (clipTime a,clipTime (degreeGateTime h u)) (e,q) 0<1
  have hc : clipTime (clipTime a)=clipTime a := clipTime_of_mem (clipTime a).2
  unfold degreeGateParameterLimitAt at H
  dsimp only at H
  rwa [hc] at H

theorem degree_gate_parameter_clamped_log_joint (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (h S : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h) (e : E) :
    DegreeGateParameterJet.JointContinuous (fun s=>C.degreeGateParameterClampedLog M h S s e) := by
  apply DegreeGateParameterJet.affineSum_joint _ _
  · unfold degreeGateWindowClamp; fun_prop
  · intro q _
    apply DegreeGateParameterJet.logOneSub_joint
      (fun s=>degreeGateParameterClampedHit M h S s e q) (degree_gate_parameter_clamped_hit_joint M h S e q)
    exact fun a t=>(degree_gate_parameter_clamped_hit_lt_one C τ M hM h S hh hS hCut t e q a).ne

end
end JSP960.BookPrivateCavity
