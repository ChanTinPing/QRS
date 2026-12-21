module

public import TrueFourCycleEffectiveRelativeCoreClamp
public import TrueFourCycleEffectiveRelativeCorePhaseDrift
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Filter JSP960.BookPrivateCavity
open scoped Classical Topology BigOperators Interval
noncomputable section
variable {E T : Type*} [DecidableEq T]

omit [DecidableEq T] in
theorem effective_core_survive_continuous (C : Catalog (E:=E) (T:=T)) (J : E→T→ℝ→ℝ)
    (hJ : ∀ e a,Continuous (J e a)) (e : E) : Continuous (C.survive J e) := by
  unfold Catalog.survive
  exact continuous_finset_prod _ (fun a _=>continuous_const.sub (hJ e a))

theorem effective_core_clamped_ratios_continuous [Fintype E] [Fintype T]
    (C D : Catalog (E:=E) (T:=T)) (J J' : E→T→ℝ→ℝ)
    (hJ : ∀ e a,Continuous (J e a)) (hJ' : ∀ e a,Continuous (J' e a))
    {h S : ℝ} (hS : 0≤S)
    (hM : ∀ s∈Icc 0 S, ∀ e, C.survive J e (effectiveLinkPhysicalTime h s)≠0)
    (hO : ∀ s∈Icc 0 S, ∀ e a, C.omit J e a (effectiveLinkPhysicalTime h s)≠0) :
    let t := fun s=>effectiveLinkPhysicalTime h (degreeGateWindowClamp S s)
    let z := fun s e=>effectiveCoreRootRatio C D J J' e (t s)
    let Z := fun s (a : E×T)=>effectiveCoreOmittedRatio C D J J' a.1 a.2 (t s)
    Continuous z ∧ Continuous Z ∧ Continuous (fun s=>‖Z s-fun a=>z s a.1‖) := by
  intro t z Z
  have ht : Continuous t := by
    apply effective_core_clamp_continuous hS
    apply Continuous.continuousOn
    unfold effectiveLinkPhysicalTime
    fun_prop
  have hz : Continuous z := continuous_pi (fun e=>by
    change Continuous (fun s=>D.survive J' e (t s)/C.survive J e (t s)-1)
    apply Continuous.sub _ continuous_const
    exact ((effective_core_survive_continuous D J' hJ' e).comp ht).div
      ((effective_core_survive_continuous C J hJ e).comp ht)
      (fun s=>hM _ (effective_core_window_clamp_mem hS s) e))
  have hZ : Continuous Z := continuous_pi (fun a=>by
    change Continuous (fun s=>D.omit J' a.1 a.2 (t s)/C.omit J a.1 a.2 (t s)-1)
    apply Continuous.sub _ continuous_const
    exact ((continuous_omit D J' hJ' a.1 a.2).comp ht).div
      ((continuous_omit C J hJ a.1 a.2).comp ht)
      (fun s=>hO _ (effective_core_window_clamp_mem hS s) a.1 a.2))
  refine ⟨hz,hZ,?_⟩
  exact (hZ.sub (continuous_pi (fun (a : E×T)=>continuous_pi_iff.mp hz a.1))).norm

theorem effective_core_clamped_initial [Fintype E] [Fintype T]
    (C D : Catalog (E:=E) (T:=T)) (J J' : E→T→ℝ→ℝ) (hc : C.pairedOnUnit J) (hd : D.pairedOnUnit J')
    {h S : ℝ} (hS : 0≤S) :
    let t := fun s=>effectiveLinkPhysicalTime h (degreeGateWindowClamp S s)
    let z := fun s e=>effectiveCoreRootRatio C D J J' e (t s)
    let Z := fun s (a : E×T)=>effectiveCoreOmittedRatio C D J J' a.1 a.2 (t s)
    z 0=0 ∧ ‖Z 0-fun a=>z 0 a.1‖=0 := by
  intro t z Z
  have ht : t 0=0 := by
    unfold t
    rw [effective_core_window_clamp_eq (show (0:ℝ)∈Icc 0 S from ⟨le_rfl,hS⟩)]
    simp [effectiveLinkPhysicalTime]
  have hJ (e : E) (a : T) : J e a 0=0 := by rw [hc e a 0 (by norm_num)]; simp
  have hJ' (e : E) (a : T) : J' e a 0=0 := by rw [hd e a 0 (by norm_num)]; simp
  have hz : z 0=0 := by
    funext e
    unfold z
    rw [ht]
    simp [effectiveCoreRootRatio,Catalog.survive,hJ,hJ']
  have hZ : Z 0=0 := by
    funext a
    unfold Z
    rw [ht]
    simp [effectiveCoreOmittedRatio,Catalog.omit,hJ,hJ']
  rw [hz,hZ]
  change (0:E→ℝ)=0 ∧ ‖(0:E×T→ℝ)-0‖=0
  exact ⟨rfl,by simp⟩

#print axioms effective_core_clamped_ratios_continuous
#print axioms effective_core_clamped_initial
end
end JSP960.TrueFourCycle
