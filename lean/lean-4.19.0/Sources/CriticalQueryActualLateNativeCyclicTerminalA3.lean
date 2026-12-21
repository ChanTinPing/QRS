module

public import CriticalQueryActualLateNativeCyclicPerronPacket
public import CriticalQueryTrueResidualSimplePathsNativeHost
public import CriticalQueryPhysicalHostCodegree
public import CriticalQueryTrueResidualForestNativeRingThreeCap
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Filter Finset JSP960.TerminalDegreeAdaptive JSP960.TerminalDegreeAdaptive.ManySpines
open JSP960.BookJointSurvival.Timeline JSP960.RemovalTerminalLaw JSP960.RemovalProcess
open JSP960.BookPrivateCavity.SameM
open scoped Topology Classical
noncomputable section

theorem native_terminal_cyclic_degree_and_atom_three
    {n : ℕ} (hn : 0<n) (z : OriginalRank n)
    (hD : terminalHostDegreeBad n z=false) (hRad : terminalHostDegreeRadius n≤1/4)
    (hP3 : terminalHostP3Bad n 1 z=false) :
    let G := terminalSampleHost n z
    let R := Real.sqrt (n:ℝ)
    (∀ x,degreeReal G x≤2*R) ∧
    (∀ x y,forestKernelIterate univ (forestAdjMatrix G) (forestPointAtom y) 3 x≤6*R) := by
  classical
  intro G R
  let b := nativeDegreeScale n
  have hn0 : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hR : 0<R := Real.sqrt_pos.mpr hn0
  have hb : 0≤b := Real.sqrt_nonneg _
  have hbR : b≤R := Real.sqrt_le_sqrt (by linarith)
  have hR2 : R^2=(n:ℝ) := Real.sq_sqrt hn0.le
  have hD' (x : Fin n) : degreeReal G x≤2*R := by
    have hx : ¬ terminalHostDegreeRadius n*b < |degreeReal G x-b| := by
      intro h
      have he : terminalHostDegreeBad n z=true := (t4ClassicalBit_iff _).mpr ⟨x,h⟩
      simp [hD] at he
    have h := (abs_le.mp (not_lt.mp hx)).2
    nlinarith only [h,hbR,mul_le_mul_of_nonneg_right hRad hb,hR.le]
  have hp3 : nativeP3Nominal n≤R := by
    unfold nativeP3Nominal
    apply (div_le_iff₀ hn0).mpr
    calc
      b^3 ≤ R^3 := pow_le_pow_left₀ hb hbR 3
      _ = R*(n:ℝ) := by rw [pow_succ _ 2,hR2,mul_comm]
  have hTF : NoTriangle G := physical_terminal_sampleHost_isTriangleFree n z
  refine ⟨hD',?_⟩
  intro x y
  rw [forest_adj_kernel_pow_three_eq]
  by_cases h : y=x
  · subst y
    rw [residualThreeWalks_self_zero _ hTF]
    positivity
  · have hSimple := (terminal_host_p3_extract n 1 z hP3 y x h).2
    have hThree := residualThreeWalks_simple_bound G hTF y x
    norm_num at hSimple
    split at hThree
    · linarith only [hThree,hSimple,hD' x,hD' y,hp3]
    · linarith only [hThree,hSimple,hp3,hR.le]

theorem native_terminal_cyclic_hole_atom_three
    {n : ℕ} (hn : 0<n) (z : OriginalRank n)
    (hD : terminalHostDegreeBad n z=false) (hRad : terminalHostDegreeRadius n≤1/4)
    (hP3 : terminalHostP3Bad n 1 z=false) (H : Finset (Fin n)) :
    let G := terminalSampleHost n z
    let A := fun (x y : H)=>forestAdjMatrix G x y
    ∀ x y : H,forestKernelIterate univ A (forestPointAtom y) 3 x≤6*Real.sqrt (n:ℝ) := by
  intro G A x y
  have h := (native_terminal_cyclic_degree_and_atom_three hn z hD hRad hP3).2
  exact (forest_atomic_power_restrict_mono H univ (subset_univ _) (forestAdjMatrix G)
    (fun a b=>by unfold forestAdjMatrix; split <;> positivity) y 3 x).trans (h x y)

#print axioms native_terminal_cyclic_hole_atom_three
end
end JSP960.CriticalQuery.FixedSample

