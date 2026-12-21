module

public import CriticalQueryActualLateNativePhysicalHoleRows
public import CriticalQueryActualLateNativeHolePerronNumerics
public import CriticalQueryActualLateNativeStoppedHolePerron
@[expose] public section

/-! Actual-terminal specialization of the existing deterministic
near-flat Perron theorem. Variance remains a separate production gate. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization FIFO JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

def NativePhysicalHoleMode {n : ℕ} (G : SimpleGraph (Fin n)) (H : Finset (Fin n))
    (L d v lam : ℝ) (ψ : H→ℝ) : Prop :=
  let A := fun (x y : H)=>forestAdjMatrix G x y
  d≤lam ∧ lam≤d*(1+2*v) ∧
  (∀ x,1/2≤ψ x ∧ ψ x≤2) ∧
  (∀ x,(∑ y,A x y*ψ y)=lam*ψ x) ∧
  (∀ x y,forestPerronTransition A lam ψ x y≤4/lam) ∧
  (∀ f : H→ℝ,(∑ x,forestPerronMass ψ x*
    (forestKernelApply univ (fun a b=>forestPerronTransition A lam ψ a b-forestPerronMass ψ b)
      f x)^2)≤
    (34*(2*L/lam)^2)*(∑ x,forestPerronMass ψ x*(f x)^2))

set_option maxHeartbeats 2200000 in
theorem native_terminal_closed_hole_has_perron_mode (a M : ℝ) (ha : a<1) (hM : 0≤M) :
    ∀ᶠ n : ℕ in atTop, ∀ z : OriginalRank n, ∀ P : Finset (Fin n),
    let R := √(n:ℝ)
    let L := √(nativeFIFOSpectralScale n)
    let G := terminalSampleHost n z
    let H := residualClosedHole G univ P
    let d := forestActualMeanDegree H G
    nativeFIFOHostBad n (nativeFIFOCap n ((1-a)/4)) z=false → (P.card:ℝ)≤R^a →
    ∀ v : ℝ, 0≤v → v≤M*R^(2*(a-1)) →
    (∑ x∈H,(forestHostDegree H (forestAdjMatrix G) x-d)^2)≤(H.card:ℝ)*d^2*v →
    ∃ lam : ℝ, ∃ ψ : H→ℝ, NativePhysicalHoleMode G H L d v lam ψ := by
  obtain ⟨j,hj⟩ := native_hole_perron_spectral_cut
  let ρ : ℝ := 1/(100*((j:ℝ)+1))
  have hPower (v : ℝ) (hv : 0≤v) (hvU : v≤ρ) :=
    native_late_perron_power_budgets j v hv hvU
  have hρ : 0<ρ := (hPower 0 le_rfl (by positivity)).1
  have hρU : ρ≤1 := (hPower 0 le_rfl hρ.le).2.1
  have ev := (native_sqrt_negative_power_tendsto (2*(a-1)) (by linarith)).eventually
    (eventually_le_nhds (show (0:ℝ)<ρ/(M+1) by positivity))
  filter_upwards [hj,native_physical_closed_hole_rows a ρ ha hρ hρU,ev,
    eventually_ge_atTop (1:ℕ)] with n hS hR hV hn
  intro z P
  dsimp only
  intro hGate hP v hv hvU hVar
  let R := √(n:ℝ)
  let L := √(nativeFIFOSpectralScale n)
  let G := terminalSampleHost n z
  let H := residualClosedHole G univ P
  let d := forestActualMeanDegree H G
  let D := FixedRawHostWindow.mean G
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hR0 : 0<R := Real.sqrt_pos.mpr hn0
  obtain ⟨hN,hd,hRows⟩ := hR z P hGate hP
  have hh : H.card≤n := by
    have hh := card_le_card (subset_univ H)
    rwa [card_univ,Fintype.card_fin] at hh
  have hvsmall : v≤ρ := by
    have hMax := (le_div_iff₀ (show 0<M+1 by positivity)).mp hV
    have hp := Real.rpow_nonneg hR0.le (2*(a-1))
    change v≤M*R^(2*(a-1)) at hvU
    change R^(2*(a-1))*(M+1)≤ρ at hMax
    nlinarith only [hvU,hMax,hp]
  obtain ⟨_,_,hLo,hHi⟩ := hPower v hv hvsmall
  obtain ⟨hLd,hK⟩ := hS d H.card hd hh
  have hSpec := native_fifo_spectral_gate_extract z (native_fifo_host_gate_extract z hGate).2.1
  have hNorm : ∀ f : Fin n→ℝ,(∑ x∈(univ : Finset (Fin n)),(forestKernelApply univ
      (fun x y=>forestAdjMatrix G x y-D/(n:ℝ)) f x)^2)≤
    L^2*(∑ x∈(univ : Finset (Fin n)),(f x)^2) := by
    intro f
    have hu : ((univ : Finset (Fin n)).card:ℝ)=n := by simp
    have hm : D=forestActualMeanDegree (univ : Finset (Fin n)) G := rfl
    have he : L^2=nativeFIFOSpectralScale n := Real.sq_sqrt (nativeFIFOSpectralScale_nonneg n)
    have h := hSpec f
    rw [hu] at h
    rw [hm,he]
    exact h
  have hH0 : 0<(H.card:ℝ) := by change (n:ℝ)/2≤(H.card:ℝ) at hN; linarith only [hn0,hN]
  have hd0 : 0<d := (by positivity : 0<R/4).trans_le hd
  exact forest_hole_positive_perron H univ (forestAdjMatrix G) (D/(n:ℝ)) d L ρ v j
    (subset_univ H) hd0 hH0 (Real.sqrt_nonneg _) hLd hρ.le hρU hv
    (fun x y=>by
      classical
      unfold forestAdjMatrix
      split_ifs <;> norm_num)
    (fun x y=>by
      classical
      unfold forestAdjMatrix
      split_ifs <;> norm_num)
    (forest_adj_matrix_symm G) (forest_actual_mean_degree_eq H G hH0) hRows hNorm hVar hK hLo hHi

#print axioms native_terminal_closed_hole_has_perron_mode
end
end JSP960.CriticalQuery.FixedSample
