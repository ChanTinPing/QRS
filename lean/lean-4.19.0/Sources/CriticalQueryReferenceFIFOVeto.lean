module

public import CriticalQueryReferenceVetoPrefixTV
public import CriticalQueryReferenceVetoSparseNumeric
public import CriticalQueryReferenceFIFOConcrete
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V β : Type*} [Fintype V] [DecidableEq V] [DecidableEq β]

set_option maxHeartbeats 2600000 in
/-- Explicit O((K+1)/r) bound for the observable transcript of a concrete
capped ER FIFO, uniform at bounded r*q. The model is the reference ER
graph (not the terminal graph of triangle deletion). -/
theorem reference_fifo_veto_sparse_tv (R : Finset V) (rootOrder : List V) (K n : ℕ)
    (q C : ℝ) (hp : 0≤q) (hq : q≤1) (hR : 0<R.card) (hQ : q^3≤1/2)
    (hC : (R.card:ℝ)*q≤C)
    (g : List (Finset V×Bool)→β) :
    let p := bitField (E:=Finset V) q hp hq
    let τ := fun x => (referenceFIFO R rootOrder K).readTrace x n refFIFOStart
    let c₀ := Real.exp (-(C^3)/3)
    let e₀ := C^5/(R.card:ℝ)+C^3*(K:ℝ)/(2*(R.card:ℝ))
    e₀≤c₀/2 →
    EventTVBound (pushMass (g∘τ) (tiltedMass p (vetoWeight (erTriangleFree R))))
      (pushMass (g∘τ) p.mass) (4*e₀/c₀) := by
  dsimp only
  intro hSmall
  let c := (1-q^3)^R.card.choose 3
  let c₀ := Real.exp (-(C^3)/3)
  let E := (R.card.choose 3:ℝ)*(3*(R.card:ℝ))*(q^5+q^6)
  let d := ((K:ℝ)*(R.card.choose 2:ℝ))*q^3
  let e₀ := C^5/(R.card:ℝ)+C^3*(K:ℝ)/(2*(R.card:ℝ))
  change e₀≤c₀/2 at hSmall
  have ⟨h₀,hE,hd⟩ := er_veto_sparse_scalars R.card K q C hR hp hq hQ hC
  change c₀≤c at h₀
  have hPos : 0<c₀ := Real.exp_pos _
  have hMid : E+d≤e₀ := add_le_add hE hd
  have hd0 : 0≤d := by unfold d; positivity
  have hE0 : 0≤E := by unfold E; positivity
  have he0 : 0≤e₀ := (add_nonneg hE0 hd0).trans hMid
  have hCmp : E+d<c := (hMid.trans hSmall).trans_lt ((half_lt_self hPos).trans_le h₀)
  have H := er_triangle_veto_on_fine_prefix (referenceFIFO R rootOrder K) (by intro; rfl)
    R q hp hq n refFIFOStart K (referenceFIFO_start_cap R rootOrder K n) g hCmp
  have hDen₁ : c₀/2≤c-E := le_sub_comm.mp (le_trans (le_add_of_nonneg_right hd0) ((hMid.trans hSmall).trans (le_sub_comm.mp (by linarith only [h₀]))))
  have hDen₂ : c₀/2≤c-(E+d) := le_sub_comm.mp ((hMid.trans hSmall).trans (le_sub_comm.mp (by linarith only [h₀])))
  have hPos₂ : 0<c₀/2 := by positivity
  intro T
  refine (H T).trans ?_
  change d/(c-E)+(E+d)/(c-(E+d))≤4*e₀/c₀
  calc
    _ ≤ d/(c₀/2)+(E+d)/(c₀/2) := add_le_add
      (div_le_div_of_nonneg_left hd0 hPos₂ hDen₁)
      (div_le_div_of_nonneg_left (add_nonneg hE0 hd0) hPos₂ hDen₂)
    _ ≤ e₀/(c₀/2)+e₀/(c₀/2) := add_le_add
      (div_le_div_of_nonneg_right (by linarith only [hMid,hE0]) hPos₂.le)
      (div_le_div_of_nonneg_right hMid hPos₂.le)
    _ = _ := by ring

end
end JSP960.CriticalQuery.Reference
