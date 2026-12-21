module

public import ERHistoryParse
@[expose] public section

/-! The finite star's bare history contributes exactly its product
entropy. The residual word price is bounded by the scalar mixture. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro ReportFixed Information
open scoped Classical Topology

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

variable {n : ℕ}

variable (t : Half H.J k → Letters hd hk H)
    {Γ : Channel (Letters hd hk H)} (K : Reader Γ)
    (hs : Stationary hk H.ν H.U hd H.build)

variable (keep : ∀ a : Letters hd hk H, (t a.val.1).val.1 = a.val.1)
    (know : K.knows (fun a => a.val.1.1))

local instance : IsProbabilityMeasure Γ.val := Γ.property

include hs keep know

theorem leaf_exact (j : Z l) :
    Information.bill (halfReader hd hk H t K) (leafPacket (actual hd hk H) (reflectTag hd hk H) j) =
      priorCost (bare H (j.val+1)) + avg (bare H (j.val+1))
        (fun i => Information.bill K (barePacket hd hk H t i)) := by
  -- The physical reader changes, but the fibre reader is always K.
  have good : ∀ᵐ q ∂Draw Γ (j.val+1), ∀ b, ∀ a c, K.read a (q b) ≠ 0 →
      K.read c (q b) ≠ 0 → a.val.1.1 = c.val.1.1 := by
    refine ae_all_iff.mpr fun b => ?_
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin (j.val+1) => Γ.val) b).ae know
  refine fibre_exact _ _ _ _ _ (parse_leaf hd hk H t K hs j) ?_
  refine good.mono fun q hq i z hi hz => ?_
  have find (a : Fin (j.val+1) → H.J)
      (ha : fibre K (bare H (j.val+1)) (barePacket hd hk H t) q a ≠ 0) :
      ∃ w : Word k (j.val+1), ∀ b, (t (a b,w b)).val.1.1 = a b ∧
        K.read (t (a b,w b)) (q b) ≠ 0 := by
    obtain ⟨pa,l⟩ := mul_ne_zero_iff.mp ha
    obtain ⟨w,_,hw⟩ := exists_ne_zero_of_sum_ne_zero l
    obtain ⟨pw,lw⟩ := mul_ne_zero_iff.mp hw
    refine ⟨w, fun b => ⟨?_,prod_ne_zero_iff.mp lw b (mem_univ _)⟩⟩
    obtain ⟨c,hc⟩ := half_live hd hk H hs j a w pa pw b
    rw [← hc,keep,hc]
  obtain ⟨u,hu⟩ := find i hi
  obtain ⟨v,hv⟩ := find z hz
  funext b
  exact (hu b).1.symm.trans ((hq b _ _ (hu b).2 (hv b).2).trans (hv b).1)

theorem leaf_upper (j : Z l) :
    Information.bill (halfReader hd hk H t K) (leafPacket (actual hd hk H) (reflectTag hd hk H) j) ≤
      priorCost (bare H (j.val+1)) + raw H.ν H.U (fun i (u : Inputs (j.val+1)) =>
        Information.bill K (Information.observe (direct hd hk H t i) (conditional hk u))) := by
  rw [leaf_exact hd hk H t K hs keep know]
  exact add_le_add_right (Probe.mono _ fun i =>
    blend_upper _ (conditional hk) (word_cont hk) K (direct hd hk H t i)) _

#print axioms leaf_upper
end Response.ERLower.WordKernel
