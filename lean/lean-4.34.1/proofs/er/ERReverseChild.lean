module

public import ERReverseStep
public import ERReverseAnchor
@[expose] public section

/-! When only the reverse history changes, incoming child symbols
keep their entire forward half and the reverse letter. Their reverse
histories are obtained by updating one actual position. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe Macro ReportFixed
open scoped Classical

variable {l k n : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)
    (Γ : Channel (Letters hd hk H))

def alter (a : Tag H.J k) (z : H.J) : Tag H.J k := (a.1,(z,a.2.2))

def bareCharge (a : Tag H.J k) (z : H.J) := charge hd hk H Γ a (alter H a z)

def bumped (t : FactoryPort l) (w : PhysicalWord H.J k t.1.val) (z : H.J)
    (j : OtherPorts t.2) :=
  H.build t.1 (tail j.val (Function.update (fun i => (w i).2.1) t.2 z))

def nextPrice (z : H.J) : Price H.J k l := fun t w =>
  ∑ j : OtherPorts t.2, bareCharge hd hk H Γ (w j.val).swap (bumped H t w z j)

theorem alter_child (t : FactoryPort l) (p : Half H.J k) (z : H.J)
    (u : Fin t.1.val → H.J) (x : Word k t.1.val) (j : OtherPorts t.2) :
    (replaceParent (H.build t.1) t.2 (z,p.2) u x j.val).swap =
      alter H (replaceParent (H.build t.1) t.2 p u x j.val).swap
        (bumped H t (replaceParent (H.build t.1) t.2 p u x) z j) := by
  let v (y : H.J) := t.2.insertNth (α:=fun _ => H.J) y u
  have eq : Function.update (v p.1) t.2 z = v z := by
    funext a
    by_cases h : a = t.2
    · simp [v,h]
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq h
    simp [v,Fin.succAbove_ne]
  have e : v z j.val = v p.1 j.val := by rw [← eq,Function.update_of_ne j.property]
  change ((v z j.val,_),(H.build t.1 (tail j.val (v z)),_)) =
    ((v p.1 j.val,_),(H.build t.1 (tail j.val (Function.update (v p.1) t.2 z)),_))
  rw [eq,e]
  rfl

theorem incident_nn {a : Tag H.J k} {f : Price H.J k l} (hn : ∀ t w, 0 ≤ f t w) :
    0 ≤ incident hd hk H a f := by
  refine Probe.nonneg _ fun t => Probe.nonneg _ fun w => ?_
  split
  · exact hn _ _
  exact le_rfl

theorem bare_step (fallback : Posterior (Letters hd hk H))
    (hs : Stationary hk H.ν H.U hd H.build) (cal : Calibrated Γ (priorTag hd hk H))
    (fix : Γ.toMeasure = macroUpdate hd (actual hd hk H) (reflectTag hd hk H) fallback Γ)
    (a : Tag H.J k) (z : H.J) :
    supply hd (baseStars hk H) a * bareCharge hd hk H Γ a z ≤
      incident hd hk H a (nextPrice hd hk H Γ z) +
        (176 * (H.ν.w a.1.1 * deviation (H.U a.1.1)) * H.ν.w a.2.1) *
          distortion (H.U a.2.1) (H.U z) := by
  have nn : 0 ≤ incident hd hk H a (nextPrice hd hk H Γ z) :=
    incident_nn hd hk H fun _ _ => sum_nonneg fun _ _ => charge_nn _ _ _ _ _ _
  have cost := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 176)
    (mul_nonneg (H.ν.nonneg a.1.1) (deviation_range (H.U a.1.1)).1)) (H.ν.nonneg a.2.1))
    (distortion_gap (H.U a.2.1) (H.U z)).1
  by_cases ha : 0 < supply hd (baseStars hk H) a
  · by_cases hb : 0 < supply hd (baseStars hk H) (alter H a z)
    · let A : Letters hd hk H := ⟨a,ha⟩
      let B : Letters hd hk H := ⟨alter H a z,hb⟩
      obtain ⟨c,hc⟩ := anchor_bare hd hk H A B rfl rfl
      refine (charge_step hd hk H Γ fallback hs cal fix A B hc (nextPrice hd hk H Γ z) ?_).trans_eq ?_
      · intro t h w
        refine le_of_eq (sum_congr rfl fun j _ => ?_)
        exact congrArg (charge hd hk H Γ _) (alter_child H t a.2 z h w j)
      · simp only [A,B,alter]
        ring
    simp only [bareCharge,charge,dite_eq_left ha,dite_eq_right hb,mul_zero]
    exact add_nonneg nn cost
  simp only [bareCharge,charge,dite_eq_right ha,mul_zero]
  exact add_nonneg nn cost

#print axioms bare_step
end Response.ERLower.WordKernel
