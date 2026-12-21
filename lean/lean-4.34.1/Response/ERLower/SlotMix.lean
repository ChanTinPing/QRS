module

public import Response.ERLower.ChannelSlots
public import Response.ERLower.MarginalMix
@[expose] public section

/-! Exact joint law of a chosen physical letter, its same-prior refresh,
and the other posterior letters. The head pair is not iid marginally. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
variable {D X : Type} [Fintype D] [Fintype X] {n : ℕ}

theorem averaged_slot_replacement (u : Probe.Law D) (v : D → Probe.Law X)
    (i : Fin (n+1)) (f : X → X → (Fin n → X) → ℝ) :
    avg (iid u (Fin (n+1))) (fun d => avg (tensor (fun j => v (d j))) (fun x =>
      avg (v (d i)) (fun y => f (x i) y (x ∘ i.succAbove)))) =
    avg u (fun d => avg (v d) (fun x => avg (v d) (fun y =>
      avg (iid (mixedLaw u v) (Fin n)) (f x y)))) := by
  rw [iid_as_tensor,tensor_at _ i]
  apply congrArg (avg u)
  funext d
  simp_rw [tensor_at (fun j => v ((@Fin.insertNth n (fun _ => D) i d _) j)) i]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,Function.comp_def]
  rw [avg_exchange]
  apply congrArg (avg (v d))
  funext x
  have h (ds : Fin n → D) :
      avg (tensor (fun j => v (ds j))) (fun xs => avg (v d) (fun y => f x y xs)) =
        avg (v d) (fun y => avg (tensor (fun j => v (ds j))) (f x y)) := avg_exchange _ _ _
  simp_rw [h]
  rw [avg_exchange]
  apply congrArg (avg (v d))
  funext y
  rw [← iid_as_tensor]
  exact averaged_conditional_tensor n u v (f x y)

end Response.ERLower

#print axioms Response.ERLower.averaged_slot_replacement
