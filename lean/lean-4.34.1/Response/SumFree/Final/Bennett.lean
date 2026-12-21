module

public import Response.SumFree.Final.Endpoint
@[expose] public section

namespace Response.SumFree
open Filter Real Auxiliary.Witness.Day.Rates.Spectral.Endpoint
open Auxiliary.Witness.Day.Rates.Spectral (base cutoffPrice)
open Auxiliary.Witness.Day.Rates.Spectral.Endpoint.Sequence

/-- Bennett's Conjecture 4 for the uniform sum-free process in ℤ/(2n). -/
theorem bennett : Bennett := by
  refine bennett_of_schedules gap probability degree U (fun i => depth (rem i)) (fun i => mesh (size i))
    (fun i => costC (degree i) (lambda i) (amount i)) (fun i => base (amount i))
    (fun i => cutoffPrice (amount i) (order i)) order error error_zero price price_zero
    ?_ negligible ?_ ?_ ?_ ?_
  · filter_upwards [terminal] with i h
    linarith [h.1.global.scale.large]
  · filter_upwards [terminal] with i h
    exact ⟨exp_pos _,rfl,h.2⟩
  · filter_upwards with i
    unfold Residues
    rw [ZMod.card]
    unfold mesh size
    push_cast
    exact le_rfl
  · filter_upwards [terminal] with i h
    exact h.1.global.trajectory h.1.distance
  · filter_upwards [terminal] with i h
    exact ⟨h.1.final,exp (2*tau i),h.1.cylinder,h.1.total⟩

end Response.SumFree
