module

public import BookPrivateCavitySameMStaticMaskSite
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V] [Fintype (Sym2 V)]

omit [Fintype V] in
theorem physical_chord_mask_retains_half {k : ℕ} (P : NumberedTipPath V k) (x y z : V)
    (g : (Sym2 V→Bool)→Bool) (q ε : ℝ) (hq : 0≤q) (hq' : q≤1)
    (hg : weightedTest (maskWeight q) (fun b=> !(g b))≤ε)
    (hsmall : ((k:ℝ)+2)*q+ε≤1/2) :
    (1/2:ℝ)≤weightedTest (maskWeight q)
      (fun b=>g b && !(decide (∃ e∈chordFreezeEdges P x y z,b e=true))) := by
  classical
  have hc : ((chordFreezeEdges P x y z).card:ℝ)≤k+2 := by
    exact_mod_cast chordFreezeEdges_card_le P x y z
  have h := finite_unmask_probability (maskWeight q) (maskWeight_nonneg q hq hq')
    (maskWeight_total q) (chordFreezeEdges P x y z) (fun e b=>b e) g q ε
    (fun e _ => (exact_mask_site_weight q e).le) hg
  have h' := mul_le_mul_of_nonneg_right hc hq
  linarith

end JSP960.BookPrivateCavity.SameM
