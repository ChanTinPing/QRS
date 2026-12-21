module

public import Response.SATGraph.VisitCell
@[expose] public section

/-!
# Raw law of a marked deletion

This identity is exact. No valid event, pin or public record is
approximated in this step; the fresh role has its physical address
but no old pin to that address.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph
namespace Slate.Garden
open Bipartite
open scoped Slate.SlotEquality
set_option maxHeartbeats 450000

variable {A D X Γ : Type} [Fintype A] [Fintype X] [Fintype D]
    {n b m H t : ℕ} [NeZero b] [NeZero H] {d : ℝ}
    {M : Garden A X D b} (B : M.Safe n m H d)
    [Fintype Γ] [Nonempty Γ] [Nonempty A]
    (loc : Fin n ↪ Γ) (next : Fin (n+1) ↪ Γ) (c : Bool)
    (g : Sheet D (Addr Γ A b) (n+1) b t → (Fin (n+1) → X) → ℝ)

variable {m' H' : ℕ} {d' : ℝ} (C : M.Safe (n+1) m' H' d') (hd : m' = m + (b+b-1))

def maskedQuery (M : Garden A X D b) (p : Slot (n+1) b)
    (v : Fin (n+1) → X) (G : Graph (Ports (n+1) b)) :=
  avg (iid (uniform _) (Fin t)) fun a =>
    g (p,(M.tag ∘ v,G),moved next p.1 ∘ replies (fun j => M.test loc j (take p.1 v)) a) v

theorem visit_raw :
    (visit B loc next c t).raw g = trial B C hd c (maskedQuery loc next g M) := by
  simp only [Display.raw,visit,visitLaw,avg_joint,single_visit,trial]
  apply congrArg (avg _)
  funext p
  refine ((stage B).snapshot_raw (M.test loc) (uniform _) t
    (fun _ s w => avg M.q (placedQuery B next c g p s w))).trans ?_
  unfold Stage.Split.inserted
  apply congrArg (avg _)
  funext w
  rw [Probe.swap]
  apply congrArg (avg _)
  funext x
  have hv : take p.1 (expand p.1 x ((stage B).raw w)) = (stage B).raw w := by
    funext i
    exact tail _ _ _ i
  have ha := can_issue B (p.2,c) w x
  simp only [maskedQuery,placedQuery,hv,split]
  simp only [@Pairing.growing_eq _ _ _ _ _ _ _ ((stage B).state w) (M.omitAt (p.2,c) x) _ ha]
  rw [Probe.swap]


variable [NeZero H'] {q δ η : ℝ}

include hd in
theorem screen_switch (coh : ∀ j, loc j = next j.succ)
    (h₀ : 0 < q) (hp : ∀ a, q ≤ M.p.w a)
    (tariff : HoleTariff M.p ((n+1)*b) m' H' (b+b-1) d' η δ) :
    (live C next c t).Compare (visit B loc next c t)
      (t*(2/(Fintype.card Γ:ℝ)) + (stage B).stipend (stage C) (b+b-1) q η δ) := by
  intro f hf
  rw [visit_raw B loc next c f C hd]
  set F := maskedQuery loc next f M
  refine (abs_sub_le _ (marked C c F) _).trans (add_le_add ?_
    (lottery_compare B C hd h₀ hp tariff c F (fun p x G => abs_avg_bound _ (fun _ => hf _ _))))
  rw [live_raw,marked]
  refine (abs_avg_sub _ _ _).trans ((Probe.mono _ (g:=fun _ =>
    t*(2/(Fintype.card Γ:ℝ))) ?_).trans (avg_const _ _).le)
  intro w
  refine (abs_avg_sub _ _ _).trans ((Probe.mono _ (g:=fun _ =>
    t*(2/(Fintype.card Γ:ℝ))) ?_).trans (avg_const _ _).le)
  intro p
  exact pins_shift loc next coh M.probe p.1 ((stage C).raw w)
    (fun s => f (p,(stage C).publicRow w,s) ((stage C).raw w)) (fun _ => hf _ _)

end Slate.Garden
end Response.SATGraph
