module

public import ERStockSupport
@[expose] public section

/-! Restricting to the positive supply changes neither the transfer
on reachable states nor the total path payments. -/
noncomputable section
namespace Response.ERLower.Macro.Stock
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe PortPool
open scoped Classical Topology

variable {d : ℝ} {k l : ℕ} {A : Type} [Fintype A]
  (hd : 0 < d) (π : Stars l A k)

theorem palm_eq (f : ∀ j, Star l (Live hd π) k j → ℝ)
    (g : ∀ j, Star l A k j → ℝ)
    (h : ∀ j w, (π j).w w ≠ 0 → f j (mapWord hd π w) = g j w) :
    palm hd (compress hd π) f = palm hd π g := by
  simp only [palm,compress,SATGraph.avg_push]
  apply congrArg (avg (tag hd l))
  funext j
  rw [avg,avg]
  apply sum_congr rfl
  intro w _
  by_cases hw : (π j).w w = 0
  · simp [hw]
  rw [h j w hw]

theorem tag_iff {j} (w : Star l A k j) (hw : (π j).w w ≠ 0) (b) (a : Live hd π) :
    (mapWord hd π w b).tag = a ↔ (w b).tag = a.val := by
  rw [← Subtype.val_inj,map_tag hd π w hw b]

theorem supply_eq (a : Live hd π) : supply hd (compress hd π) a = supply hd π a.val := by
  unfold supply
  apply palm_eq
  intro j w hw
  refine sum_congr rfl fun b _ => ?_
  simp only [tag_iff hd π w hw b a]

theorem positive (a : Live hd π) : 0 < supply hd (compress hd π) a :=
  (supply_eq hd π a).symm ▸ a.property

variable (rev : A → A) (sym : ∀ a, supply hd π (rev a) = supply hd π a)

include sym in
theorem symmetric (a : Live hd π) :
    supply hd (compress hd π) (reverse hd π rev a) = supply hd (compress hd π) a := by
  rw [supply_eq,supply_eq,reverse_val hd π rev sym,sym]

include sym in
theorem iterate_eq (r : ℕ) (s : Mark (Live hd π) k) :
    iterate hd (compress hd π) (reverse hd π rev) r s =
      iterate hd π rev r (s.1.val,s.2) := by
  induction r generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [iterate,iterate]
    simp only [supply_eq]
    congr 1
    unfold advance
    apply palm_eq
    intro j w hw
    refine sum_congr rfl fun b _ => ?_
    have eq (c) : ((state (mapWord hd π w) c).1.val,(state (mapWord hd π w) c).2) =
        state w c := by
      rw [state,state]
      simp only [map_tag hd π w hw c]
      rfl
    have ov : overlap s (state (mapWord hd π w) b) ↔ overlap (s.1.val,s.2) (state w b) :=
      Iff.rfl
    simp only [continueAt,tag_iff hd π w hw,reverse_val hd π rev sym,ov,ih,eq]

include sym in
theorem pathMass_eq (r : ℕ) :
    pathMass hd (compress hd π) (iterate hd (compress hd π) (reverse hd π rev) r) =
      pathMass hd π (iterate hd π rev r) := by
  unfold pathMass
  apply palm_eq
  intro j w hw
  refine sum_congr rfl fun b _ => ?_
  rw [iterate_eq hd π rev sym]
  simp only [state,map_tag hd π w hw b]
  rfl

variable {C : ℕ → Type} [∀ l, Fintype (C l)]

omit [Fintype A] in
theorem paths (ρ : ∀ l, C l → C l) (P : ∀ l, Stars l (C l) k)
    (sy : ∀ᶠ l in atTop, ∀ b, supply hd (P l) (ρ l b) = supply hd (P l) b)
    (h : PathDecay hd ρ P) : PathDecay hd
      (fun l => reverse hd (P l) (ρ l)) (fun l => compress hd (P l)) := by
  intro ε he
  obtain ⟨r,h⟩ := h ε he
  refine ⟨r,?_⟩
  filter_upwards [sy,h] with l sy' low
  rw [pathMass_eq hd (P l) (ρ l) sy']
  exact low

#print axioms paths
end Response.ERLower.Macro.Stock
