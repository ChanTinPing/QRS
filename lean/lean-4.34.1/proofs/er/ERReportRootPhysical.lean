module

public import Response.ERLower.CutHole
@[expose] public section
/-! Relabel a subset of the *original* slot addresses as old, siblings,
and the nominated root. The exterior restriction and hole event are
tested on the actual parent graph, not a freshly sampled copy. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Pairing
noncomputable section
namespace Response.ERLower.ReportFixed

variable {S T A : Type} {rev : A → A}

def transportPairing (e : T ≃ S) {w : S → A} {v : T → A} (h : ∀ i, v i = w (e i)) :
    Pairing rev w ≃ Pairing rev v where
  toFun P :=
    { adj := fun i j => P.adj (e i) (e j)
      symm := P.symm
      loopless := fun i => P.loopless (e i)
      unique := fun ha hb => e.injective (P.unique ha hb)
      typed := fun {i j} H => by rw [h i,h j]; exact P.typed H }
  invFun Q :=
    { adj := fun i j => Q.adj (e.symm i) (e.symm j)
      symm := Q.symm
      loopless := fun i => Q.loopless (e.symm i)
      unique := fun ha hb => e.symm.injective (Q.unique ha hb)
      typed := fun {i j} H => by
        have ha := h (e.symm i)
        have hb := h (e.symm j)
        rw [e.apply_symm_apply] at ha hb
        rw [← ha,← hb]
        exact Q.typed H }
  left_inv _ := Pairing.ext (fun i j => by simp)
  right_inv _ := Pairing.ext (fun i j => by simp)

theorem transport_hole (e : T ≃ S) {w : S → A} {v : T → A} (h : ∀ i, v i = w (e i))
    (P : Pairing rev w) (i : T) :
    (transportPairing e h P).Hole i ↔ P.Hole (e i) := by
  constructor
  · intro hh j
    obtain ⟨j,rfl⟩ := e.surjective j
    exact hh j
  · intro hh j
    exact hh (e j)

variable [Fintype S] [Fintype T]

theorem transport_stock (e : T ≃ S) {w : S → A} {v : T → A} (h : ∀ i, v i = w (e i))
    (P : Pairing rev w) : (transportPairing e h P).stock = P.stock := by
  funext a
  unfold Pairing.stock
  apply Fintype.card_congr
  refine Equiv.subtypeEquiv e (fun t => ?_)
  exact and_congr (by rw [h t]) (transport_hole e h P t)

def transportPool (e : T ≃ S) {w : S → A} {v : T → A} (h : ∀ i, v i = w (e i))
    (k : A → ℕ) : Pool rev w k ≃ Pool rev v k :=
  Equiv.subtypeEquiv (transportPairing e h) (fun P => by rw [transport_stock])

abbrev OldSlots (R : Finset S) := {s : S // s ∉ R}
abbrev SiblingSlots (R : Finset S) (r : S) := {s : S // s ∈ R ∧ s ≠ r}

def splitPhysical (R : Finset S) (r : S) (hr : r ∈ R) :
    (OldSlots R ⊕ SiblingSlots R r) ⊕ Unit ≃ S where
  toFun s := match s with
    | Sum.inl (Sum.inl a) => a.val
    | Sum.inl (Sum.inr b) => b.val
    | Sum.inr _ => r
  invFun s :=
    if h : s ∈ R then
      if he : s = r then Sum.inr () else Sum.inl (Sum.inr ⟨s,h,he⟩)
    else Sum.inl (Sum.inl ⟨s,h⟩)
  left_inv := by
    rintro ((a|b)|c)
    · simp [a.property]
    · simp [b.property.1,b.property.2]
    · cases c; simp [hr]
  right_inv := by intro s; by_cases hs : s ∈ R <;> by_cases he : s = r <;> simp [hs,he,hr]

variable {w : S → A} (R : Finset S) (r : S) (hr : r ∈ R) (k : A → ℕ)

abbrev StagedExternal :=
    {P : Pool rev w (pinnedStock k (fun _ : Unit => w r)) //
      P.val.Hole r ∧ ∀ j ∈ R, j ≠ r → ∃ u ∉ R, P.val.adj j u}

abbrev PhysicalExternal :=
    PinnedExternal rev (fun s : OldSlots R => w s.val)
      (fun j : SiblingSlots R r => w j.val) (fun _ : Unit => w r) k

/-- Reindex the actual physical event, preserving its whole constrained
uniform pool. The final slot is the single nominated root hole. -/
def stagedExternalEquiv : StagedExternal (rev := rev) (w := w) R r k ≃
    PhysicalExternal (rev := rev) (w := w) R r k := by
  let e := splitPhysical R r hr
  let w' : (OldSlots R ⊕ SiblingSlots R r) ⊕ Unit → A :=
    Sum.elim (Sum.elim (fun s : OldSlots R => w s.val) (fun j : SiblingSlots R r => w j.val))
      (fun _ => w r)
  have hv (x) : w' x = w (e x) := by rcases x with ((s|j)|u) <;> rfl
  let E := transportPool (rev := rev) e hv (pinnedStock k (fun _ : Unit => w r))
  have he (P : Pool rev w (pinnedStock k (fun _ : Unit => w r))) :
      (P.val.Hole r ∧ ∀ j ∈ R, j ≠ r → ∃ u ∉ R, P.val.adj j u) ↔
      ((∀ i : Unit,(E P).val.Hole (Sum.inr i)) ∧ (E P).val.cut.External) := by
    constructor
    · rintro ⟨hole,out⟩
      refine ⟨fun i => (transport_hole e hv P.val (Sum.inr i)).mpr hole,?_⟩
      intro j
      obtain ⟨x,hx,edge⟩ := out j.val j.property.1 j.property.2
      exact ⟨⟨x,hx⟩,edge⟩
    · rintro ⟨hole,out⟩
      refine ⟨(transport_hole e hv P.val (Sum.inr ())).mp (hole ()),?_⟩
      intro j hj hjr
      obtain ⟨x,edge⟩ := out ⟨j,hj,hjr⟩
      exact ⟨x.val,x.property,edge⟩
  let D : StagedExternal (rev := rev) (w := w) R r k ≃
      {P : Pool rev w' (pinnedStock k (fun _ : Unit => w r)) //
        (∀ i : Unit, P.val.Hole (Sum.inr i)) ∧ P.val.cut.External} :=
    Equiv.subtypeEquiv E he
  exact D.trans
    { toFun := fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩
      invFun := fun x => ⟨x.val.val,x.val.property,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem staged_uniform_rooted [Nonempty (StagedExternal (rev := rev) (w := w) R r k)]
    (f : PhysicalExternal (rev := rev) (w := w) R r k → ℝ) :
    let E := stagedExternalEquiv (rev := rev) (w := w) R r hr k
    letI : Nonempty (PhysicalExternal (rev := rev) (w := w) R r k) :=
      ⟨E (Classical.choice inferInstance)⟩
    avg (Probe.uniform (StagedExternal (rev := rev) (w := w) R r k)) (fun Q => f (E Q)) =
      avg (Probe.uniform (PhysicalExternal (rev := rev) (w := w) R r k)) f := by
  let E := stagedExternalEquiv (rev := rev) (w := w) R r hr k
  have ne : Nonempty (PhysicalExternal (rev := rev) (w := w) R r k) :=
      ⟨E (Classical.choice inferInstance)⟩
  unfold avg
  simp only [Probe.uniform,Fintype.card_congr E]
  exact Equiv.sum_comp E (fun q => (Fintype.card (PhysicalExternal (rev := rev) (w := w) R r k):ℝ)⁻¹ * f q)

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.staged_uniform_rooted
