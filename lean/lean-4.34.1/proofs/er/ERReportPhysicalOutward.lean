module

public import ERReportRootPhysical
public import ERReportOutward
@[expose] public section

/-! Outward failure of a true sibling packet, in the original physical
parent conditioned on its nominated root being a hole. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph Response.SATGraph.Pairing
noncomputable section
namespace Response.ERLower.ReportFixed

variable {S A : Type} [Fintype S] [Fintype A] {rev : A → A} {w : S → A}
  (R : Finset S) (r : S) (hr : r ∈ R) (k : A → ℕ)

abbrev RootedPhysical :=
  {P : Pool rev w (pinnedStock k (fun _ : Unit => w r)) // P.val.Hole r}

abbrev NamedFirst :=
  PinnedPool rev
    (Sum.elim (fun s : OldSlots R => w s.val) (fun j : SiblingSlots R r => w j.val))
    (fun _ : Unit => w r) k

def rootedNamedEquiv : RootedPhysical (rev := rev) (w := w) r k ≃ NamedFirst (rev := rev) (w := w) R r k := by
  let e := splitPhysical R r hr
  let w' : (OldSlots R ⊕ SiblingSlots R r) ⊕ Unit → A :=
    Sum.elim (Sum.elim (fun s : OldSlots R => w s.val) (fun j : SiblingSlots R r => w j.val)) (fun _ => w r)
  have hv (x) : w' x = w (e x) := by rcases x with ((s|j)|u) <;> rfl
  let E := transportPool (rev := rev) e hv (pinnedStock k (fun _ : Unit => w r))
  exact Equiv.subtypeEquiv E (fun P => ⟨fun h i => (transport_hole e hv P.val (Sum.inr i)).mpr h,
    fun h => (transport_hole e hv P.val (Sum.inr ())).mp (h ())⟩)

def siblingsLeave (P : Pool rev w (pinnedStock k (fun _ : Unit => w r))) : Prop :=
  ∀ j ∈ R, j ≠ r → ∃ u ∉ R, P.val.adj j u

omit [Fintype A] in
theorem actual_named_external_iff (P : RootedPhysical (rev := rev) (w := w) r k) :
    siblingsLeave R r k P.val ↔ (rootedNamedEquiv R r hr k P).val.val.cut.External := by
  constructor
  · intro out j
    obtain ⟨x,hx,edge⟩ := out j.val j.property.1 j.property.2
    exact ⟨⟨x,hx⟩,edge⟩
  · intro out j hj hjr
    obtain ⟨x,edge⟩ := out ⟨j,hj,hjr⟩
    exact ⟨x.val,x.property,edge⟩

include hr in
theorem physical_after_named_outward
    [Nonempty (Pool rev w (pinnedStock k (fun _ : Unit => w r)))]
    [Nonempty (RootedPhysical (rev := rev) (w := w) r k)]
    (hrev : Function.Involutive rev) {α : ℝ}
    (hs : ∀ j : SiblingSlots R r, (k (w j.val):ℝ) + Fintype.card (SiblingSlots R r) ≤
      Fintype.card {x : OldSlots R ⊕ SiblingSlots R r //
        Sum.elim (fun s : OldSlots R => w s.val) (fun t : SiblingSlots R r => w t.val) x = w j.val} * α) :
    1 - prob (after (Probe.uniform (Pool rev w (pinnedStock k (fun _ : Unit => w r))))
      (keep (fun P => P.val.Hole r))) (keep (siblingsLeave R r k)) ≤
      (Fintype.card (SiblingSlots R r):ℝ) * α := by
  let E := rootedNamedEquiv (rev := rev) (w := w) R r hr k
  let f (x : Pool rev w (pinnedStock k (fun _ : Unit => w r))) : ℝ :=
    if siblingsLeave R r k x then 0 else 1
  have h0 : 1 - prob (after (Probe.uniform (Pool rev w (pinnedStock k (fun _ : Unit => w r))))
      (keep (fun P => P.val.Hole r))) (keep (siblingsLeave R r k)) =
      avg (Probe.uniform (RootedPhysical (rev := rev) (w := w) r k)) (fun P => f P.val) := by
    have h := bad_avg (after (Probe.uniform (Pool rev w (pinnedStock k (fun _ : Unit => w r))))
         (keep (fun P => P.val.Hole r))) (siblingsLeave R r k)
    rw [bad] at h
    change _ = avg (after (Probe.uniform (Pool rev w (pinnedStock k (fun _ : Unit => w r))))
      (keep (fun P => P.val.Hole r))) f at h
    rw [h]
    exact after_event _ _ (fun _ => rfl) _
  rw [h0]
  let U := OldSlots R
  let J := SiblingSlots R r
  let W : U ⊕ J → A := Sum.elim (fun s : U => w s.val) (fun j : J => w j.val)
  have n : Nonempty (NamedFirst (rev := rev) (w := w) R r k) :=
    ⟨E (Classical.choice inferInstance)⟩
  have n' : Nonempty (Pool rev W k) :=
    ⟨deletePinned k (Classical.choice n)⟩
  let g (P : NamedFirst (rev := rev) (w := w) R r k) : ℝ :=
    if outward (freshSlots U J) P.val.val.cut then 0 else 1
  have ef (P : RootedPhysical (rev := rev) (w := w) r k) : f P.val = g (E P) := by
    unfold f g
    have e : siblingsLeave R r k P.val ↔ outward (freshSlots U J) (E P).val.val.cut :=
      (actual_named_external_iff R r hr k P).trans (external_iff_outward _)
    rw [propext e]
  simp_rw [ef]
  have eu : (avg (Probe.uniform (RootedPhysical (rev := rev) (w := w) r k)) fun x => g (E x)) =
      avg (Probe.uniform (NamedFirst (rev := rev) (w := w) R r k)) g := by
    unfold avg
    simp only [Probe.uniform,Fintype.card_congr E]
    exact Equiv.sum_comp E (fun x => (Fintype.card (NamedFirst (rev := rev) (w := w) R r k):ℝ)⁻¹ * g x)
  rw [eu]
  have head (i : U ⊕ J) (hi : i ∈ freshSlots U J) :
      (k (W i):ℝ) + (freshSlots U J).card ≤ Fintype.card {x // W x = W i}*α := by
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    have hc : (freshSlots U J).card = Fintype.card J := by simp [freshSlots]
    rw [hc]
    exact hs j
  have b := outward_after_pins (v := fun _ : Unit => w r) (w := W)
    (k := k) hrev (freshSlots U J) head
  simpa only [g,freshSlots,card_map,card_univ] using b

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.physical_after_named_outward
