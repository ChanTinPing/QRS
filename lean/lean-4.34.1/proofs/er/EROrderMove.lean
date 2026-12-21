module

public import ERFreshRead
@[expose] public section

/-! Relabel both the socket set and the hidden request order. The
identity includes the empty fallback for infeasible data. -/
noncomputable section
namespace Response.ERLower
open Equiv Finset Response.ER Response.ER.Probe Response.SATGraph
open scoped Classical

variable {A S T I J : Type} {rev : A → A} {w : S → A} {v : T → A}
    {r : I → A} {s : J → A} (e : S ≃ T) (f : I ≃ J)
    (hw : ∀ x, v (e x) = w x) (hr : ∀ i, s (f i) = r i)

def moveGraph (g : Graph S) : Graph T := fun x y => g (e.symm x) (e.symm y)

def moveOrder (hw : ∀ x, v (e x) = w x) (hr : ∀ i, s (f i) = r i)
    (d : BlankOrder rev w r) : BlankOrder rev v s where
  old z := e (d.old (f.symm z.1,z.2))
  inj := e.injective.comp (d.inj.comp (Equiv.prodCongr f.symm (Equiv.refl Bool)).injective)
  unused := fun _ _ h => h.elim
  label := by
    rintro ⟨j,b⟩
    rw [hw,d.label]
    have eq := hr (f.symm j)
    rw [f.apply_symm_apply] at eq
    simp [Pairing.asks,eq]

def orderEquiv (hw : ∀ x, v (e x) = w x) (hr : ∀ i, s (f i) = r i) :
    BlankOrder rev w r ≃ BlankOrder rev v s where
  toFun := moveOrder e f hw hr
  invFun := moveOrder e.symm f.symm
    (fun y => by rw [← hw,e.apply_symm_apply]) (fun j => by rw [← hr,f.apply_symm_apply])
  left_inv := fun _ => Pairing.Attachment.ext (by rintro ⟨i,b⟩; simp [moveOrder])
  right_inv := fun _ => Pairing.Attachment.ext (by rintro ⟨i,b⟩; simp [moveOrder])

theorem order_graph_move (hv : Function.Involutive rev) (d : BlankOrder rev w r) :
    moveGraph e (sewBlank hv d).adj = (sewBlank hv (moveOrder e f hw hr d)).adj := by
  funext x y
  apply propext
  change (False ∨ ∃ i b, d.old (i,b) = e.symm x ∧ d.old (i,!b) = e.symm y) ↔
    (False ∨ ∃ j b, e (d.old (f.symm j,b)) = x ∧ e (d.old (f.symm j,!b)) = y)
  simp only [false_or,← Equiv.eq_symm_apply]
  constructor
  · rintro ⟨i,b,h,k⟩
    exact ⟨f i,b,by simpa using h,by simpa using k⟩
  · rintro ⟨j,b,h,k⟩
    exact ⟨f.symm j,b,h,k⟩

variable [Fintype S] [Fintype T] [Fintype I] [Fintype J]

include hw hr in
theorem order_reindex (hv : Function.Involutive rev) (F : Graph T → ℝ) :
    orderRead hv w r (fun g => F (moveGraph e g)) = orderRead hv v s F := by
  let E := orderEquiv (rev:=rev) e f hw hr
  by_cases hn : Nonempty (BlankOrder rev w r)
  · have hh := hn.map E
    rw [orderRead,dite_eq_left hn,orderRead,dite_eq_left hh]
    unfold avg
    apply Fintype.sum_equiv E
    intro d
    simp only [uniform,Fintype.card_congr E,order_graph_move e f hw hr]
    rfl
  · have hh : ¬Nonempty (BlankOrder rev v s) := fun h => hn (h.map E.symm)
    rw [orderRead,dite_eq_right hn,orderRead,dite_eq_right hh]
    rfl

#print axioms order_reindex
end Response.ERLower
