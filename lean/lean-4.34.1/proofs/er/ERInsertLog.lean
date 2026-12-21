module

public import ERInsertRole
public import ERFullRecord
@[expose] public section

/-! Injectivity at a fixed role permits anonymizing the insertion by
entropy concavity. No public copy of the role appears in the record. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

abbrev Insertion (l : ℕ) (A : Type) (n t : ℕ) :=
  Z l × SingleStage.AddLog (Fin n → Z l) (Slots (n*B l)) A (2*B l) t

variable {l n t : ℕ} {A : Type} (j : Fin (n+1))

def place (x : Insertion l A n t) : FullLog l A (n+1) t :=
  ((Slate.expand j x.1 x.2.1,some (pinMove (insertAt l j) ∘ x.2.2.1)),
    moveGraph (insertAt l j) x.2.2.2)

theorem place_inj : Function.Injective (place (A:=A) (t:=t) (l:=l) j) := by
  rintro ⟨i,z,u,g⟩ ⟨i',z',u',g'⟩ eq
  have tags : Slate.expand j i z = Slate.expand j i' z' := congrArg (fun x => x.1.1) eq
  have pins : some (pinMove (insertAt l j) ∘ u) = some (pinMove (insertAt l j) ∘ u') :=
    congrArg (fun x => x.1.2) eq
  have graphs : moveGraph (insertAt l j) g = moveGraph (insertAt l j) g' := congrArg Prod.snd eq
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simpa only [Slate.head] using congrFun tags j
  · funext a
    simpa only [Slate.tail] using congrFun tags (Slate.skip j a)
  · funext a
    have e := congrFun (Option.some.inj pins) a
    simp only [Function.comp_apply,pinMove,Prod.mk.injEq,Equiv.apply_eq_iff_eq,
      Sum.inl.injEq] at e
    exact Prod.ext (Prod.ext e.1.1 e.1.2) e.2
  · funext x y
    simpa only [moveGraph,Equiv.symm_apply_apply] using
      congrFun (congrFun graphs (insertAt l j x)) (insertAt l j y)

variable [Fintype A]

def unnamed (p : Probe.Law (Insertion l A n t)) :=
  SATGraph.mix (uniform (Fin (n+1))) (fun j => push p (place j))

theorem forget_role (p : Probe.Law (Insertion l A n t)) : entropy p ≤ entropy (unnamed p) := by
  unfold unnamed
  refine le_trans (le_of_eq ?_) (entropy_mix (uniform (Fin (n+1))) (fun j => push p (place j)))
  simp_rw [fun j => entropy_push_eq p (place j) (fun _ _ _ _ eq => place_inj j eq)]
  rw [avg_const]

#print axioms forget_role
end Response.ERLower.Macro
