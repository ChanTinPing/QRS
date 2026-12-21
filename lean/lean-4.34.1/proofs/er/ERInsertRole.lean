module

public import ERPrefixPrice
public import Response.SATGraph.Roles
@[expose] public section

/-! The designated macro may occupy any position. Its ports are
renumbered by a fixed bijection independent of the words. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {n l k : ℕ} {A : Type}

def rolePairs (X : Type) (j : Fin (n+1)) : (Fin n × X) ⊕ X ≃ Fin (n+1) × X :=
  Equiv.ofBijective (Sum.elim (fun a => (Slate.skip j a.1,a.2)) (fun x => (j,x))) (by
    constructor
    · rintro (⟨a,u⟩|u) (⟨b,v⟩|v) h
      · have h₁ : a = b := Slate.skip_inj j (congrArg Prod.fst h)
        have h₂ : u = v := congrArg Prod.snd h
        rw [h₁,h₂]
      · exact (Slate.skip_ne j a (congrArg Prod.fst h)).elim
      · exact (Slate.skip_ne j b (congrArg Prod.fst h.symm)).elim
      · exact congrArg Sum.inr (show u = v from congrArg Prod.snd h)
    · rintro ⟨i,u⟩
      rcases Slate.split_at j i with rfl | ⟨a,rfl⟩
      · exact ⟨.inr u,rfl⟩
      · exact ⟨.inl (a,u),rfl⟩)

def address (l n : ℕ) : Fin n × Slots (B l) ≃ Slots (n*B l) :=
  (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr finProdFinEquiv (Equiv.refl Bool))

def insertAt (l : ℕ) (j : Fin (n+1)) : Slots (n*B l) ⊕ W l ≃ Slots ((n+1)*B l) :=
  ((Equiv.sumCongr (address l n).symm (portLayout l).symm).trans
    (rolePairs _ j)).trans (address l (n+1))

theorem insert_label (x : Input l A k (n+1)) (j : Fin (n+1))
    (p : Slots (n*B l) ⊕ W l) :
    labels x (insertAt l j p) =
      Sum.elim (labels (Slate.take j x)) (starTags (x j).2) p := by
  let z := rolePairs _ j (Equiv.sumCongr (address l n).symm (portLayout l).symm p)
  change ((x ((address l (n+1)).symm (address l (n+1) z)).1).2
    ((address l (n+1)).symm (address l (n+1) z)).2).tag = _
  rw [Equiv.symm_apply_apply]
  cases p <;> rfl

end Response.ERLower.Macro
