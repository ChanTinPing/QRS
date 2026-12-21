module

public import Response.SATGraph.Live
@[expose] public section

/-!
# Recovering old and new public data from the marked graph

The code uses a nominated physical vacancy, one extended public tag
vector, the larger untyped graph and an address-labelled pin transcript.
The matching of requested letters is never put into this code.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

namespace Graph
variable {S T K : Type}

def postmark (e : ((S ⊕ K) ⊕ Unit) ≃ T) (G : Graph S) (u : K → S) :=
  place e (pin (grow G u))

theorem postmark_eq {e : ((S ⊕ K) ⊕ Unit) ≃ T} {G F : Graph S} {u v : K → S}
    (h : postmark e G u = postmark e F v) : G = F ∧ u = v := by
  have h' : grow G u = grow F v := by
    funext x y
    have e' := congrFun (congrFun h (e (Sum.inl x))) (e (Sum.inl y))
    simpa only [postmark,place,e.symm_apply_apply,pin] using e'
  have he : G = F := congrArg old h'
  subst F
  exact ⟨rfl,grow_injective _ h'⟩

end Graph

namespace Slate
open Bipartite
open scoped Slate.SlotEquality
set_option maxHeartbeats 1400000

variable {A D X Γ : Type} [Fintype A] [Fintype X] [Fintype D]
    {n b m H t : ℕ} [NeZero b] {d : ℝ}

theorem tag_expand {X Y : Type} (tag : X → Y) (i : Fin (n+1)) (x : X) (v : Fin n → X) :
    tag ∘ expand i x v = expand i (tag x) (tag ∘ v) := by
  funext j
  rcases split_at i j with rfl|⟨k,rfl⟩ <;> simp

namespace Garden
variable {M : Garden A X D b} (B : M.Safe n m H d)
    (next : Fin (n+1) ↪ Γ) (c : Bool)

abbrev Visit (B : M.Safe n m H d) (Γ : Type) (t : ℕ) :=
  Slot (n+1) b × Film B Γ t × Seen M.q M.tag × (Fin (b+b-1) → Fin H)

def requests (M : Garden A X D b) (a : At b) :
    Batch A X D (b+b-1) where
  μ := M.q
  tag := M.tag
  word := M.omitAt a
  schedule i := ((layout b).symm (puncture b a (Sum.inl i))).2
  times _ _ := rfl

def hand (a : At b) (y : (stage B).Row) (u : Fin (b+b-1) → Fin H) (j : Fin (b+b-1)) :=
  site y.val.2 ((stage B).numbering y) (!(M.requests a).schedule j) (u j)

theorem hand_injective (a : At b) (y : (stage B).Row) : Function.Injective (hand B a y) :=
  fun _ _ h => funext fun j => site_inj _ _ (congrFun h j)

theorem hand_word (a : At b) (y : (stage B).Row) (x : X) (u : Fin (b+b-1) → Fin H) :
    hand B a y u = ((stage B).table y).read (Bipartite.flip ∘ M.omitAt a x) u := rfl

def reinsert (t : ℕ) : Visit B Γ t ↪ Sheet D (Addr Γ A b) (n+1) b t where
  toFun z := (z.1,
    (expand z.1.1 z.2.2.1.val z.2.1.1.val.1,
      Graph.postmark (markedSites z.1.1 (z.1.2,c)) z.2.1.1.val.2
        (hand B (z.1.2,c) z.2.1.1 z.2.2.2)),
    moved next z.1.1 ∘ z.2.1.2)
  inj' := by
    rintro ⟨p,⟨y,s⟩,a,u⟩ ⟨p',⟨y',s'⟩,a',u'⟩ h
    dsimp only at h
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    obtain ⟨he,hs⟩ := Prod.mk.inj h
    obtain ⟨ht,hg⟩ := Prod.mk.inj he
    have hv : (a.val,y.val.1,s) = (a'.val,y'.val.1,s') :=
      send_inj next p.1 (congrArg encode (Prod.ext ht hs))
    obtain ⟨ha,hv⟩ := Prod.mk.inj hv
    obtain ⟨hy,hs⟩ := Prod.mk.inj hv
    obtain ⟨hG,hh⟩ := Graph.postmark_eq hg
    have ea : a = a' := Subtype.ext ha
    have ey : y = y' := Subtype.ext (Prod.ext hy hG)
    subst a'
    subst y'
    subst s'
    rw [hand_injective B (p.2,c) y hh]

end Garden
end Slate

end Response.SATGraph
