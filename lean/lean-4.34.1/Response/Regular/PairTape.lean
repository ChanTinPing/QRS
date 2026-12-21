module

public import Response.Regular.RecordMenu
public import Response.Regular.PrescribedTape
public import Response.Regular.LargeChanges
@[expose] public section

open Finset Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular
variable {Ω S V C : Type} {d : ℕ}

def slotTape (G : Net S V) (T : V × Fin d ≃ S) (m : S → Option C) (v : V) (i : Fin d) :=
  m (G.rev (T (v,i)))

def namedEndpoints {U : Finset V} (F : Finset (Proposal (↥U) d)) (z : ↥F × Bool) :
    V × Fin d := ((proposalEnd F z).1.val,(proposalEnd F z).2)

def MatchesOn {I : Type} (G : Net S V) (T : V × Fin d ≃ S) (m : S → Option C)
    (x : V → Fin d → Option C) (e : I × Bool → V × Fin d) :=
  slotTape G T m = x ∧ ∀ i, G.rev (T (e (i,false))) = T (e (i,true))

def differentInputs {I : Type} (x : V → Fin d → Option C) (e : I × Bool → V × Fin d) :=
  ∀ i, Function.uncurry x (e (i,false)) ≠ Function.uncurry x (e (i,true))

variable [Fintype C] [LinearOrder C] [Fintype V] [DecidableEq V]

def PairTapeBound (t : Finset Ω) (μ : Ω → ℝ) (G : Ω → Net S V) (T : Ω → V × Fin d ≃ S)
    (m : Ω → S → Option C) (p J Q : ℝ) :=
  ∀ {I : Type} [Fintype I] (x : V → Fin d → Option C) (e : I × Bool → V × Fin d),
    Function.Injective e → differentInputs x e →
      eventWeight t μ (fun ω => MatchesOn (G ω) (T ω) (m ω) x e) ≤
      J * (∏ v, starLaw p (x v)) * Q^Fintype.card I

variable {G : Net S V} {m : S → Option C} {h : V → Option C}
    {U : Finset V} {T : V × Fin d ≃ S} {a b : ↥U → C} {F : Finset (Proposal (↥U) d)}

omit [Fintype C] [Fintype V] [DecidableEq V] in
theorem SupportData.exposes (D : SupportData G m h Subtype.val (localSlots T U) a b)
    (E : recorded G m (localSlots T U) a b = F) :
    Function.Injective (namedEndpoints F) ∧
    differentInputs (slotTape G T m) (namedEndpoints F) ∧
    MatchesOn G T m (slotTape G T m) (namedEndpoints F) := by
  subst F
  refine ⟨?_,?_,rfl,fun i => record_pair i.property false⟩
  · intro i j e
    exact D.disjoint_record (Prod.ext (Subtype.ext (congrArg Prod.fst e))
      (congrArg (@Prod.snd V (Fin d)) e))
  · intro i q
    obtain ⟨_,hp,he,_⟩ := mem_filter.mp i.property
    change m (G.rev (localSlots T U (sockL i.val))) =
      m (G.rev (localSlots T U (sockR i.val))) at q
    rw [← he,G.turn] at q
    have c := D.valid.sent (q.symm.trans hp)
    rw [D.src,D.centres] at c
    exact D.diff _ (Option.some.inj c).symm

omit [Fintype V] in
theorem SupportData.tape_menu (D : SupportData G m h Subtype.val (localSlots T U) a b)
    (E : recorded G m (localSlots T U) a b = F) (v : ↥U) (i : Fin d) :
    slotTape G T m v i ∈ inputMenu (a v) (b v) (slotList F v) (recordColour a F v) i :=
  D.menu E v i

end Response.Regular
