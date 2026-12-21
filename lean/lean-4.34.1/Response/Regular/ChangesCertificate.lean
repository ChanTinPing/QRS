module

public import Response.Regular.SupportCover
public import Response.Regular.SupportTail
public import Response.Regular.NearDistance
@[expose] public section

open Finset Real Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular
variable {S V C : Type} {d : ℕ} [LinearOrder C] [Fintype C] [Fintype V] [DecidableEq V]

def localSlots (T : V × Fin d ≃ S) (U : Finset V) (p : ↥U × Fin d) := T (p.1.val,p.2)

omit [Fintype V] [DecidableEq V] [Fintype C] in
theorem support_data {G : Net S V} {m : S → Option C} {h : V → Option C}
    (T : V × Fin d ≃ S) (ht : ∀ p, G.src (T p) = p.1)
    (valid : G.Valid m h) {U : Finset V} (inside : internallySupported G m h U) :
    ∃ a b : ↥U → C, SupportData G m h Subtype.val (localSlots T U) a b ∧
      ∀ i, colourSize a i = (lostPart h U i).card := by
  choose a b hab using fun v : ↥U => inside v v.property
  have ce (v : ↥U) := (hab v).1
  refine ⟨a,b,⟨valid,ce,fun v => (hab v).2.1,fun p => ht _,?_,?_,?_⟩,?_⟩
  · rintro ⟨x,i⟩ ⟨y,j⟩ he
    have e := T.injective he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (@Prod.snd V (Fin d)) e)
  · intro v i hi
    obtain ⟨⟨x,j⟩,rfl⟩ := T.surjective i
    rw [ht] at hi
    exact ⟨j,by unfold localSlots; rw [← hi]⟩
  · intro p hp
    have s := (hab p.1).2.2 (G.rev (localSlots T U p))
      ((G.dst_rev _).trans (ht _)) hp
    obtain ⟨⟨x,j⟩,e⟩ := T.surjective (G.rev (localSlots T U p))
    rw [← e,ht] at s
    exact ⟨(⟨x,s⟩,j),e.symm⟩
  · intro i
    unfold colourSize lostPart
    refine card_bij (fun v _ => v.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
    · intro v hv
      exact mem_filter.mpr ⟨v.property,(ce v).trans (congrArg some (mem_filter.mp hv).2)⟩
    · intro x hx
      obtain ⟨p,q⟩ := mem_filter.mp hx
      exact ⟨⟨x,p⟩,mem_filter.mpr ⟨mem_univ _, Option.some.inj ((ce ⟨x,p⟩).symm.trans q)⟩,rfl⟩

theorem changes_certificate {G : Net S V} {m : S → Option C} {h : V → Option C}
    (T : V × Fin d ≃ S) (ht : ∀ p, G.src (T p) = p.1)
    (valid : G.Valid m h) {A w δ : ℝ} (ha : 0 < A) (hn : 0 < (Fintype.card V:ℝ))
    (hk : 1 ≤ (Fintype.card C:ℝ)) (hv : 6 * δ * A ≤ 1/2)
    (edge : 2 * w * d^2 * Fintype.card V ≤ A * Fintype.card C * log (Fintype.card C))
    {r : ℕ} (bad : ¬ NoLargeChanges G m h (Fintype.card C) δ r) :
    ∃ s ∈ range (Fintype.card V + 1), ∃ U ∈ (univ : Finset V).powersetCard (r+s),
    ∃ a ∈ lightCentres (↥U) C d w (log (Fintype.card C)/2), ∃ b,
      SupportData G m h Subtype.val (localSlots T U) a b ∧
      recorded G m (localSlots T U) a b ∈ coveredProposals a b d := by
  unfold NoLargeChanges at bad
  push Not at bad
  obtain ⟨U,inside,small,big⟩ := bad
  obtain ⟨a,b,D,e⟩ := support_data T ht valid inside
  refine ⟨U.card-r,mem_range.mpr (Nat.lt_succ_of_le
    ((Nat.sub_le _ _).trans (card_le_univ U))),U,mem_powersetCard.mpr
    ⟨subset_univ _,(Nat.add_sub_of_le big.le).symm⟩,a,
    support_light ha hn hk hv edge ?_,b,D,D.covers⟩
  intro i
  rw [e]
  exact small i

end Response.Regular
