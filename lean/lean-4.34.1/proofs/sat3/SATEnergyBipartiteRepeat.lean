module

public import SATEnergyPairRepeat
public import SATEnergyPhysicalFactory
@[expose] public section

/-!
# Repeated ordinary variable names in a bipartite typed pairing

Left ports do not point to any other left port. Extend the right owner
map by individual left-socket names, not by a common dummy name (that
would create a spurious large degree). The physical mate and actual
displayed completion agree on every visible fitted socket.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Response.ER Response.SATGraph

variable {L R A V : Type}

def extendRightOwner (own : R → V) : L ⊕ R → L ⊕ V :=
  Sum.elim Sum.inl (fun r => Sum.inr (own r))

theorem leftMate_ne_left (l : L → A) (r : R → A)
    (P : Pairing Bipartite.flip (Bipartite.col l r)) {x y : L} (hne : x ≠ y) :
    P.mate (Sum.inl x) ≠ Sum.inl y := by
  intro he
  by_cases hh : P.Hole (Sum.inl x)
  · rw [P.mate_hole hh] at he
    exact hne (Sum.inl.inj he)
  · have hc := congrArg Prod.fst (P.typed (P.adj_mate hh))
    rw [he] at hc
    change false = true at hc
    contradiction

theorem leftFlip_ne (l : L → A) (r : R → A) (x : L) :
    Bipartite.flip (Bipartite.col l r (Sum.inl x)) ≠ Bipartite.col l r (Sum.inl x) := by
  intro he
  have hn := congrArg Prod.fst he
  change true = false at hn
  contradiction

theorem extendRightOwner_degree [Fintype L] [Fintype R]
    (own : R → V) (d : ℕ)
    (hdeg : ∀ v, (Finset.univ.filter (fun r => own r = v)).card ≤ d)
    (z : L ⊕ V) :
    (Finset.univ.filter (fun s => extendRightOwner own s = z)).card ≤ max 1 d := by
  cases z with
  | inl a =>
    have h : (Finset.univ.filter (fun s => extendRightOwner own s = Sum.inl a)) =
        {Sum.inl a} := by
      ext s
      rw [Finset.mem_filter]
      simp only [mem_univ,true_and]
      cases s <;> simp [extendRightOwner]
    rw [h,Finset.card_singleton]
    exact le_max_left _ _
  | inr v =>
    let e : R ↪ L ⊕ R := ⟨Sum.inr,Sum.inr_injective⟩
    have h : (Finset.univ.filter (fun s => extendRightOwner own s = Sum.inr v)) =
        (Finset.univ.filter (fun r => own r = v)).map e := by
      ext s
      rw [Finset.mem_filter,Finset.mem_map]
      simp only [mem_univ,true_and]
      cases s <;> simp [extendRightOwner,e]
    rw [h,Finset.card_map]
    exact (hdeg v).trans (le_max_right _ _)

theorem card_same_fintype {B : Type} (F G : Fintype B) : @Fintype.card B F = @Fintype.card B G :=
  congrArg (fun T : Fintype B => @Fintype.card B T) (Subsingleton.elim F G)

theorem filter_same_decidable {B : Type} (p : B → Prop) (D E : DecidablePred p) (s : Finset B) :
    @Finset.filter B p D s = @Finset.filter B p E s := by
  ext t
  simp only [Finset.mem_filter]

variable [Fintype L] [Fintype R] [Fintype A]

set_option maxHeartbeats 700000 in
theorem actual_bipartite_pair_repeat (l : L → A) (r : R → A)
    {stock : Bool × A → ℕ} [Nonempty (Pairing.Pool Bipartite.flip (Bipartite.col l r) stock)]
    (a b : L) (hab : a ≠ b)
    (C H : ℕ) (hgap : H+2 < C) (hH : stock (Bipartite.col l r (Sum.inl b)) ≤ H)
    (hC : C ≤ Fintype.card (AllColour (Bipartite.col l r) (Bipartite.col l r (Sum.inl b))))
    (hC' : C ≤ Fintype.card (FullOpposite Bipartite.flip (Bipartite.col l r) (Sum.inl b)))
    (own : R → V) (d : ℕ)
    (hdeg : ∀ v, (Finset.univ.filter (fun r => own r = v)).card ≤ d) :
    Probe.avg (Probe.uniform (Pairing.Pool Bipartite.flip (Bipartite.col l r) stock))
      (physicalOwnerCoincidence (extendRightOwner own) (Sum.inl a) (Sum.inl b)) ≤
      (H:ℝ)/((C:ℝ)-2) + (2+(max 1 d:ℕ))/(C:ℝ) := by
  refine actual_two_sources_repeat (stock := stock) _ _ (fun he => hab (Sum.inl.inj he))
    (fun Q => leftMate_ne_left l r Q.val hab) (leftFlip_ne l r b)
    C H hgap hH ?_ ?_ (extendRightOwner own) (max 1 d) ?_
  · exact hC.trans_eq (card_same_fintype _ _)
  · exact hC'.trans_eq (card_same_fintype _ _)
  · intro z
    refine le_trans ?_ (extendRightOwner_degree (L := L) own d hdeg z)
    exact le_of_eq (congrArg Finset.card (filter_same_decidable _ _ _ _))

variable {I : Type} [Fintype I] {h : ℕ}

omit [Fintype A] in
theorem displayed_completion_mate (rename : I ≃ L)
    (l r : I → A) (P : Pairing Bipartite.flip (Bipartite.col l r))
    (G : OpenGraph I h) (hshow : exhibit G = Bipartite.visible l r P)
    (e : Completions (moveGraph rename G)) (x : I) (hx : x ∉ G.1.val) :
    P.mate (Sum.inl x) = Sum.inr (rename.symm (e.val (rename x))) := by
  let a : Used G.1 := ⟨x,hx⟩
  let b : Used (moveGraph rename G).1 := moveUsed rename G.1 a
  have hadj : (Sum.inl x,Sum.inr (G.2 a)) ∈ exhibit G := ⟨a,rfl⟩
  rw [hshow] at hadj
  rw [P.mate_of_adj hadj.1]
  have hr : e.val (rename x) = rename (G.2 a) :=
    (restrict_eq (moveGraph rename G) e b).trans (move_edge rename G a)
  rw [hr,Equiv.symm_apply_apply]

#print axioms leftMate_ne_left
#print axioms actual_bipartite_pair_repeat
#print axioms displayed_completion_mate
end Response.SATModel.EnergyBridge
