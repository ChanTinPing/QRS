module

public import ZigzagTagOverlap
public import ZigzagContactWindow
@[expose] public section

/-! Counting two-point contacts where at least one of the retained
labels uses a forced edge. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {n b : ℕ}

def labelsAtEdge (e : Fin n × Fin n) (b : ℕ) : Finset (Label n b) :=
  univ.filter (fun s => e ∈ inside s.val)

theorem labelsAtEdge_card (e : Fin n × Fin n) (he : e ∈ ER.pairs n) (hb : 2 ≤ b) :
    (labelsAtEdge e b).card = (n-2).choose (b-2) := by
  have lt : e.1 < e.2 := (mem_filter.mp he).2
  let P : Finset (Fin n) := {e.1,e.2}
  have pcard : P.card = 2 := card_pair (ne_of_lt lt)
  have count := containing_card (b:=b) (subset_univ P) (show P.card ≤ b by rwa [pcard])
  rw [card_univ,Fintype.card_fin,pcard] at count
  rw [← count]
  have eq (S : Finset (Fin n)) : P ⊆ S ↔ e ∈ inside S := by
    rw [inside,mem_filter,mem_product]
    simp only [lt,and_true,P,insert_subset_iff,singleton_subset_iff]
  apply card_bij (fun s _ => s.val)
  · intro s hs
    exact (@Finset.mem_filter _ _ (fun S => Classical.decEq (Fin n) |> fun d => @Finset.instDecidableLE (Fin n) d P S) _ _).mpr
      ⟨s.property,(eq s.val).mpr (mem_filter.mp hs).2⟩
  · intro _ _ _ _ eq
    exact Subtype.ext eq
  · intro S h
    obtain ⟨hS,hp⟩ := (@Finset.mem_filter _ _ (fun S => Classical.decEq (Fin n) |> fun d => @Finset.instDecidableLE (Fin n) d P S) _ _).mp h
    exact ⟨⟨S,hS⟩,mem_filter.mpr ⟨mem_univ _,(eq S).mp hp⟩,rfl⟩

theorem labels_touch_card (R : ER.Edges n) (legal : R ⊆ ER.pairs n) (hb : 2 ≤ b) :
    ((univ : Finset (Label n b)).filter (fun s => ¬ Disjoint (inside s.val) R)).card ≤
      R.card*(n-2).choose (b-2) := by
  have sub : (univ : Finset (Label n b)).filter (fun s => ¬ Disjoint (inside s.val) R) ⊆
      R.biUnion (fun e => labelsAtEdge e b) := by
    intro s hs
    obtain ⟨e,he,hR⟩ := not_disjoint_iff.mp (mem_filter.mp hs).2
    exact mem_biUnion.mpr ⟨e,hR,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans_eq ?_)
  rw [sum_congr rfl (fun e he => labelsAtEdge_card e (legal he) hb),sum_const,nsmul_eq_mul,Nat.cast_id]

theorem contact_card (s : Label n b) (hb : 2 ≤ b) : (overlapNeighbors 2 s).card ≤
    b.choose 2*(n-2).choose (b-2) := by
  have sub : overlapNeighbors 2 s ⊆ (inside s.val).biUnion (fun e => labelsAtEdge e b) := by
    intro t ht
    have h := (mem_filter.mp ht).2.2
    have pos : 0 < (inside (s.val ∩ t.val)).card := by rw [inside_size]; exact Nat.choose_pos h
    obtain ⟨e,he⟩ := card_pos.mp pos
    rw [inside_inter,mem_inter] at he
    exact mem_biUnion.mpr ⟨e,he.1,mem_filter.mpr ⟨mem_univ _,he.2⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans_eq ?_)
  rw [sum_congr rfl (fun e he => labelsAtEdge_card e (inside_subset _ he) hb),sum_const,nsmul_eq_mul,Nat.cast_id,
    inside_size,(mem_powersetCard.mp s.property).2]

theorem incident_choose_ratio {n b : ℕ} (hb : 2 ≤ b) (hn : b ≤ n) :
    (((n-2).choose (b-2):ℕ):ℝ)/(n.choose b:ℝ) = (b:ℝ)*(b-1)/((n:ℝ)*(n-1)) := by
  have choose := Nat.choose_mul (n:=n) hb
  have e := congrArg (fun m : ℕ => (m:ℝ)) choose
  push_cast at e
  rw [Nat.cast_choose_two,Nat.cast_choose_two] at e
  have p : 0 < (n.choose b:ℝ) := by exact_mod_cast Nat.choose_pos hn
  have n0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have n1 : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  rw [div_eq_div_iff p.ne' (mul_pos n0 n1).ne']
  linarith only [e]

end Response.Zigzag.Replica.FibreRepair
