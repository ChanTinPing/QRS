module

public import SATEnergyFactoryWordRepair
public import SATEnergyFactoryReservoir
@[expose] public section

/-!
# A genuine repeated-name charge for all ordinary clauses

A repeated name in a displayed clause is paid either by one of the
actual holes, or by the sum of true visible pair-collision indicators.
This works for any completion of the exact fitted graph. Six distinct
ordered pairs would suffice; the proof uses the harmless bound nine.
-/
noncomputable section
open scoped Classical BigOperators Topology
namespace Response.SATModel.EnergyBridge
open Finset Filter Response.ER Response.SATGraph
open Response.SATGraph.Bipartite Response.SATGraph.Slate

variable {I A : Type} [Fintype I] {n m h : ℕ}

def formulaRepeats (f : Formula n m) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => ¬ Function.Injective (fun j => (f i j).1))).card

def actualClausePairScore (rename : I ≃ Ports m) (v : Inventory n m) {l r : I → A}
    {stock : Bool × A → ℕ} (Q : Pairing.Pool Bipartite.flip (col l r) stock) (i : Fin m) : ℝ :=
  ∑ z : Fin 3 × Fin 3, if z.1 = z.2 then 0 else
    physicalOwnerCoincidence (extendRightOwner (fun j => (v (rename j)).1))
      (Sum.inl (rename.symm (i,z.1))) (Sum.inl (rename.symm (i,z.2))) Q

theorem actualClausePairScore_nn (rename : I ≃ Ports m) (v : Inventory n m) {l r : I → A}
    {stock : Bool × A → ℕ} (Q : Pairing.Pool Bipartite.flip (col l r) stock) (i : Fin m) :
    0 ≤ actualClausePairScore rename v Q i := by
  unfold actualClausePairScore physicalOwnerCoincidence
  exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

set_option maxHeartbeats 900000 in
theorem formulaRepeats_le_physical (rename : I ≃ Ports m) (v : Inventory n m) {l r : I → A}
    {stock : Bool × A → ℕ} (Q : Pairing.Pool Bipartite.flip (col l r) stock)
    (G : OpenGraph I h) (hshow : exhibit G = Bipartite.visible l r Q.val)
    (e : Completions (moveGraph rename G)) :
    (formulaRepeats (assemble v e.val) : ℝ) ≤ h + ∑ i, actualClausePairScore rename v Q i := by
  let gaps := (moveGraph rename G).1.val.image Prod.fst
  have hgaps : gaps.card ≤ h := Finset.card_image_le.trans_eq (moveGraph rename G).1.property
  have hpoint (i : Fin m) : (if ¬ Function.Injective (fun j => (assemble v e.val i j).1)
       then (1:ℝ) else 0) ≤ (if i ∈ gaps then 1 else 0) + actualClausePairScore rename v Q i := by
    by_cases hb : ¬ Function.Injective (fun j => (assemble v e.val i j).1)
    · by_cases hh : i ∈ gaps
      · simp only [hb,hh,ite_true]
        exact le_add_of_nonneg_right (actualClausePairScore_nn rename v Q i)
      have hx (j : Fin 3) : rename.symm (i,j) ∉ G.1.val := by
        intro hj
        have hm : (i,j) ∈ (moveGraph rename G).1.val := by
          change (i,j) ∈ G.1.val.map rename.toEmbedding
          exact Finset.mem_map.mpr ⟨rename.symm (i,j),hj,rename.apply_symm_apply (i,j)⟩
        exact hh (Finset.mem_image.mpr ⟨(i,j),hm,rfl⟩)
      obtain ⟨j,k,heq,hjk⟩ := Function.not_injective_iff.mp hb
      have hm (j : Fin 3) : Q.val.mate (Sum.inl (rename.symm (i,j))) =
          Sum.inr (rename.symm (e.val (i,j))) := by
        simpa only [Equiv.apply_symm_apply] using displayed_completion_mate rename l r Q.val
          G hshow e (rename.symm (i,j)) (hx j)
      have hn : ¬ Q.val.Hole (Sum.inl (rename.symm (i,k))) :=
        fun he => hx k ((open_hole_iff_physical_exists l r Q.val G hshow _).mp he)
      rw [ite_eq_left hb,ite_eq_right hh,zero_add]
      have hem : (v (e.val (i,k))).1 = (v (e.val (i,j))).1 := heq.symm
      unfold actualClausePairScore
      have hs := Finset.single_le_sum (s := Finset.univ)
        (f := fun (z : Fin 3 × Fin 3) => if z.1 = z.2 then (0:ℝ) else
          physicalOwnerCoincidence (extendRightOwner (fun j => (v (rename j)).1))
            (Sum.inl (rename.symm (i,z.1))) (Sum.inl (rename.symm (i,z.2))) Q)
        (fun z _ => by unfold physicalOwnerCoincidence; split_ifs <;> norm_num) (Finset.mem_univ (j,k))
      simpa only [Prod.fst,Prod.snd,hjk,ite_false,physicalOwnerCoincidence,hn,hm,
        extendRightOwner,Sum.elim_inr,Equiv.apply_symm_apply,Sum.inr.injEq,hem,ite_true] using hs
    · rw [ite_eq_right hb]
      apply add_nonneg _ (actualClausePairScore_nn rename v Q i)
      split_ifs <;> norm_num
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  have hrep : (∑ i : Fin m, if ¬ Function.Injective (fun j => (assemble v e.val i j).1)
        then (1:ℝ) else 0) = (formulaRepeats (assemble v e.val):ℝ) := by
    rw [← Finset.sum_filter]
    simp [formulaRepeats]
  have hhole : (∑ i : Fin m, if i ∈ gaps then (1:ℝ) else 0) = (gaps.card:ℝ) := by
    rw [← Finset.sum_filter]
    simp
  rw [Finset.sum_add_distrib,hrep,hhole] at hs
  exact hs.trans (add_le_add (Nat.cast_le.mpr hgaps) le_rfl)

variable [Fintype A]

theorem average_clause_pair_score (rename : I ≃ Ports m) (v : Inventory n m) (l r : I → A)
    (stock : Bool × A → ℕ) [Nonempty (Pairing.Pool Bipartite.flip (col l r) stock)]
    (C H D : ℕ) (hgap : H+2<C) (i : Fin m)
    (hH : ∀ b : I, stock (col l r (Sum.inl b)) ≤ H)
    (hC : ∀ b : I, C ≤ Fintype.card (AllColour (col l r) (col l r (Sum.inl b))))
    (hC' : ∀ b : I, C ≤ Fintype.card (FullOpposite flip (col l r) (Sum.inl b)))
    (hdeg : ∀ x : Fin n, (Finset.univ.filter (fun j : I => (v (rename j)).1 = x)).card ≤ D) :
    Probe.avg (Probe.uniform (Pairing.Pool Bipartite.flip (col l r) stock))
      (fun Q => actualClausePairScore rename v Q i) ≤
      9*((H:ℝ)/((C:ℝ)-2)+(2+(max 1 D:ℕ))/(C:ℝ)) := by
  let B := (H:ℝ)/((C:ℝ)-2)+(2+(max 1 D:ℕ))/(C:ℝ)
  have hB : 0 ≤ B := by
    unfold B
    have hc : (2:ℝ) < (C:ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.le_add_left 2 H) hgap)
    exact add_nonneg (div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hc.le)) (by positivity)
  unfold actualClausePairScore
  rw [Probe.avg_sum]
  refine (Finset.sum_le_sum (g := fun _ => B) (fun z _ => ?_)).trans_eq ?_
  · by_cases hz : z.1 = z.2
    · simp only [hz,ite_true,Probe.avg_const]
      exact hB
    · simp only [hz,ite_false]
      refine actual_bipartite_pair_repeat l r (rename.symm (i,z.1)) (rename.symm (i,z.2))
        (fun e => hz (congrArg Prod.snd (rename.symm.injective e))) C H hgap (hH _) (hC _) (hC' _)
        (fun j => (v (rename j)).1) D ?_
      intro x
      exact (congrArg Finset.card (filter_same_decidable _ _ _ _)).le.trans (hdeg x)
  · simp [B,Fintype.card_prod,mul_add]

#print axioms formulaRepeats_le_physical
#print axioms average_clause_pair_score
end Response.SATModel.EnergyBridge
