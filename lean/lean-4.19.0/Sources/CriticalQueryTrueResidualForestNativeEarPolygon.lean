module

public import CriticalQueryTrueResidualForestNativeEarWeight
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

/-- On a fixed chordless polygon, a simple path leaving along one
direction never changes direction.  The proof uses the previous vertex
to exclude immediate reversal, not ordinary graph degree information. -/
theorem forest_polygon_directed_chain (σ : V≃V) (a b : V) (l : List V)
    (hDir : b=σ a)
    (hN : (a::b::l).Nodup)
    (hC : List.IsChain (fun u v=>v=σ u ∨ v=σ.symm u) (a::b::l)) :
    List.IsChain (fun u v=>v=σ u) (a::b::l) := by
  induction l generalizing a b with
  | nil => simpa using hDir
  | cons c l ih =>
    have hC' := (List.isChain_cons_cons.mp hC).2
    have hNext := (List.isChain_cons_cons.mp hC').1
    have hN' := (List.nodup_cons.mp hN).2
    have hNe : c≠a := by
      intro h
      subst c
      exact (List.nodup_cons.mp hN).1 (by simp)
    have hF : c=σ b := hNext.resolve_right (fun h=>hNe (h.trans (by rw [hDir,Equiv.symm_apply_apply])))
    exact List.isChain_cons_cons.mpr ⟨hDir,ih b c hF hN' hC'⟩

theorem forest_polygon_directed_chain_reverse (σ : V≃V) (a b : V) (l : List V)
    (hDir : b=σ.symm a)
    (hN : (a::b::l).Nodup)
    (hC : List.IsChain (fun u v=>v=σ u ∨ v=σ.symm u) (a::b::l)) :
    List.IsChain (fun u v=>v=σ.symm u) (a::b::l) := by
  apply forest_polygon_directed_chain σ.symm a b l hDir hN
  exact hC.imp (fun _ _ h=>h.symm)

theorem forest_polygon_chain_get (σ : V≃V) (a : V) (l : List V)
    (hC : List.IsChain (fun u v=>v=σ u) (a::l)) (j : ℕ) (hj : j<l.length) :
    l[j]'hj=(σ^[j+1]) a := by
  induction l generalizing a j with
  | nil => simp at hj
  | cons b l ih =>
    obtain ⟨hb,ht⟩ := List.isChain_cons_cons.mp hC
    cases j with
    | zero => exact hb
    | succ j =>
      rw [List.getElem_cons_succ,ih b ht j (by simpa using hj),hb]
      exact (Function.iterate_succ_apply σ (j+1) a).symm

theorem forest_polygon_chain_end (σ : V≃V) (a : V) (l : List V)
    (hC : List.IsChain (fun u v=>v=σ u) (a::l)) :
    (a::l).getLastD a=(σ^[l.length]) a := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨hb,ht⟩ := List.isChain_cons_cons.mp hC
    change (b::l).getLastD a=_
    rw [show (b::l).getLastD a=(b::l).getLastD b from by cases l <;> rfl,
      ih b ht,hb,List.length_cons,Function.iterate_succ_apply]

theorem forest_polygon_directed_endpoints_unique (σ : V≃V) (a : V) (l m : List V)
    (hL : List.IsChain (fun u v=>v=σ u) (a::l))
    (hM : List.IsChain (fun u v=>v=σ u) (a::m))
    (hEnd : (a::l).getLastD a=(a::m).getLastD a)
    (hInj : ∀ i j,i≤max l.length m.length→j≤max l.length m.length→
      (σ^[i]) a=(σ^[j]) a→i=j) :
    l=m := by
  rw [forest_polygon_chain_end σ a l hL,forest_polygon_chain_end σ a m hM] at hEnd
  have hLen := hInj l.length m.length (le_max_left _ _) (le_max_right _ _) hEnd
  apply List.ext_get hLen
  intro j hjL hjM
  change l[j]'hjL=m[j]'hjM
  rw [forest_polygon_chain_get σ a l hL j hjL,forest_polygon_chain_get σ a m hM j hjM]

#print axioms forest_polygon_directed_endpoints_unique
end
end JSP960.CriticalQuery.FixedSample
