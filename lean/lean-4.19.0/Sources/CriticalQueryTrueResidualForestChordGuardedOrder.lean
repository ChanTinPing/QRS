module

public import CriticalQueryTrueResidualForestChordOrderedBound
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V X : Type*} [DecidableEq V]

def forestChordGuardedFactor (C : ForestMarkedChart V X) (G : SimpleGraph X)
    (a : V→Option V) (f : V→X) (i : V) : ℝ :=
  if (a i).elim True (fun v=>forestLaterClean G ((C.parent i).map f) (f v) (f i))
    then C.factor none f i else 0

theorem forest_chord_guarded_factor_off
    (C : ForestMarkedChart V X) (G : SimpleGraph X) (a : V→Option V)
    (f : V→X) (i j : V) (x : X)
    (hij : i≠j) (hp : C.parent i≠some j) (ha : a i≠some j) :
    forestChordGuardedFactor C G a (Function.update f j x) i =
      forestChordGuardedFactor C G a f i := by
  unfold forestChordGuardedFactor
  rw [forest_chart_factor_update_off C none f i j x hij hp]
  have hPar : (C.parent i).map (Function.update f j x)=(C.parent i).map f := by
    cases h : C.parent i with
    | none => rfl
    | some k =>
      have hn : k≠j := fun hkj=>hp (hkj ▸ h)
      simp [Function.update_of_ne hn]
  rw [hPar,Function.update_of_ne hij]
  cases h : a i with
  | none => rfl
  | some k =>
    have hn : k≠j := fun hkj=>ha (hkj ▸ h)
    simp [Function.update_of_ne hn]
    rfl

theorem forest_chord_guarded_ordered_bound
    (C : ForestMarkedChart V X) (H : Finset X) (G : SimpleGraph X)
    (T : Finset V) (rank : V→ℕ) (hC : C.Valid H T rank)
    (a : V→Option V) (u : ℝ) (hu : 0≤u) (L : List V) (hL : L.toFinset=T)
    (hDep : L.Pairwise (fun i j=>j≠i ∧ C.parent j≠some i ∧ a j≠some i))
    (ha : ∀ i∈T,a i≠some i)
    (hNonneg : ∀ i∈T,∀ p : Option X, p.elim True (·∈H) →
      ∀ x∈H,0≤C.row i p x)
    (hBound : ∀ i∈T,∀ v,a i=some v → ∀ x∈H,∀ p : Option X, p.elim True (·∈H) →
      (∑ z∈H.filter (forestLaterClean G p x),C.row i p z)≤u)
    (f : V→X) (hf : ∀ i,f i∈H) :
    forestChartIntegrate H L
      (fun g=>(L.map (fun i=>forestChordGuardedFactor C G a g i)).prod) f ≤
        (L.map (fun i=>if (a i).isSome then u else 1)).prod := by
  classical
  let F := fun i : V=> fun g : V→X=>if i∈T then forestChordGuardedFactor C G a g i else 1
  let B := fun i : V=>if i∈T then (if (a i).isSome then u else 1) else (H.card:ℝ)
  have hOut : (fun g=>(L.map (fun i=>forestChordGuardedFactor C G a g i)).prod) =
      (fun g=>(L.map (fun i=>F i g)).prod) := by
    funext g
    congr 1
    apply List.map_congr_left
    intro i hi
    have hT : i∈T := hL ▸ List.mem_toFinset.mpr hi
    simp [F,hT]
  rw [hOut]
  have hOutB : (L.map (fun i=>if (a i).isSome then u else 1)).prod=(L.map B).prod := by
    congr 1
    apply List.map_congr_left
    intro i hi
    have hT : i∈T := hL ▸ List.mem_toFinset.mpr hi
    simp [B,hT]
  rw [hOutB]
  apply forest_chart_ordered_product_bound H F B _ _ _ L _ f hf
  · intro i g hg
    by_cases hi : i∈T
    · simp only [F,hi,ite_true,forestChordGuardedFactor]
      split
      · apply hNonneg i hi _ _ _ (hg i)
        cases he : C.parent i <;> simp [hg]
      · exact le_rfl
    · simp [F,hi]
  · intro i
    by_cases ht : i∈T <;> by_cases h : (a i).isSome <;> simp [B,h,ht,hu]
  · intro i g hg
    by_cases hi : i∈T
    · have hpi : C.parent i≠some i := fun he=>(Nat.lt_irrefl _) (hC.1 i hi i he).2
      cases he : C.parent i with
      | none =>
        cases hv : a i with
        | none =>
          simpa [F,B,hi,forestChordGuardedFactor,ForestMarkedChart.factor,he,hv] using
            (hC.2 i hi none trivial).le
        | some v =>
          have hvi : v≠i := fun h=>ha i hi (h ▸ hv)
          simp only [F,B,hi,ite_true,forestChordGuardedFactor,ForestMarkedChart.factor,he,hv,
            Option.elim_none,Option.map_none,Option.elim_some,Option.isSome_some,
            Function.update_self,Function.update_of_ne hvi]
          rw [←sum_filter]
          exact hBound i hi v hv (g v) (hg v) none trivial
      | some p =>
        have hpi : p≠i := fun h=>hpi (h ▸ he)
        cases hv : a i with
        | none =>
          simpa [F,B,hi,forestChordGuardedFactor,ForestMarkedChart.factor,he,hv,Function.update_of_ne hpi] using
            (hC.2 i hi (some (g p)) (hg p)).le
        | some v =>
          have hvi : v≠i := fun h=>ha i hi (h ▸ hv)
          simp only [F,B,hi,ite_true,forestChordGuardedFactor,ForestMarkedChart.factor,he,hv,
            Option.map_some,Option.elim_some,Option.isSome_some,Function.update_self,Function.update_of_ne hvi,Function.update_of_ne hpi]
          rw [←sum_filter]
          simpa [Option.map,Function.update_of_ne hpi] using
            hBound i hi v hv (g v) (hg v) (some (g p)) (hg p)
    · simp [F,B,hi]
  · exact hDep.imp (fun {i j} h g x=>by
      by_cases hj : j∈T
      · simpa [F,hj] using forest_chord_guarded_factor_off C G a g j i x h.1 h.2.1 h.2.2
      · simp [F,hj])
end
end JSP960.CriticalQuery.FixedSample
