module

public import CriticalQueryTrueResidualForestChordManyConnectors
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V X : Type*} [DecidableEq V]

omit [DecidableEq V] in
private theorem forest_trace_weight_congr_labels (A : ForestMarkedChart V X) (f g : V→X)
    (p : Option X) (w : List V) (h : ∀ i∈w,f i=g i) :
    forestTraceWeight A f p w=forestTraceWeight A g p w := by
  induction w generalizing p with
  | nil => rfl
  | cons i w ih =>
    rw [forestTraceWeight,forestTraceWeight,h i List.mem_cons_self]
    rw [ih (some (g i)) (fun j hj=>h j (List.mem_cons_of_mem _ hj))]

def forestCutExpansionSlots (C : ForestMarkedChart V X) (J : Finset V) (w : V→List V)
    (i : V) : List V :=
  if i∈J ∨ C.parent i=none then [] else (w i).dropLast.reverse

def forestCutExpansionFactor (A C : ForestMarkedChart V X) (J : Finset V)
    (μ : V→X→ℝ) (w : V→List V) (f : V→X) (i : V) : ℝ :=
  if i∈J then μ i (f i) else
    match C.parent i with
    | none => C.row i none (f i)
    | some a => forestTraceWeight A f (some (f a)) (w i)

/-- All retained ancestral connectors are simultaneously re-expanded.
The internal labels are pairwise disjoint. Fixed endpoint labels and
marker tests are untouched. -/
theorem forest_chart_cut_expand_all (A C : ForestMarkedChart V X) (H : Finset X)
    (T J : Finset V) (w : V→List V) (hTrace : A.Traces C H T w)
    (rank : V→ℕ) (hC : C.Valid H T rank) (μ : V→X→ℝ)
    (B : List V) (hB : B.Nodup) (hBset : B.toFinset=T)
    (Q : (V→X)→ℝ) (hQ : ∀ f g,(∀ j∈T,f j=g j) → Q f=Q g) (f : V→X) :
    forestChartIntegrate H (B.flatMap (forestCutExpansionSlots C J w))
      (fun g=>Q g*(B.map (forestCutExpansionFactor A C J μ w g)).prod) f =
      Q f*(B.map (fun i=>(C.cut J μ).factor none f i)).prod := by
  classical
  let L := forestCutExpansionSlots C J w
  let W := fun i g=>forestCutExpansionFactor A C J μ w g i
  have hT : ∀ i∈B,i∈T := fun i hi=>hBset ▸ List.mem_toFinset.mpr hi
  have hSlot (i : V) (hi : i∈B) (v : V) (hv : v∈L i) : v∈w i ∧ v∉T := by
    have hh : v∈(w i).dropLast := by
      by_cases hJ : i∈J ∨ C.parent i=none
      · simp [L,forestCutExpansionSlots,hJ] at hv
      · exact List.mem_reverse.mp (by simpa [L,forestCutExpansionSlots,hJ] using hv)
    obtain ⟨hE,_,hOff⟩:=forest_chart_trace_drop_last A C H T w hTrace i (hT i hi)
    exact ⟨hE ▸ List.mem_append.mpr (Or.inl hh),hOff v hh⟩
  have hD : B.Pairwise (fun i j=>List.Disjoint (L i) (L j)) := by
    refine (List.Pairwise.and_mem.mp hB).imp ?_
    intro i j h
    exact fun v hv hw=>hTrace.2 i (hT i h.1) j (hT j h.2.1) h.2.2
      (hSlot i h.1 v hv).1 (hSlot j h.2.1 v hw).1
  change forestChartIntegrate H (B.flatMap L) (fun g=>Q g*(B.map (fun i=>W i g)).prod) f = _
  rw [forest_integrate_many_connector_blocks H L W Q B hD _ hB _]
  · congr 2
    apply List.map_congr_left
    intro i hi
    by_cases hj : i∈J
    · simp [L,W,forestCutExpansionSlots,forestCutExpansionFactor,hj,forestChartIntegrate,
        forest_chart_cut_factor_in C J μ none f i hj]
    · cases hp : C.parent i with
      | none =>
        rw [forest_chart_cut_factor_out C J μ none f i hj]
        simp [L,W,forestCutExpansionSlots,forestCutExpansionFactor,hj,hp,forestChartIntegrate,
          ForestMarkedChart.factor]
      | some a =>
        simp only [L,W,forestCutExpansionSlots,forestCutExpansionFactor,hj,hp,Option.some_ne_none,
          or_self,ite_false]
        rw [forest_chart_cut_factor_out C J μ none f i hj,ForestMarkedChart.factor,hp]
        obtain ⟨hE,hN,hOff⟩:=forest_chart_trace_drop_last A C H T w hTrace i (hT i hi)
        have ha := (hC.1 i (hT i hi) a hp).1
        have hPin : forestChartIntegrate H (w i).dropLast.reverse
              (fun g=>forestTraceWeight A g (some (g a)) (w i)) f =
            forestChartIntegrate H (w i).dropLast.reverse
              (fun g=>forestTraceWeight A g (some (f a)) (w i)) f := by
          apply forest_chart_integrate_congr_invariant H _ _ _ (fun g=>g a=f a)
          · intro g hg; rw [hg]
          · intro j hj g y _ hg
            have hn : a≠j := fun he=>hOff j (List.mem_reverse.mp hj) (he ▸ ha)
            rw [Function.update_of_ne hn,hg]
          · rfl
        rw [hPin]
        have hn : i∉(w i).dropLast := fun hi'=>hOff i hi' (hT i hi)
        have hh := forest_chart_path_expand_internal A H (w i).dropLast i hN hn (some (f a)) f
        rw [hE] at hh
        rw [hh,(hTrace.1 i (hT i hi)).2.2.2]
        rfl
  · intro i hi j hj hij v hv g z
    have ⟨hw,hOff⟩ := hSlot j hj v hv
    have hiV : i≠v := fun h=>hOff (h ▸ hT i hi)
    by_cases hj' : i∈J
    · simp [W,forestCutExpansionFactor,hj',Function.update_of_ne hiV]
    · cases hp : C.parent i with
      | none => simp [W,forestCutExpansionFactor,hj',hp,Function.update_of_ne hiV]
      | some k =>
        have hk := (hC.1 i (hT i hi) k hp).1
        have hkv : k≠v := fun h=>hOff (h ▸ hk)
        simp only [W,forestCutExpansionFactor,hj',ite_false,hp,Function.update_of_ne hkv]
        apply forest_trace_weight_congr_labels
        intro y hy
        have hne : y≠v := fun h=>hTrace.2 i (hT i hi) j (hT j hj) hij hy (h ▸ hw)
        exact Function.update_of_ne hne _ _
  · intro i hi v hv g z
    apply hQ
    intro j hj
    have hne : j≠v := fun he=>(hSlot i hi v hv).2 (he ▸ hj)
    exact Function.update_of_ne hne _ _
end
end JSP960.CriticalQuery.FixedSample
