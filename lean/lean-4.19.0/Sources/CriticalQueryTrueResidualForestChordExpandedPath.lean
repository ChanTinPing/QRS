module

public import CriticalQueryTrueResidualForestChordPieceMarginal
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V X : Type*} [DecidableEq V]

omit [DecidableEq V] in
def forestTraceWeight (A : ForestMarkedChart V X) (f : V→X) :
    Option X→List V→ℝ
  | _, [] => 1
  | p, v::r => A.row v p (f v)*forestTraceWeight A f (some (f v)) r

theorem forest_chart_integrate_congr_invariant (H : Finset X) (J : List V)
    (A B : (V→X)→ℝ) (P : (V→X)→Prop)
    (hEq : ∀ f,P f → A f=B f)
    (hP : ∀ v∈J,∀ f z,z∈H → P f → P (Function.update f v z))
    (f : V→X) (hf : P f) :
    forestChartIntegrate H J A f=forestChartIntegrate H J B f := by
  induction J generalizing A B with
  | nil => exact hEq f hf
  | cons v J ih =>
    rw [forestChartIntegrate,forestChartIntegrate]
    apply ih
    · intro f hf
      exact sum_congr rfl (fun z hz=>hEq _ (hP v List.mem_cons_self f z hz hf))
    · exact fun v hv=>hP v (List.mem_cons_of_mem _ hv)

theorem forest_chart_integrate_const_mul (H : Finset X) (J : List V)
    (A : (V→X)→ℝ) (c : ℝ) (f : V→X) :
    forestChartIntegrate H J (fun g=>c*A g) f=c*forestChartIntegrate H J A f := by
  have he : (fun g=>c*A g)=(fun g=>A g*c) := funext (fun g=>mul_comm _ _)
  rw [he,forest_chart_integrate_mul_right H J A (fun _=>c) (fun _ _ _ _=>rfl),mul_comm]

/-- Re-expand a compressed ancestral step into literal one-step rows.
The internal physical vertices are integrated, once each, leaving the
original recipient label pinned. -/
theorem forest_chart_path_expand_internal (A : ForestMarkedChart V X) (H : Finset X)
    (s : List V) (v : V) (hs : s.Nodup) (hv : v∉s)
    (p : Option X) (f : V→X) :
    forestChartIntegrate H s.reverse (fun g=>forestTraceWeight A g p (s++[v])) f =
      forestChartPathRow A H (s++[v]) p (f v) := by
  induction s generalizing p f with
  | nil => simp [forestChartIntegrate,forestTraceWeight,forestChartPathRow]
  | cons u s ih =>
    obtain ⟨hu,hs⟩ := List.nodup_cons.mp hs
    have hvu : v≠u := fun h=>hv (List.mem_cons.mpr (Or.inl h))
    have hv' : v∉s := fun h=>hv (List.mem_cons_of_mem _ h)
    rw [List.reverse_cons,forest_chart_integrate_append,forestChartIntegrate]
    change (∑ z∈H,forestChartIntegrate H s.reverse
        (fun g=>forestTraceWeight A g p (u::(s++[v]))) (Function.update f u z)) =
      forestChartPathRow A H (u::(s++[v])) p (f v)
    have hR : (∑ z∈H,A.row u p z*forestChartPathRow A H (s++[v]) (some z) (f v)) =
        forestChartPathRow A H (u::(s++[v])) p (f v) := by
      cases s <;> simp only [List.nil_append,List.cons_append,forestChartPathRow]
    rw [←hR]
    apply sum_congr rfl
    intro z hz
    have he : forestChartIntegrate H s.reverse
        (fun g=>forestTraceWeight A g p (u::(s++[v]))) (Function.update f u z) =
        forestChartIntegrate H s.reverse
          (fun g=>A.row u p z*forestTraceWeight A g (some z) (s++[v])) (Function.update f u z) := by
      apply forest_chart_integrate_congr_invariant H s.reverse _ _ (fun g=>g u=z)
      · intro g hg
        rw [forestTraceWeight,hg]
      · intro w hw g y hy hg
        have huw : u≠w := fun e=>hu (e ▸ List.mem_reverse.mp hw)
        rw [Function.update_of_ne huw,hg]
      · exact Function.update_self _ _ _
    rw [he,forest_chart_integrate_const_mul,ih hs hv',Function.update_of_ne hvu]

theorem forest_chart_trace_drop_last (A C : ForestMarkedChart V X) (H : Finset X)
    (T : Finset V) (w : V→List V) (h : A.Traces C H T w) (i : V) (hi : i∈T) :
    (w i).dropLast++[i]=w i ∧ (w i).dropLast.Nodup ∧
      (∀ v∈(w i).dropLast,v∉T) := by
  classical
  obtain ⟨hN,hne,hPath,_⟩ := h.1 i hi
  have he' := List.dropLast_append_getLast hne
  have hLast := (forest_chart_chain_snoc A (C.parent i) (some i) (w i).dropLast ((w i).getLast hne)).mp
    (he'.symm ▸ hPath)
  have hEnd := Option.some.inj hLast.2
  have he : (w i).dropLast++[i]=w i := (congrArg (fun z=>(w i).dropLast++[z]) hEnd).trans he'
  have hNd := List.nodup_append'.mp (he.symm ▸ hN)
  refine ⟨he,hNd.1,?_⟩
  intro v hv hvt
  by_cases e : v=i
  · subst v
    exact hNd.2.2 hv List.mem_cons_self
  · have hMem : v∈w i := he ▸ List.mem_append.mpr (Or.inl hv)
    have hMem' := forest_chart_chain_terminal_mem A _ (w v) v (h.1 v hvt).2.1 (h.1 v hvt).2.2.1
    exact h.2 i hi v hvt (Ne.symm e) hMem hMem'

/-- A still-kept connector is exactly the integral of its original
one-step rows, with the outside piece products and all marker tests
unchanged. This is what makes parent-first local exposure legal inside
a piece after the long cuts. -/
theorem forest_chart_cut_expand_keep (A C : ForestMarkedChart V X) (H : Finset X)
    (T J : Finset V) (w : V→List V) (hTrace : A.Traces C H T w)
    (rank : V→ℕ) (hC : C.Valid H T rank)
    (μ : V→X→ℝ) (i a : V) (hi : i∈T) (hiJ : i∉J) (hPar : C.parent i=some a)
    (p : Option X) (Q : (V→X)→ℝ) (hQ : ∀ f g,(∀ j∈T,f j=g j) → Q f=Q g)
    (f : V→X) :
    let B := C.cut J μ
    forestChartIntegrate H (w i).dropLast.reverse
      (fun g=>forestTraceWeight A g (some (g a)) (w i) *
        (Q g*∏ j∈T.erase i,B.factor p g j)) f =
      forestChartWeighted B T p Q f := by
  classical
  dsimp only
  let B := C.cut J μ
  have ha := (hC.1 i hi a hPar).1
  obtain ⟨hWord,hN,hOff⟩ := forest_chart_trace_drop_last A C H T w hTrace i hi
  let R := fun g=>Q g*∏ j∈T.erase i,B.factor p g j
  have hSupport : ∀ x∈(w i).dropLast.reverse, x∉T := fun x hx=>hOff x (List.mem_reverse.mp hx)
  have hOffR : ∀ v∈(w i).dropLast.reverse,∀ g z,R (Function.update g v z)=R g := by
    intro v hv g z
    have hNv := hSupport v hv
    have he (j : V) (hj : j∈T) : j≠v := fun e=>hNv (e ▸ hj)
    unfold R
    rw [hQ _ _ (fun j hj=>Function.update_of_ne (he j hj) _ _)]
    congr 1
    apply prod_congr rfl
    intro j hj
    have hj' := (mem_erase.mp hj).2
    have hvPar : B.parent j≠some v := by
      intro he
      change (if j∈J then none else C.parent j)=some v at he
      by_cases hJ : j∈J
      · simp [hJ] at he
      · rw [ite_eq_right hJ] at he
        exact hNv (hC.1 j hj' v he).1
    exact forest_chart_factor_update_off B p g j v z (he j hj') hvPar
  change forestChartIntegrate H (w i).dropLast.reverse
      (fun g=>forestTraceWeight A g (some (g a)) (w i)*R g) f = _
  rw [forest_chart_integrate_mul_right H _ _ R hOffR]
  have hFix : forestChartIntegrate H (w i).dropLast.reverse
        (fun g=>forestTraceWeight A g (some (g a)) (w i)) f =
      forestChartIntegrate H (w i).dropLast.reverse
        (fun g=>forestTraceWeight A g (some (f a)) (w i)) f := by
    apply forest_chart_integrate_congr_invariant H _ _ _ (fun g=>g a=f a)
    · intro g hg
      rw [hg]
    · intro v hv g z hz hg
      have he : a≠v := fun he=>hSupport v hv (he ▸ ha)
      rw [Function.update_of_ne he,hg]
    · rfl
  rw [hFix]
  have hEnd : i∉(w i).dropLast := fun h=>hOff i h hi
  have hh := forest_chart_path_expand_internal A H (w i).dropLast i hN hEnd (some (f a)) f
  rw [hWord] at hh
  rw [hh,←(hTrace.1 i hi).2.2.2]
  change C.row i (some (f a)) (f i) * R f=_
  have he : C.row i (some (f a)) (f i)=B.factor p f i := by
    rw [forest_chart_cut_factor_out C J μ p f i hiJ]
    unfold ForestMarkedChart.factor
    rw [hPar]
    rfl
  rw [he]
  unfold forestChartWeighted R
  rw [←Finset.prod_erase_mul _ _ hi]
  ring

end
end JSP960.CriticalQuery.FixedSample

