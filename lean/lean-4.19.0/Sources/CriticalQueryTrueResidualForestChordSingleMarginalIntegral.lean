module

public import CriticalQueryTrueResidualForestChordSingleMargAux
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V X : Type*} [DecidableEq V]

/-- A chart's marginal field is its actual one-coordinate integral.
Under leaf removal and unary convolution the field is unchanged. -/
theorem forest_chart_pin_marginal (C : ForestMarkedChart V X) (H : Finset X)
    (S : Finset V) (r : V→ℕ) (hC : C.Valid H S r)
    (p : Option X) (hp : p.elim True (·∈H)) (μ : V→X→ℝ)
    (hμ : C.Marginals H S p μ) (i : V) (hi : i∈S) (Q : X→ℝ) :
    ∃ J : List V,J.Nodup ∧ J.toFinset=S.erase i ∧
      ∀ f : V→X,(∀ v,f v∈H) →
        forestChartIntegrate H J (forestChartWeighted C S p (fun g=>Q (g i))) f =
          Q (f i)*μ i (f i) := by
  classical
  let Main := fun n : ℕ=> ∀ (C : ForestMarkedChart V X) (S : Finset V), S.card=n →
    C.Valid H S r → C.Marginals H S p μ → i∈S →
    ∃ J : List V,J.Nodup ∧ J.toFinset=S.erase i ∧
      ∀ f : V→X,(∀ v,f v∈H) →
        forestChartIntegrate H J (forestChartWeighted C S p (fun g=>Q (g i))) f =
          Q (f i)*μ i (f i)
  have h : ∀ n,Main n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      dsimp only [Main]
      intro C S hsize hC hμ hi
      by_cases hBr : ∀ j∈S,j≠i → 2≤(C.children S j).card
      · have he := forest_chart_single_mark_reduced C H S r hC i hi hBr
        have hNone : C.parent i=none := by
          cases h : C.parent i with
          | none => rfl
          | some j =>
            obtain ⟨hj,hr⟩:=hC.1 i hi j h
            rw [he,mem_singleton] at hj
            subst j
            omega
        refine ⟨[],List.nodup_nil,by simp [he],?_⟩
        intro f hf
        simp only [forestChartIntegrate,forestChartWeighted,he,prod_singleton,
          ForestMarkedChart.factor,hNone,Option.elim_none]
        rw [hμ i hi (f i) (hf i),hNone]
        rfl
      · push Not at hBr
        obtain ⟨v,hv,hvi,hSmall⟩:=hBr
        have hi' : i∈S.erase v := mem_erase.mpr ⟨hvi.symm,hi⟩
        have hlt : (S.erase v).card<n := hsize ▸ card_erase_lt_of_mem hv
        have hSelf : C.parent v≠some v := fun h=>Nat.lt_irrefl _ (hC.1 v hv v h).2
        have reduce (D : ForestMarkedChart V X) (hD : D.Valid H (S.erase v) r)
            (hDm : D.Marginals H (S.erase v) p μ)
            (hEq : ∀ g : V→X,(∀ j,g j∈H) →
              (∑ z∈H,∏ j∈S,C.factor p (Function.update g v z) j) =
                ∏ j∈S.erase v,D.factor p g j) :
            ∃ J : List V,J.Nodup ∧ J.toFinset=S.erase i ∧
              ∀ f : V→X,(∀ j,f j∈H) →
                forestChartIntegrate H J (forestChartWeighted C S p (fun g=>Q (g i))) f =
                  Q (f i)*μ i (f i) := by
          obtain ⟨J,hJ,hSet,hEq'⟩:=ih _ hlt D (S.erase v) rfl hD hDm hi'
          have hn : v∉J := by
            intro hh
            have hh' : v∈J.toFinset := List.mem_toFinset.mpr hh
            rw [hSet] at hh'
            exact (mem_erase.mp (mem_erase.mp hh').2).1 rfl
          refine ⟨v::J,List.nodup_cons.mpr ⟨hn,hJ⟩,?_,?_⟩
          · ext j
            simp only [List.toFinset_cons,hSet,mem_insert,mem_erase]
            by_cases hj : j=v <;> simp [hj,hvi,hv]
          · intro f hf
            rw [forestChartIntegrate,←hEq' f hf]
            apply forest_chart_integrate_congr H J _ _ _ f hf
            intro g hg
            unfold forestChartWeighted
            simp only [Function.update_of_ne hvi.symm,←mul_sum,hEq g hg]
        by_cases hEx : (C.children S v).Nonempty
        · obtain ⟨u,hu⟩:=hEx
          obtain ⟨huS,huP⟩:=mem_filter.mp hu
          have huv : u≠v := fun h=>hSelf (h ▸ huP)
          have hNo : ∀ j∈(S.erase v).erase u,C.parent j≠some v := by
            intro j hj he
            have hjS := (mem_erase.mp (mem_erase.mp hj).2).2
            exact (mem_erase.mp hj).1
              (card_le_one.mp (by omega : (C.children S v).card≤1) j (mem_filter.mpr ⟨hjS,he⟩) u hu)
          exact reduce (C.contract H u v)
            (forest_chart_valid_contract C H S u v r huS hv hC huP hNo)
            (forest_chart_contract_keeps_marginals C H S p μ hμ u v huS hv huP)
            (fun g _=>forest_chart_unary_projection C H S u v huS hv huv p g hSelf huP hNo)
        · have hNo : ∀ j∈S.erase v,C.parent j≠some v := by
            intro j hj he
            exact hEx ⟨j,mem_filter.mpr ⟨(mem_erase.mp hj).2,he⟩⟩
          exact reduce C (forest_chart_valid_erase_leaf C H S v r hC hNo)
            (fun j hj y hy=>hμ j (mem_erase.mp hj).2 y hy)
            (fun g hg=>forest_chart_leaf_projection C H S v hv p g hSelf hNo
              (hC.2 v hv _ (by
                cases he : C.parent v with
                | none => exact hp
                | some j => exact hg j)))
  exact h S.card C S rfl hC hμ hi
end
end JSP960.CriticalQuery.FixedSample
