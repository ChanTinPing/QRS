module

public import TrueFourCycleEffectiveShortOccupiedWheel
public import TrueFourCycleEffectivePhysicalStarGeometry
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset
open JSP960.BookJointSurvival JSP960.BookPrivateCavity JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators
noncomputable section

def effectivePhysicalClosedPath (g : Graph) (r : ℕ) (D : ℝ) :=
  Σ u : GraphVertex g, {x : Fin (r+3) ↪ effectivePhysicalSpoke g u //
    ∀ i, effectivePhysicalLink g u D (x i) (x (rimNext i))≠0}

theorem effective_physical_offendpoint_injective (g : Graph) (u : GraphVertex g)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) :
    Function.Injective (fun e : effectivePhysicalSpoke g u=>offEndpoint u.1 e.1.1) := by
  intro e s hes
  change offEndpoint u.1 e.1.1 = offEndpoint u.1 s.1.1 at hes
  have he := (star_edge_offEndpoint u.1 e.1.1 (hSort e.1.1 e.1.2) e.2).1
  have hs := (star_edge_offEndpoint u.1 s.1.1 (hSort s.1.1 s.1.2) s.2).1
  apply Subtype.ext
  apply Subtype.ext
  rw [←he,←hs,hes]

def effectivePhysicalRimOf (N : ℕ) (g : Graph) (u : GraphVertex g)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) (hBound : ∀ e∈g.toFinset,e.2<N) :
    effectivePhysicalSpoke g u ↪ Fin N :=
  ⟨fun e=>⟨offEndpoint u.1 e.1.1,by
    have hb := hBound e.1.1 e.1.2
    have hs := hSort e.1.1 e.1.2
    unfold offEndpoint
    split <;> omega⟩,fun _ _ h=>effective_physical_offendpoint_injective g u hSort (congrArg Fin.val h)⟩

theorem effective_physical_graph_vertex_bound (N : ℕ) (g : Graph) (u : GraphVertex g)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) (hBound : ∀ e∈g.toFinset,e.2<N) : u.1<N := by
  letI := effective_physical_spoke_nonempty g u
  let e : effectivePhysicalSpoke g u := Classical.choice inferInstance
  have hb := hBound e.1.1 e.1.2
  have hs := hSort e.1.1 e.1.2
  rcases e.2 with h|h <;> omega

def effectivePhysicalClosedPathWheel (N r : ℕ) (g : Graph) (D : ℝ)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) (hBound : ∀ e∈g.toFinset,e.2<N) :
    effectivePhysicalClosedPath g r D → effectiveWheelRoster N r := fun ⟨u,x⟩=>
  ⟨⟨u.1,effective_physical_graph_vertex_bound N g u hSort hBound⟩,
    ⟨x.1.trans (effectivePhysicalRimOf N g u hSort hBound),fun i=>
      (star_edge_offEndpoint u.1 (x.1 i).1.1 (hSort _ (x.1 i).1.2) (x.1 i).2).2⟩⟩

theorem effective_physical_closed_path_wheel_injective (N r : ℕ) (g : Graph) (D : ℝ)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) (hBound : ∀ e∈g.toFinset,e.2<N) :
    Function.Injective (effectivePhysicalClosedPathWheel N r g D hSort hBound) := by
  rintro ⟨u,x⟩ ⟨v,y⟩ h
  have huv : u=v := Subtype.ext (congrArg (fun w : effectiveWheelRoster N r=>w.1.val) h)
  subst v
  have h2 := (Sigma.mk.inj_iff.mp h).2
  have h3 := eq_of_heq h2
  have hx : x.1=y.1 := by
    apply DFunLike.ext
    intro i
    apply (effectivePhysicalRimOf N g u hSort hBound).injective
    exact congrArg (fun w : WheelEmbedding N r u.1=>w.rim i) h3
  exact congrArg (Sigma.mk u) (Subtype.ext hx)

theorem effective_physical_closed_path_wheel_live (N r : ℕ) (g : Graph) (D : ℝ)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) (hBound : ∀ e∈g.toFinset,e.2<N)
    (z : effectivePhysicalClosedPath g r D) :
    ∀ e∈effectiveWheelRosterEdges (effectivePhysicalClosedPathWheel N r g D hSort hBound z),
      e∈g := by
  obtain ⟨u,x⟩ := z
  let w := (effectivePhysicalClosedPathWheel N r g D hSort hBound ⟨u,x⟩).2
  intro e he
  change e∈wheelSpokes w ∪ wheelRim w at he
  rcases Finset.mem_union.mp he with h|h
  · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
    change edge u.1 (offEndpoint u.1 (x.1 i).1.1)∈g
    rw [(star_edge_offEndpoint u.1 (x.1 i).1.1 (hSort _ (x.1 i).1.2) (x.1 i).2).1]
    exact List.mem_toFinset.mp (x.1 i).1.2
  · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
    change edge (offEndpoint u.1 (x.1 i).1.1) (offEndpoint u.1 (x.1 (rimNext i)).1.1)∈g
    have hh := x.2 i
    unfold effectivePhysicalLink at hh
    split at hh
    · rename_i hp
      exact List.mem_toFinset.mp hp.2
    · exact (hh rfl).elim

#print axioms effective_physical_closed_path_wheel_live
end
end JSP960.TrueFourCycle

