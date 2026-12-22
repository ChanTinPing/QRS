module

public import TrueFourCycleNonincidentNativePhysicalScan
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open MeasureTheory Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem accepted_offer_edges_in_start (g : Graph) (ts : List Offer) :
    ∀ T∈(scan g ts).2,∀ e∈T.edges,e∈g := by
  induction ts generalizing g with
  | nil => simp [scan]
  | cons A ts ih =>
    by_cases hA : Eligible g A
    · intro T hT e he
      simp only [scan,hA,ite_true,List.mem_cons] at hT
      rcases hT with rfl|hT
      · exact (eligible_iff_edges.mp hA) e he
      · exact mem_of_mem_remove (ih _ T hT e he)
    · simpa [scan,hA] using ih g

/-- Two distinct accepted physical triangles cannot share a deleted edge,
even if their initial typed offers both occurred in the input list. -/
theorem scan_accepted_disjoint_edge (g : Graph) (ts : List Offer) (hg : g.Nodup) :
    ∀ A∈(scan g ts).2,∀ B∈(scan g ts).2,A≠B → ∀ e∈A.edges,e∉B.edges := by
  induction ts generalizing g with
  | nil => simp [scan]
  | cons T ts ih =>
    by_cases hT : Eligible g T
    · intro A hA B hB hAB e he hBedge
      simp only [scan,hT,ite_true,List.mem_cons] at hA hB
      rcases hA with rfl|hA
      · rcases hB with rfl|hB
        · exact hAB rfl
        · exact not_mem_remove_of_touched hg he (accepted_offer_edges_in_start _ _ B hB e hBedge)
      · rcases hB with rfl|hB
        · exact not_mem_remove_of_touched hg hBedge (accepted_offer_edges_in_start _ _ A hA e he)
        · exact ih _ (remove_nodup hg _) A hA B hB hAB e he hBedge
    · simpa [scan,hT] using ih g hg

/-- If both nonincident internal faces are present, delete the rejected
one. Their common opposite edge makes it impossible for both to pass.
The resulting graph at the same deterministic cutoff equals one of the
single-pivot graphs, not a mask with a competing internal face still on. -/
theorem nonincident_double_mask_eq_one_single
    (g : Graph) (ts : List Offer) (hg : g.Nodup)
    (A B : Offer) (hne : A≠B) (e : Edge) (heA : e∈A.edges) (heB : e∈B.edges) :
    scan g ts=scan g (ts.filter fun U=>decide (U≠A)) ∨
    scan g ts=scan g (ts.filter fun U=>decide (U≠B)) := by
  classical
  by_cases hA : A∈(scan g ts).2
  · right
    have hB : B∉(scan g ts).2 := fun hB=>
      scan_accepted_disjoint_edge g ts hg A hA B hB hne e heA heB
    exact (scan_filter_of_rejected ts g (fun U=>decide (U≠B)) fun T hT=>decide_eq_true (fun ht=>hB (ht ▸ hT))).symm
  · left
    exact (scan_filter_of_rejected ts g (fun U=>decide (U≠A)) fun T hT=>decide_eq_true (fun ht=>hA (ht ▸ hT))).symm

def differsOn (e : Edge) (g h : Graph) : Prop :=
  (e∈g ∧ e∉h) ∨ (e∈h ∧ e∉g)

theorem nonincident_double_mask_diff_in_union
    (g : Graph) (ts : List Offer) (hg : g.Nodup)
    (A B : Offer) (hne : A≠B) (e opp : Edge) (heA : opp∈A.edges) (heB : opp∈B.edges) :
    let off := ts.filter fun U=>decide (U≠A ∧ U≠B)
    let oneA := ts.filter fun U=>decide (U≠B)
    let oneB := ts.filter fun U=>decide (U≠A)
    differsOn e (scan g ts).1 (scan g off).1 →
    differsOn e (scan g oneA).1 (scan g off).1 ∨
      differsOn e (scan g oneB).1 (scan g off).1 := by
  classical
  intro off oneA oneB h
  rcases nonincident_double_mask_eq_one_single g ts hg A B hne opp heA heB with hB|hA
  · right
    change scan g ts=scan g oneB at hB
    rwa [←hB]
  · left
    change scan g ts=scan g oneA at hA
    rwa [←hA]

/-- Sorting at the physical cutoff commutes with erasing a face, for a
fixed tape. Thus the preceding deterministic union applies to the
literal `openedOrder` scans, at every cutoff, before any integration. -/
theorem openedOrder_filter_roster
    (os : List Offer) (p : Offer→ℝ) (s : ℝ) (keep : Offer→Bool)
    (hN : os.Nodup) (hI : Set.InjOn p {T | T∈os}) :
    openedOrder (os.filter keep) p s=(openedOrder os p s).filter keep := by
  classical
  have hF : ∀ T,T∈os.filter keep → T∈os := fun _=>List.mem_of_mem_filter
  have hPerm := (List.perm_ext_iff_of_nodup (openedOrder_nodup (hN.filter keep) p s)
    ((openedOrder_nodup hN p s).filter keep)).mpr (by
      intro T
      simp only [mem_openedOrder,List.mem_filter]
      tauto)
  let R (a b : Offer) := p a<p b ∨ a=b
  let : Std.Antisymm R := ⟨by
    intro A B hAB hBA
    rcases hAB with hAB|h
    · rcases hBA with hBA|h
      · exact False.elim (lt_asymm hAB hBA)
      · exact h.symm
    · exact h⟩
  refine List.Perm.eq_of_pairwise' (r:=R) ?_ ?_ hPerm
  · exact (openedOrder_sorted (hN.filter keep) p (hI.mono (fun _ hA=>hF _ hA)) s).imp Or.inl
  · exact ((openedOrder_sorted hN p hI s).filter keep).imp Or.inl


/-- Combined two-face actual physical mask on the *same* cutoff clock
tape. In both single-face sections all remaining internal faces are
absent, exactly as required by the rooted witness bound. -/
theorem nonincident_opened_double_mask_diff_in_union
    (g : Graph) (os : List Offer) (hg : g.Nodup) (ho : os.Nodup)
    (p : Offer→ℝ) (s : ℝ) (hI : Set.InjOn p {T | T∈os})
    (A B : Offer) (hne : A≠B) (e opp : Edge) (heA : opp∈A.edges) (heB : opp∈B.edges) :
    let off := os.filter fun U=>decide (U≠A ∧ U≠B)
    let oneA := os.filter fun U=>decide (U≠B)
    let oneB := os.filter fun U=>decide (U≠A)
    differsOn e (scan g (openedOrder os p s)).1 (scan g (openedOrder off p s)).1 →
    differsOn e (scan g (openedOrder oneA p s)).1 (scan g (openedOrder off p s)).1 ∨
      differsOn e (scan g (openedOrder oneB p s)).1 (scan g (openedOrder off p s)).1 := by
  classical
  intro off oneA oneB h
  dsimp only [off,oneA,oneB] at h ⊢
  simp only [openedOrder_filter_roster os p s _ ho hI] at h ⊢
  exact nonincident_double_mask_diff_in_union g (openedOrder os p s)
    hg A B hne e opp heA heB h

/-- Section bounds may be on different local typed rectangles. Only
their pulls back to the one common ambient tape appear in this union. -/
theorem nonincident_two_face_outer_cost {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (S U V : Set X)
    (h : S⊆U∪V) :
    (ν S).toReal≤(ν U).toReal+(ν V).toReal := by
  calc
    _ ≤ (ν U+ν V).toReal := ENNReal.toReal_mono (by
      exact ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩)
      ((measure_mono h).trans (measure_union_le _ _))
    _ = _ := ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)

end
end JSP960.TrueFourCycle
