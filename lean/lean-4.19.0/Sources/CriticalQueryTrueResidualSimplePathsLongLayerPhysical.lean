module

public import CriticalQueryTrueResidualSimplePathsFirstExtraLayout
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset Relation TerminalInvariants RemovalProcess BookJointSurvival RemovalTerminalLaw
open BookPrivateCavity BookPrivateCavity.SameM BookSingleSurvival Catalog Visits SeedAndAncestors ScaffoldClosure PriorCompetition
open PathLayout LongBin
open scoped Classical List
noncomputable section
universe u
variable {Root : Type u} {os : List Offer} {L : ℕ} {g : Graph}

theorem p3_true_prefix_late_layer_card
    (hw : ∀ a∈os.toFinset,Eligible g a)
    (c r : Call Root g os L) (hc : Regular (physicalCall c)) (hr : Regular (physicalCall r))
    (M : ℕ) (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤M)
    (a b e ell : ℕ) (hL : ell≤a+b+e) (hRoots : c=r ∨ a=0) (hEll : 4≤ell)
    (n : ℕ) (σ : ℝ) (w : Fin n)
    (seed : Finset ℕ) (hSeed : seed.card≤4) (hSeed' : ∀ x∈seed,x<n)
    (hRange : ∀ T∈os,∀ y∈faceVerts T,y<n)
    (W : Finset (DegreeForkWords os))
    (hW : ∀ v∈W,v.1∈routes c a ∧ v.2.1∈routes (follow c v.1) b ∧ v.2.2∈routes (follow r v.1) e)
    (hLate : ∀ v∈W,
      let d := a+b+e-ell
      let p := degreeForkClip d v
      P3LateWordChart g ell σ w (seed∪p3WordVertices ((degreeForkConcat p).map Subtype.val))
        (p3TwoClippedFoci c r p) (((degreeForkConcat v).drop d).map Subtype.val)) :
    (W.card:ℝ)≤(2*(M:ℝ))^(a+b+e-ell)*
      ((2^8*3:ℝ)*(3*((a+b+e-ell:ℕ):ℝ)+5)^2*(3*ell+2:ℝ)^(3*ell+2)*(n:ℝ)^σ) := by
  classical
  let d := a+b+e-ell
  let Q := (2^8*3:ℝ)*(3*d+5)^2*(3*ell+2:ℝ)^(3*ell+2)*(n:ℝ)^σ
  apply p3_late_layer_card hw c r hc hr M hM a b e ell hL hRoots W hW Q (by positivity)
  intro p
  let f (x : DegreeForkWords os) := ((degreeForkConcat x).drop d).map Subtype.val
  let S := W.filter (fun x=>degreeForkClip d x=p)
  let V := seed∪p3WordVertices ((degreeForkConcat p).map Subtype.val)
  let F := p3TwoClippedFoci c r p
  change (((S.image f).card):ℝ)≤Q
  by_cases hS : S.Nonempty
  · obtain ⟨x,hx⟩:=hS
    obtain ⟨hx,hxp⟩:=mem_filter.mp hx
    have hRa := hW x hx
    have ha := route_length _ _ _ hRa.1
    have hb := route_length _ _ _ hRa.2.1
    have he := route_length _ _ _ hRa.2.2
    have hRa0 : x.1∈routes c x.1.length := ha.symm ▸ hRa.1
    have hRa1 : x.2.1∈routes (follow c x.1) x.2.1.length := hb.symm ▸ hRa.2.1
    have hRa2 : x.2.2∈routes (follow r x.1) x.2.2.length := he.symm ▸ hRa.2.2
    obtain ⟨hTape,hFoci⟩:= p3_layout_clip_tapes c r x hRa0 hRa1 hRa2 d
    rw [hxp] at hTape hFoci
    have hLen : (degreeForkConcat p).length=d := by
      rw [hTape,List.length_take,degreeForkConcat,List.length_append,List.length_append,ha,hb,he]
      exact min_eq_left (by unfold d; omega)
    have hFV : F.card≤8 := by
      let hi := fun (T : Offer) (h:T∈os)=>hw T (List.mem_toFinset.mpr h)
      have hL := (degree_append_route_iff c x.1 x.2.1).mpr ⟨hRa0,hRa1⟩
      have hR0 : x.1∈routes r x.1.length := by
        rcases hRoots with hr'|h0
        · exact hr' ▸ hRa0
        · have hX : x.1=[] := List.length_eq_zero_iff.mp (ha.trans h0)
          simp [hX,routes]
      have hR := (degree_append_route_iff r x.1 x.2.2).mpr ⟨hR0,hRa2⟩
      have hC := degree_regular_on_route hi c hc _ _ (degree_route_take c (x.1++x.2.1) d (by simpa only [List.length_append] using hL))
      have hD := degree_regular_on_route hi r hr _ _
        (degree_route_take r (x.1++x.2.2) (min d x.1.length + (d-(x.1++x.2.1).length)) (by simpa only [List.length_append] using hR))
      unfold F
      rw [hFoci]
      exact (card_union_le _ _).trans
        (Nat.add_le_add (degree_focus_vertices_at_most_four _ hC) (degree_focus_vertices_at_most_four _ hD))
    have hV (u : ℕ) (hu : u∈V) : u<n := by
      rcases mem_union.mp hu with hu|hu
      · exact hSeed' _ hu
      · obtain ⟨T,hT,hU⟩:=(p3_mem_word_vertices _ _).mp hu
        obtain ⟨o,_,rfl⟩:=List.mem_map.mp hT
        exact hRange o.val (List.mem_toFinset.mp o.property) _ hU
    have hVC : V.card+1≤3*d+5 := by
      have h0 := card_union_le seed (p3WordVertices ((degreeForkConcat p).map Subtype.val))
      have h1 := p3_word_vertices_card ((degreeForkConcat p).map Subtype.val)
      simp only [List.length_map,hLen] at h1
      change (seed∪p3WordVertices ((degreeForkConcat p).map Subtype.val)).card+1≤_
      omega
    have hCount := p3_late_word_foci_count V F hFV hEll hV w (S.image f) (by
      intro xs hx
      obtain ⟨j,hj,rfl⟩:=mem_image.mp hx
      obtain ⟨hj,hj'⟩:=mem_filter.mp hj
      have hC := hLate j hj
      dsimp only at hC
      rw [hj'] at hC
      exact hC)
    refine hCount.trans ?_
    unfold Q
    have hCast : (V.card:ℝ)+1≤3*(d:ℝ)+5 := by exact_mod_cast hVC
    have hh := pow_le_pow_left₀ (show 0≤(V.card:ℝ)+1 by positivity) hCast 2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity)) (by positivity)
  · have hS0 : S=∅ := not_nonempty_iff_eq_empty.mp hS
    rw [hS0,image_empty,card_empty,Nat.cast_zero]
    positivity

end
end JSP960.TerminalDegreeAdaptive.ManySpines

