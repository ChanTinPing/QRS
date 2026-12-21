module


public import BookPrivateCavitySameMStaticPositiveOverlapCells
public import BookPrivateCavitySameMStaticPositiveMomentTransfer
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {U W V : Type*} [Fintype U] [Fintype W] [DecidableEq W]

abbrev ExactPositiveOverlapChart := Σ S : Finset W, {z // z∈S}→U

abbrev ExactPositiveOverlapCell (c : @ExactPositiveOverlapChart U W) :=
  {h : positiveEmbOverlapCell (V:=V) c.1 c.2 //
    ∀ z : W,h.1.2 z∈Set.range h.1.1 ↔ z∈c.1}

noncomputable def exactPositiveOverlapChart (f : U↪V) (g : W↪V) : @ExactPositiveOverlapChart U W := by
  classical
  let S : Finset W := Finset.univ.filter (fun z=>g z∈Set.range f)
  exact ⟨S,fun z=>Classical.choose (Finset.mem_filter.mp z.2).2⟩

noncomputable def exactPositiveOverlapChart_cell (f : U↪V) (g : W↪V) :
    ExactPositiveOverlapCell (V:=V) (exactPositiveOverlapChart f g) := by
  classical
  refine ⟨⟨(f,g),?_⟩,?_⟩
  · intro z
    have h := (Finset.mem_filter.mp z.2).2
    exact (Classical.choose_spec h).symm
  · intro z
    simp [exactPositiveOverlapChart]

noncomputable def exactPositiveOverlapEmbedding :
    ((U↪V)×(W↪V))↪(Σ c : @ExactPositiveOverlapChart U W,ExactPositiveOverlapCell (V:=V) c) :=
  ⟨fun h=>⟨exactPositiveOverlapChart h.1 h.2,exactPositiveOverlapChart_cell h.1 h.2⟩,by
    intro a b h
    exact congrArg (fun c : Σ c : @ExactPositiveOverlapChart U W,ExactPositiveOverlapCell (V:=V) c=>c.2.1.1) h⟩

theorem exactPositiveOverlapCell_card [Fintype V] (c : @ExactPositiveOverlapChart U W) :
    letI : Fintype (ExactPositiveOverlapCell (V:=V) c) := Fintype.ofFinite _
    Fintype.card (ExactPositiveOverlapCell (V:=V) c) ≤
      (Fintype.card V)^(Fintype.card U+Fintype.card W-c.1.card) := by
  classical
  letI : Fintype (ExactPositiveOverlapCell (V:=V) c) := Fintype.ofFinite _
  letI : Fintype (positiveEmbOverlapCell (V:=V) c.1 c.2) := Fintype.ofFinite _
  exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans
    (positiveEmb_overlapCell_card (V:=V) c.1 c.2)

omit [DecidableEq W] in
theorem exactPositiveOverlapCell_intersection_card [DecidableEq V]
    (c : @ExactPositiveOverlapChart U W) (h : ExactPositiveOverlapCell (V:=V) c) :
    ((Finset.univ.map h.1.1.1)∩(Finset.univ.map h.1.1.2)).card=c.1.card := by
  classical
  have he : (Finset.univ.map h.1.1.1)∩(Finset.univ.map h.1.1.2)=c.1.map h.1.1.2 := by
    ext v
    constructor
    · intro hv
      obtain ⟨hu,hw⟩ := Finset.mem_inter.mp hv
      obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hw
      obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hu
      exact Finset.mem_map.mpr ⟨w,(h.2 w).mp ⟨u,hu⟩,rfl⟩
    · intro hv
      obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨u,hu⟩ := (h.2 w).mpr hw
      exact Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨u,Finset.mem_univ _,hu⟩,Finset.mem_map.mpr ⟨w,Finset.mem_univ _,rfl⟩⟩
  rw [he,Finset.card_map]

set_option maxHeartbeats 400000 in
theorem exactPositiveOverlapCell_weight_sum [Fintype V] [DecidableEq V]
    (w : (U↪V)×(W↪V)→ℝ) (hw : ∀ p,0≤w p)
    (Q : @ExactPositiveOverlapChart U W→ℝ) (hQ : ∀ c,0≤Q c)
    (hBound : ∀ c (p : ExactPositiveOverlapCell (V:=V) c),c.1.Nonempty → w p.1.1 ≤ Q c) :
    letI : Fintype (@ExactPositiveOverlapChart U W) := Fintype.ofFinite _
    ∑ p : (U↪V)×(W↪V), (if (exactPositiveOverlapChart p.1 p.2).1.Nonempty then w p else 0) ≤
      ∑ c : @ExactPositiveOverlapChart U W, (if c.1.Nonempty then
        ((Fintype.card V)^(Fintype.card U+Fintype.card W-c.1.card):ℕ)*Q c else 0) := by
  classical
  letI : Fintype (@ExactPositiveOverlapChart U W) := Fintype.ofFinite _
  letI (c : @ExactPositiveOverlapChart U W) : Fintype (ExactPositiveOverlapCell (V:=V) c) := Fintype.ofFinite _
  let T := Σ c : @ExactPositiveOverlapChart U W, ExactPositiveOverlapCell (V:=V) c
  let h (x : T) : ℝ := if x.1.1.Nonempty then w x.2.1.1 else 0
  let E := exactPositiveOverlapEmbedding (U:=U) (W:=W) (V:=V)
  have hSum : (∑ p : (U↪V)×(W↪V),(if (exactPositiveOverlapChart p.1 p.2).1.Nonempty then w p else 0)) ≤
      ∑ x : T,h x := by
    change (∑ p,h (E p))≤_
    rw [←Finset.sum_map]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _=>by unfold h; split; exact hw _; exact le_rfl)
  refine hSum.trans ?_
  change ∑ x : Σ c : @ExactPositiveOverlapChart U W, ExactPositiveOverlapCell (V:=V) c,h x≤_
  rw [Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro c _
  by_cases hc : c.1.Nonempty
  · simp only [h,hc,if_true]
    refine (Finset.sum_le_sum (fun p _=>hBound c p hc)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast exactPositiveOverlapCell_card (V:=V) c) (hQ c)
  · simp [h,hc]

end JSP960.BookPrivateCavity.SameM

