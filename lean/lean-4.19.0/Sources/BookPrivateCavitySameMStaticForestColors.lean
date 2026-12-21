module

public import BookPrivateCavitySameMStaticForestPins
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

def colorsAlternateOn (N : V→Finset V) (S : Finset V) (c : V→Bool) : Prop :=
  ∀ x∈S,∀ y∈S,y∈N x→c x≠c y

omit [DecidableEq V] in
theorem hostWalk_colors_determined_on (N : V→Finset V) (c e : V→Bool) (S : Finset V)
    {k : ℕ} {x : V} {w : List V} (h : IsHostWalkFrom N k x w)
    (hw : ∀ v∈w,v∈S) (h₁ : colorsAlternateOn N S c) (h₂ : colorsAlternateOn N S e)
    (hx : c x=e x) : ∀ v∈w,c v=e v := by
  induction h with
  | zero x =>
    intro v hv
    simpa using (List.mem_singleton.mp hv) ▸ hx
  | @next k x y w hxy hW ih =>
    have hyS : y∈S := hw y (List.mem_cons_of_mem _ (by cases hW <;> simp))
    have hxS : x∈S := hw x List.mem_cons_self
    have hc := h₁ x hxS y hyS hxy
    have he := h₂ x hxS y hyS hxy
    have hy : c y=e y := by rw [hx] at hc; cases h : e x <;> cases h' : c y <;> cases h'' : e y <;> simp_all
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact hx
    · exact ih (fun z hz=>hw z (List.mem_cons_of_mem _ hz)) hy v hv

theorem forestTouched_seed_subset (S : Finset V) (ps : List (List V)) :
    S⊆forestTouched S ps := by
  induction ps generalizing S with
  | nil => exact Finset.Subset.rfl
  | cons p ps ih =>
    exact Finset.subset_union_left.trans (ih (S∪p.tail.toFinset))

theorem forest_colors_determined_from_seeds (N : V→Finset V)
    (ks : List ℕ) (S : Finset V) (ps : List (List V))
    (hps : ps∈forestAttachmentRoster N ks S) (c e : V→Bool)
    (hc : colorsAlternateOn N (forestTouched S ps) c) (he : colorsAlternateOn N (forestTouched S ps) e)
    (hS : ∀ x∈S,c x=e x) :
    ∀ x∈forestTouched S ps,c x=e x := by
  induction ks generalizing S ps with
  | nil =>
    have h : ps=[] := Finset.mem_singleton.mp hps
    simpa [h,forestTouched] using hS
  | cons k ks ih =>
    obtain ⟨p,hP,hIm⟩ := Finset.mem_biUnion.mp hps
    obtain ⟨q,hQ,rfl⟩ := Finset.mem_image.mp hIm
    obtain ⟨hPW,_,_⟩ := Finset.mem_filter.mp hP
    obtain ⟨a,ha,haw⟩ := Finset.mem_biUnion.mp hPW
    let T := S∪p.tail.toFinset
    have hw := (fixedStartHostWalk_spec N k a p).mp haw
    apply ih T q hQ hc he
    intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · exact hS x hx
    · have hW : ∀ x∈p,x∈forestTouched T q := by
        intro x hx
        apply forestTouched_seed_subset T q
        have hh (U : Finset V) {v : V} {l : List V} (h : IsHostWalkFrom N k v l)
            (hU : v∈U) {z : V} (hz : z∈l) : z∈U∪l.tail.toFinset := by
          cases h <;> simp_all
          aesop
        exact hh S hw ha hx
      exact hostWalk_colors_determined_on N c e (forestTouched T q) hw hW hc he (hS a ha) x
        ((List.tail_sublist p).subset (List.mem_toFinset.mp hx))

end JSP960.BookPrivateCavity.SameM
