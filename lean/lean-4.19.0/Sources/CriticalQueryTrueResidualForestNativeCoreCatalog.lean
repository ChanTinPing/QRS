module

public import CriticalQueryTrueResidualForestNativeCoreOrbit
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def forestCoreCatalogLength (G : SimpleGraph V) (n : ℕ) : Finset (Finset V) :=
 univ.filter fun F => F.card = n ∧ forestChordlessCycleSupport G F

theorem forest_core_catalog_oriented_count (G : SimpleGraph V) (m : ℕ) (hm : 3 ≤ m+2) :
  (2*(m+2))*(forestCoreCatalogLength G (m+2)).card =
  (univ.filter fun g : Fin (m+2) → V =>
    forestInducedTape G g ∧ ∀ i,G.Adj (g i) (g (i+1))).card := by
  classical
  let Q := univ.filter fun g : Fin (m+2) → V =>
    forestInducedTape G g ∧ ∀ i,G.Adj (g i) (g (i+1))
  let S := forestCoreCatalogLength G (m+2)
  let F (g : Fin (m+2) → V) := univ.image g
  have hmap : ∀ g ∈ Q,F g ∈ S := by
    intro g hg
    obtain ⟨⟨hi,hind⟩,hA⟩ := (mem_filter.mp hg).2
    have hC : ∀ i j,G.Adj (g i) (g j) → j=i+1 ∨ j=i-1 := by
      intro i j h
      by_contra! H
      apply hind
      refine ⟨i,j,⟨?_,Ne.symm H.1,?_⟩,h⟩
      · rintro rfl
        exact G.loopless.irrefl _ h
      · intro he
        apply H.2
        rw [← he,add_sub_cancel_right]
    simpa [S,forestCoreCatalogLength,F,card_image_of_injective _ hi] using
      (show forestChordlessCycleSupport G (univ.image g) from
        ⟨m+1,hm,⟨g,hi⟩,hA,hC,rfl⟩)
  have hf : ∀ C ∈ S, (Q.filter fun g=>F g=C).card = 2*(m+2) := by
    intro C hC
    have hh := (mem_filter.mp hC).2
    obtain ⟨j,hj,e,hA,hChord,he⟩ := hh.2
    have hlen : j+1=m+2 := by
      calc
        j+1 = (univ.image e).card := by rw [card_image_of_injective _ e.injective]; simp
        _ = m+2 := he ▸ hh.1
    have hjm : j=m+1 := by omega
    subst j
    subst C
    rw [← forest_chordless_oriented_fiber_card G m hm e hA hChord]
    symm
    let P (g : Fin (m+2) → V) := Function.Injective g ∧ (∀ i,G.Adj (g i) (g (i+1))) ∧ univ.image g=univ.image e
    change Fintype.card {g // P g} = _
    rw [Fintype.card_subtype P]
    congr 1
    ext g
    simp only [mem_filter,mem_univ,true_and,P,Q,F]
    constructor
    · rintro ⟨hi,ha,he⟩
      exact ⟨⟨forest_chordless_oriented_fiber_is_induced G m e hChord ⟨g,hi,ha,he⟩,ha⟩,he⟩
    · rintro ⟨⟨⟨hi,_⟩,ha⟩,he⟩
      exact ⟨hi,ha,he⟩
  have hsum := sum_card_fiberwise_eq_card_filter Q S F
  have heq : Q.filter (fun g=>F g∈S)=Q :=
    filter_eq_self.mpr hmap
  rw [heq] at hsum
  calc
    (2*(m+2))*S.card = ∑ C ∈ S, (2*(m+2)) := by simp [mul_comm]
    _ = _ := by rw [← hsum]; exact sum_congr rfl fun C hC=>(hf C hC).symm

#print axioms forest_core_catalog_oriented_count
end
end JSP960.CriticalQuery.FixedSample
