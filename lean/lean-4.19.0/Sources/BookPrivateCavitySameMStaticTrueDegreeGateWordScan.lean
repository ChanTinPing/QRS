module

public import BookPrivateCavitySameMStaticTrueDegreeGateOfferBall
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem degree_gate_image_subset_iff {E F : Type*} [DecidableEq E] [DecidableEq F] {f : E→F} {V L R : Finset E}
    (hf : Set.InjOn f ↑V) (hL : L⊆V) (hR : R⊆V) :
    L.image f⊆R.image f ↔ L⊆R := by
  refine ⟨?_,fun h=>image_subset_image h⟩
  intro h e he
  obtain ⟨r,hr,heq⟩ := mem_image.mp (h (mem_image_of_mem f he))
  have h := hf (hR hr) (hL he) heq
  exact h ▸ hr

theorem degree_gate_image_sdiff {E F : Type*} [DecidableEq E] [DecidableEq F] {f : E→F} {V L R : Finset E}
    (hf : Set.InjOn f ↑V) (hL : L⊆V) (hR : R⊆V) :
    (L\R).image f=L.image f\R.image f := by
  ext e
  constructor
  · intro he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨hxL,hxR⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨mem_image_of_mem f hxL,?_⟩
    intro hh
    obtain ⟨y,hy,heq⟩ := mem_image.mp hh
    exact hxR ((hf (hR hy) (hL hxL) heq) ▸ hy)
  · intro he
    obtain ⟨he,hNo⟩ := mem_sdiff.mp he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hx,fun hh=>hNo (mem_image_of_mem _ hh)⟩,rfl⟩

def degreeGateWordStep (base : Edge) (G : Finset DegreeGateWord) (t : DegreeGateWord×Offer) :
    Finset DegreeGateWord :=
  let P := degreeGateOfferWordProfile base t.1 t.2
  if P⊆G then G\P else G

def degreeGateWordScan (base : Edge) (A : List (DegreeGateWord×Offer)) (G : Finset DegreeGateWord) :
    Finset DegreeGateWord := A.foldl (degreeGateWordStep base) G

theorem degree_gate_setstep_subset (mask : Offer→Bool) (G : Finset Edge) (t : Offer) :
    degreeGateSetStep mask G t⊆G := by
  unfold degreeGateSetStep
  split
  · exact sdiff_subset
  · exact Subset.rfl

/-- An exact relabeling result for the actual deletion scan: if each
candidate's transported three resources have its canonical word
profile, the entire scan commutes with that resource transport. -/
theorem degree_gate_wordscan_transport (f : Edge→DegreeGateWord) (F : Offer→DegreeGateWord×Offer)
    (root : Edge) (A : List Offer) (V G : Finset Edge)
    (hf : Set.InjOn f ↑V) (hG : G⊆V)
    (hA : ∀ t∈A,t.edges.toFinset⊆V ∧
      t.edges.toFinset.image f=degreeGateOfferWordProfile root (F t).1 (F t).2) :
    (degreeGateSetScan (fun _=>true) A G).image f=
      degreeGateWordScan root (A.map F) (G.image f) := by
  induction A generalizing G with
  | nil => rfl
  | cons t A ih =>
    have hF := hA t (by simp)
    have hStep : (degreeGateSetStep (fun _=>true) G t).image f=
        degreeGateWordStep root (G.image f) (F t) := by
      unfold degreeGateSetStep degreeGateWordStep
      rw [←hF.2]
      by_cases h : t.edges.toFinset⊆G
      · have h' := (degree_gate_image_subset_iff hf hF.1 hG).mpr h
        simp only [h,h',and_self,ite_true]
        exact degree_gate_image_sdiff hf hG hF.1
      · have h' : ¬t.edges.toFinset.image f⊆G.image f := fun hh=>
          h ((degree_gate_image_subset_iff hf hF.1 hG).mp hh)
        simp only [h,h',and_false,ite_false]
    change (degreeGateSetScan (fun _=>true) A (degreeGateSetStep (fun _=>true) G t)).image f =
      degreeGateWordScan root (A.map F) (degreeGateWordStep root (G.image f) (F t))
    rw [ih _ ((degree_gate_setstep_subset _ _ _).trans hG) (fun x hx=>hA x (by simp [hx])),hStep]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
