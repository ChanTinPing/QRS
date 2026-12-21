module

public import BookPrivateCavitySameMStaticMultiRootColor
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {I V : Type*} [Fintype I] [Fintype V]

def multiRootSpokeCount (row : I→Bool→V→Bool) : ℕ :=
  ∑ i,(rowMass row i false+rowMass row i true)

def colourPairAllowed (A : V→V→Bool) (r₀ r : Bool→V→Bool) (p : ℕ) : Prop :=
  (∀ x,(if r false x then 1 else 0)+(if r true x then 1 else 0)=
    (if r₀ false x then 1 else 0)+(if r₀ true x then 1 else 0)) ∧
  (∀ b,(∑ x,if r b x then 1 else 0)%2=p) ∧
  (∀ (b : Bool) (x y : V), r b x = true → r b y = true → A x y = true → False)

/-- Exact fibre of an empty block of roots, with the exterior and each pair's
two-row support/fixed neighbours revealed. All constraints split over root pairs. -/
theorem multiRoot_colour_fibre_factor (A : V→V→Bool) (r₀ r : I→Bool→V→Bool)
    (p : ℕ) (hA : triangleFreeBool A) :
    ((∀ i x,extIncident r i x=extIncident r₀ i x) ∧
      (∀ i b,graphVertexDeg (multiRootGraph A r) (Sum.inl (i,b))%2=p) ∧
      triangleFreeBool (multiRootGraph A r) ∧ multiRootSpokeCount r=multiRootSpokeCount r₀) ↔
      ∀ i,colourPairAllowed A (r₀ i) (r i) p := by
  rw [multiRoot_triangle_exact]
  simp only [multiRoot_degree_root,hA,true_and,allMultiRowsTriangleOkay]
  constructor
  · rintro ⟨hSupport,hParity,hTri,_⟩ i
    exact ⟨hSupport i,hParity i,hTri i⟩
  · intro h
    refine ⟨fun i x=>(h i).1 x,fun i b=>(h i).2.1 b,fun i b x y=>(h i).2.2 b x y,?_⟩
    unfold multiRootSpokeCount
    rw [multiRoot_spoke_mass_exact,multiRoot_spoke_mass_exact]
    exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun x _=>(h i).1 x))

end JSP960.BookPrivateCavity.SameM
