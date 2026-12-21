module

public import BookPrivateCavitySameMStaticMultiRootOrientationMean
public import BookPrivateCavitySameMColorCross
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

theorem pairColour_cross_mean_variance (A : V→V→Bool) (r₀ : Bool→V→Bool) (p : ℕ)
    (O : Finset J) (hO : 5≤O.card)
    (C : Finset (Finset J)) (w : Finset J→ℝ) (hC : ∀ S∈C,S.card≤2) (hE : ∅∉C)
    (e : {s : J→Bool // colorChar O s=boolSign true} ≃ {q // colourPairAllowed A r₀ q p})
    (f : (Bool→V→Bool)→ℝ)
    (hf : ∀ s,f (e s).1=colorScore C w s.1) :
    pairColourE A r₀ p f=0 ∧
      pairColourE A r₀ p (fun q=>(f q)^2)=∑ S∈C,(w S)^2 := by
  classical
  let H := fun s : J→Bool=>colorChar O s=boolSign true
  have hSum (g : (J→Bool)→ℝ) :
      (∑ s : {s // H s},g s.1)=∑ s∈parityColorings O true,g s := by
    unfold parityColorings H
    rw [←Finset.sum_subtype_eq_sum_filter]
    simp
  have hZ : (Fintype.card {s // H s}:ℝ)=((parityColorings O true).card:ℝ) := by
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using hSum (fun _=>1)
  have hB : (fun _ : J=>true)∈parityColorings O true := by
    simp [parityColorings,colorChar,boolSign]
  have hPos : 0<((parityColorings O true).card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,hB⟩)
  constructor
  · rw [pairColourE_as_uniform_orientation A r₀ p H e f]
    change (∑ s : {s // H s},f (e s).1)/(Fintype.card {s // H s}:ℝ)=0
    simp_rw [hf]
    rw [hSum,colorScore_parity_sum_zero O true C w hO hC hE,zero_div]
  · rw [pairColourE_as_uniform_orientation A r₀ p H e (fun q=>(f q)^2)]
    change (∑ s : {s // H s},(f (e s).1)^2)/(Fintype.card {s // H s}:ℝ)=_
    simp_rw [hf]
    rw [hSum (fun s=>(colorScore C w s)^2),colorScore_parity_sum_sq O true C w hO hC,hZ,mul_div_cancel_left₀ _ hPos.ne']

end JSP960.BookPrivateCavity.SameM
