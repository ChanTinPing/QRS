module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkArmGraft
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

private theorem off_native_remove_apex_pair
    (x u v y z : ℕ) (hu : u≠x) (hv : v≠x) (hy : y≠x) (hz : z≠x)
    (h : ({x,u,v} : Finset ℕ)={x,y,z}) : edge u v=edge y z := by
  have H := congrArg (fun X : Finset ℕ=>X.erase x) h
  change ({x,u,v} : Finset ℕ).erase x = ({x,y,z} : Finset ℕ).erase x at H
  have hUV : x ∉ ({u,v} : Finset ℕ) := by simp [hu.symm,hv.symm]
  have hYZ : x ∉ ({y,z} : Finset ℕ) := by simp [hy.symm,hz.symm]
  rw [erase_insert hUV,erase_insert hYZ] at H
  have H₁ : u∈({y,z}:Finset ℕ) := by rw [←H]; simp
  have H₂ : v∈({y,z}:Finset ℕ) := by rw [←H]; simp
  have Hy : y∈({u,v}:Finset ℕ) := by rw [H]; simp
  have Hz : z∈({u,v}:Finset ℕ) := by rw [H]; simp
  simp only [mem_insert,mem_singleton] at H₁ H₂ Hy Hz
  rcases H₁ with h₁|h₁ <;> rcases H₂ with h₂|h₂
  · have hEq : y=z := by omega
    rw [h₁,h₂,hEq]
  · rw [h₁,h₂]
  · rw [h₁,h₂,edge_comm]
  · have hEq : y=z := by omega
    rw [h₁,h₂,hEq]

/-- A clean seam that was not an arm edge rules out the marked
type at every arm birth, in particular at its original terminal
parent omission. This remains true with one empty arm. -/
theorem off_native_clean_root_seam_omits_mark (x y z : ℕ)
    (W : DegreeGateWord) (P : Finset Edge) (τ : Offer)
    (hτ : faceVerts τ={x,y,z}) (hy : y≠x) (hz : z≠x)
    (hSeam : edge y z∉P)
    (hW : ∀ w∈W,∃ u v,edge u v∈P ∧ u≠x ∧ v≠x ∧ faceVerts w.1={x,u,v}) :
    (∀ w∈W,w.1≠τ) ∧ some τ≠degreeGateWordLast none W := by
  have hAll (w : Offer×Edge) (hw : w∈W) : w.1≠τ := by
    intro h
    obtain ⟨u,v,hu,hux,hvx,hF⟩ := hW w hw
    rw [h,hτ] at hF
    have he := off_native_remove_apex_pair x u v y z hux hvx hy hz hF.symm
    exact hSeam (he ▸ hu)
  refine ⟨hAll,?_⟩
  unfold degreeGateWordLast
  cases hh : W.getLast? with
  | none => simp
  | some p =>
    have hm : p∈W := by
      obtain ⟨hW',hP⟩ := List.mem_getLast?_eq_getLast (show p∈W.getLast? by simp [hh])
      rw [hP]
      exact List.getLast_mem _
    intro e
    exact hAll p hm (Option.some.inj e.symm)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
