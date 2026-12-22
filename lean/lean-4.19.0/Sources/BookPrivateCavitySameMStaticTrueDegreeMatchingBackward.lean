module

public import BookPrivateCavitySameMStaticTrueDegreeMatchingGenerator
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V]

def linkActive (E : Finset (V×V)) (S : Finset V) : Finset (V×V) :=
  E.filter fun e=>e.1∈S ∧ e.2∈S

def linkValueBackward (E : Finset (V×V)) (rho : (V×V)→ℝ)
    (F : Finset V→ℝ) (S : Finset V) : ℝ :=
  -∑ e∈linkActive E S,rho e*(F (afterLinkPair S e)-F S)

def linkTheta (F : Finset V→ℝ) (S : Finset V) (v : V) : ℝ :=
  F S-F (S.erase v)

def linkJump (F : Finset V→ℝ) (S : Finset V) (e : V×V) : ℝ :=
  F (afterLinkPair S e)-F S

theorem linkActive_erase (E : Finset (V×V)) (S : Finset V) (v : V) :
    linkActive E (S.erase v)=(linkActive E S).filter (fun e=>¬(v=e.1 ∨ v=e.2)) := by
  ext e
  simp only [linkActive,mem_filter,mem_erase,not_or]
  aesop

theorem afterLinkPair_erase (S : Finset V) (e : V×V) (v : V) :
    afterLinkPair (S.erase v) e=(afterLinkPair S e).erase v := by
  ext x
  simp only [afterLinkPair,mem_erase]
  tauto

theorem link_theta_backward_identity (E : Finset (V×V)) (rho : (V×V)→ℝ)
    (F : Finset V→ℝ) (S : Finset V) (v : V) :
    linkValueBackward E rho F S-linkValueBackward E rho F (S.erase v)=
      ∑ e∈linkActive E S,rho e*responseDriftContribution (linkTheta F S)
        (fun e=>linkTheta F (afterLinkPair S e)) (linkJump F S) e v := by
  unfold linkValueBackward
  rw [linkActive_erase,sum_filter,neg_sub_neg,←sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  unfold responseDriftContribution linkTheta linkJump
  by_cases h : v=e.1 ∨ v=e.2
  · simp [h]
    ring
  · simp only [h,not_false_eq_true,ite_true,ite_false,afterLinkPair_erase]
    ring

theorem matching_value_energy_exact (E : Finset (V×V)) (rho : (V×V)→ℝ)
    (F : Finset V→ℝ) (S : Finset V) (hNe : ∀ e∈E,e.1≠e.2) :
    let θ := linkTheta F S
    let dθ := fun v=>linkValueBackward E rho F S-linkValueBackward E rho F (S.erase v)
    let post := fun e=>linkTheta F (afterLinkPair S e)
    let b := linkJump F S
    (∑ v∈S,2*θ v*dθ v)+
      ∑ e∈linkActive E S,rho e*((∑ v∈afterLinkPair S e,(post e v)^2)-(∑ v∈S,(θ v)^2)) =
    ∑ e∈linkActive E S,rho e*(-2*(θ e.1+θ e.2)*b e-(θ e.1)^2-(θ e.2)^2+
      ∑ v∈afterLinkPair S e,(post e v-θ v)^2) := by
  dsimp only
  apply matching_energy_generator_identity
  · intro e he
    have h := mem_filter.mp he
    exact ⟨h.2.1,h.2.2,hNe _ h.1⟩
  · intro v _
    exact link_theta_backward_identity E rho F S v

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
