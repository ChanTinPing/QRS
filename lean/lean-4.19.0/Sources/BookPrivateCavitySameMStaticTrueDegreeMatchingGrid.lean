module

public import BookPrivateCavitySameMStaticTrueDegreeMatchingBackward
@[expose] public section
/-! Discrete one-clock innovation energy. A time bucket can be swept
edge by edge; the quadratic remainder is shown exactly rather than
being silently discarded in the passage to continuous time. -/
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V]

def linkValueOneClock (e : V×V) (β : ℝ) (F : Finset V→ℝ) (S : Finset V) : ℝ :=
  F S+β*(if e.1∈S ∧ e.2∈S then linkJump F S e else 0)

def linkResponseEnergy (F : Finset V→ℝ) (S : Finset V) : ℝ :=
  ∑ v∈S,(linkTheta F S v)^2

theorem link_value_clock_backward (F : Finset V→ℝ) (S : Finset V) (e : V×V) (β : ℝ) :
    linkValueOneClock e β F S=F S-β*linkValueBackward {e} (fun _=>1) F S := by
  classical
  by_cases h : e.1∈S ∧ e.2∈S
  · have hA : linkActive ({e}:Finset (V×V)) S={e} := by
      ext z
      by_cases hz : z=e <;> simp [linkActive,h,hz]
    simp only [linkValueOneClock,linkValueBackward,hA,sum_singleton,one_mul,ite_eq_left h,linkJump]
    ring
  · have hA : linkActive ({e}:Finset (V×V)) S=∅ := by
      ext z
      by_cases hz : z=e <;> simp [linkActive,h,hz]
    simp [linkValueOneClock,linkValueBackward,hA,h]

theorem link_theta_one_clock (F : Finset V→ℝ) (S : Finset V) (e : V×V)
    (hE : e.1∈S ∧ e.2∈S) (v : V) (β : ℝ) :
    linkTheta (linkValueOneClock e β F) S v =
      linkTheta F S v-β*responseDriftContribution (linkTheta F S)
        (fun f=>linkTheta F (afterLinkPair S f)) (linkJump F S) e v := by
  have hh := link_theta_backward_identity {e} (fun _=>1) F S v
  have hA : linkActive ({e}:Finset (V×V)) S={e} := by
    ext z
    by_cases hz : z=e <;> simp [linkActive,hE,hz]
  rw [hA,sum_singleton,one_mul] at hh
  unfold linkTheta
  rw [link_value_clock_backward,link_value_clock_backward]
  have he : F S-β*linkValueBackward {e} (fun _=>1) F S-
      (F (S.erase v)-β*linkValueBackward {e} (fun _=>1) F (S.erase v)) =
      F S-F (S.erase v)-β*(linkValueBackward {e} (fun _=>1) F S-
        linkValueBackward {e} (fun _=>1) F (S.erase v)) := by ring
  rw [he,hh]
  rfl

theorem matching_response_grid_exact (F : Finset V→ℝ) (S : Finset V) (e : V×V)
    (hE : e.1∈S ∧ e.2∈S ∧ e.1≠e.2) (β : ℝ) :
    let θ := linkTheta F S
    let post := fun e=>linkTheta F (afterLinkPair S e)
    let b := linkJump F S
    (1-β)*linkResponseEnergy F S+β*linkResponseEnergy F (afterLinkPair S e) -
      linkResponseEnergy (linkValueOneClock e β F) S =
      β*(-2*(θ e.1+θ e.2)*b e-(θ e.1)^2-(θ e.2)^2+
        ∑ v∈afterLinkPair S e,(post e v-θ v)^2) -
      β^2*(∑ v∈S,(responseDriftContribution θ post b e v)^2) := by
  intro θ post b
  let R (v : V) := responseDriftContribution θ post b e v
  have hR (v : V) : linkTheta (linkValueOneClock e β F) S v=θ v-β*R v :=
    link_theta_one_clock F S e ⟨hE.1,hE.2.1⟩ v β
  have hSq : linkResponseEnergy (linkValueOneClock e β F) S =
      (∑ v∈S,(θ v)^2)-β*(∑ v∈S,2*θ v*R v)+β^2*(∑ v∈S,(R v)^2) := by
    unfold linkResponseEnergy
    simp only [hR,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl (fun _ _=>by ring)
  rw [hSq]
  have hJ := match_energy_one_generator_term S e hE θ post b
  change (∑ v∈S,2*θ v*R v)+
    (linkResponseEnergy F (afterLinkPair S e)-linkResponseEnergy F S)=_ at hJ
  have hY : (∑ v∈S,(θ v)^2)=linkResponseEnergy F S := rfl
  rw [hY]
  linear_combination β*hJ

theorem matching_clock_innovation_variance (β a b : ℝ) :
    (1-β)*(a-((1-β)*a+β*b))^2+β*(b-((1-β)*a+β*b))^2=β*(1-β)*(b-a)^2 := by ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
