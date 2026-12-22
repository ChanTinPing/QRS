module

public import BookPrivateCavitySameMStaticTrueDegreeMatchingEnergy
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V]

def afterLinkPair (S : Finset V) (e : V×V) : Finset V := (S.erase e.1).erase e.2

def responseDriftContribution (θ : V→ℝ) (post : (V×V)→V→ℝ)
    (b : (V×V)→ℝ) (e : V×V) (v : V) : ℝ :=
  if v=e.1 ∨ v=e.2 then -b e else θ v-post e v

theorem sum_after_link_pair_split (S : Finset V) (e : V×V)
    (hE : e.1∈S ∧ e.2∈S ∧ e.1≠e.2) (f : V→ℝ) :
    ∑ v∈S,f v=(∑ v∈afterLinkPair S e,f v)+f e.2+f e.1 := by
  have hY : e.2∈S.erase e.1 := mem_erase.mpr ⟨Ne.symm hE.2.2,hE.2.1⟩
  unfold afterLinkPair
  rw [sum_erase_add _ _ hY,sum_erase_add _ _ hE.1]

theorem match_energy_one_generator_term (S : Finset V) (e : V×V)
    (hE : e.1∈S ∧ e.2∈S ∧ e.1≠e.2)
    (θ : V→ℝ) (post : (V×V)→V→ℝ) (b : (V×V)→ℝ) :
    (∑ v∈S,2*θ v*responseDriftContribution θ post b e v)+
      ((∑ v∈afterLinkPair S e,(post e v)^2)-(∑ v∈S,(θ v)^2)) =
    -2*(θ e.1+θ e.2)*b e-(θ e.1)^2-(θ e.2)^2+
      ∑ v∈afterLinkPair S e,(post e v-θ v)^2 := by
  rw [sum_after_link_pair_split S e hE (fun v=>2*θ v*responseDriftContribution θ post b e v),
    sum_after_link_pair_split S e hE (fun v=>(θ v)^2)]
  have he : ∑ v∈afterLinkPair S e,2*θ v*responseDriftContribution θ post b e v =
      ∑ v∈afterLinkPair S e,2*θ v*(θ v-post e v) := by
    apply sum_congr rfl
    intro v hv
    have h := mem_erase.mp hv
    have h' := mem_erase.mp h.2
    simp [responseDriftContribution,h.1,h'.1]
  rw [he]
  simp only [responseDriftContribution,true_or,or_true,ite_true]
  have hN : (∑ v∈afterLinkPair S e,2*θ v*(θ v-post e v))+
      ((∑ v∈afterLinkPair S e,(post e v)^2)-(∑ v∈afterLinkPair S e,(θ v)^2)) =
      ∑ v∈afterLinkPair S e,(post e v-θ v)^2 := by
    rw [←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl (fun _ _=>by ring)
  linarith only [hN]

theorem matching_energy_generator_identity (S : Finset V) (E : Finset (V×V))
    (hE : ∀ e∈E,e.1∈S ∧ e.2∈S ∧ e.1≠e.2)
    (θ dθ : V→ℝ) (post : (V×V)→V→ℝ) (rho b : (V×V)→ℝ)
    (hBackward : ∀ v∈S,dθ v=∑ e∈E,rho e*responseDriftContribution θ post b e v) :
    (∑ v∈S,2*θ v*dθ v)+
      ∑ e∈E,rho e*((∑ v∈afterLinkPair S e,(post e v)^2)-(∑ v∈S,(θ v)^2)) =
    ∑ e∈E,rho e*(-2*(θ e.1+θ e.2)*b e-(θ e.1)^2-(θ e.2)^2+
      ∑ v∈afterLinkPair S e,(post e v-θ v)^2) := by
  have hD : (∑ v∈S,2*θ v*dθ v)=
      ∑ e∈E,rho e*(∑ v∈S,2*θ v*responseDriftContribution θ post b e v) := by
    calc
      _ = ∑ v∈S,∑ e∈E,rho e*(2*θ v*responseDriftContribution θ post b e v) := by
        apply sum_congr rfl
        intro v hv
        rw [hBackward v hv,mul_sum]
        exact sum_congr rfl (fun _ _=>by ring)
      _ = _ := by rw [sum_comm]; simp only [mul_sum]
  rw [hD,←sum_add_distrib]
  apply sum_congr rfl
  intro e he
  rw [←mul_add,match_energy_one_generator_term S e (hE e he)]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
