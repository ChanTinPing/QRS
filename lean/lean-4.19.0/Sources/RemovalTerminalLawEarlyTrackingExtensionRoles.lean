module

public import RemovalTerminalLawEarlyTrackingExtensionLadder
public import RemovalTerminalLawEarlyTrackingExtensionDrift
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

/-- Live anchored count after appending at a fixed role. -/
noncomputable def attachedRoleCount {I J : Type*} (R : Finset I) (S : I→Finset Edge)
    (role : J→I→Edge) (T : Finset Offer) (g : Graph) (j : J) : ℝ :=
  ((liveRootedExtensions (extendRosterOnRole R S (role j) T) (extendTester S) g).card:ℝ)

/-- Each tested role is counted once. The actual signed incidence
numerator is the sum of centered attached-type counts plus a deterministic
nonnegative collision error, with no graph-law independence input. -/
theorem extension_all_roles_signed {I J : Type*} (R : Finset I) (S : I→Finset Edge)
    (K : Finset J) (role : J→I→Edge) (T : Finset Offer) (g : Graph) (c : ℝ)
    (hk : ∀ x ∈ liveRootedExtensions R S g, (S x).card=K.card)
    (hrole : ∀ x ∈ liveRootedExtensions R S g, Set.BijOn (fun j => role j x) K (S x)) :
    let W := ((liveRootedExtensions R S g).card:ℝ);
    let E := (∑ e ∈ g.toFinset, (rootedIncidence R S g e:ℝ)*(((trackingWedges T g e).card:ℝ)-c))-
      ∑ j ∈ K, (attachedRoleCount R S role T g j-c*W);
    0 ≤ E ∧ E ≤ (K.card:ℝ)*((K.card-1:ℕ):ℝ)*W := by
  classical
  let W := liveRootedExtensions R S g
  let C (e : Edge) := ((trackingWedges T g e).card:ℝ)-c
  let F (j : J) := (∑ x ∈ W, C (role j x))-
    (attachedRoleCount R S role T g j-c*(W.card:ℝ))
  have hperm (x : I) (hx : x∈W) : (∑ e ∈ S x,C e)=∑ j ∈ K,C (role j x) := by
    symm
    obtain ⟨hmap,hinjective,hsurj⟩ := hrole x hx
    apply Finset.sum_bij (fun j _ => role j x)
    · exact hmap
    · intro a ha b hb hab
      exact hinjective ha hb hab
    · intro e he
      obtain ⟨j,hj,hj'⟩ := hsurj he
      exact ⟨j,hj,hj'⟩
    · intro j _
      rfl
  have hF (j : J) (hj : j∈K) :
      0 ≤ F j ∧ F j ≤ ((K.card-1:ℕ):ℝ)*(W.card:ℝ) :=
    live_extendRoster_signed_error R S (role j) T g K.card c hk
      (fun x hx => (hrole x hx).1 hj)
  have hE : (∑ e ∈ g.toFinset, (rootedIncidence R S g e:ℝ)*C e)-
      (∑ j ∈ K, (attachedRoleCount R S role T g j-c*(W.card:ℝ))) = ∑ j ∈ K,F j := by
    rw [←extensionSum_incidence R S g C]
    have H : (∑ x ∈ W, ∑ e ∈ S x,C e)=∑ x ∈ W, ∑ j ∈ K,C (role j x) :=
      Finset.sum_congr rfl hperm
    rw [H,Finset.sum_comm (s:=W) (t:=K)]
    simp only [F, Finset.sum_sub_distrib]
  change 0 ≤ _ ∧ _ ≤ (K.card:ℝ)*((K.card-1:ℕ):ℝ)*(W.card:ℝ)
  rw [hE]
  constructor
  · exact Finset.sum_nonneg fun j hj => (hF j hj).1
  calc
    _ ≤ ∑ _j ∈ K, ((K.card-1:ℕ):ℝ)*(W.card:ℝ) :=
      Finset.sum_le_sum fun j hj => (hF j hj).2
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring

end JSP960.RemovalTerminalLaw
