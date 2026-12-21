module

public import BookPrivateCavitySameMStaticPositiveT4Named
public import CriticalQueryTrueResidualForestSpectralDeletion
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.CriticalQuery.FixedSample JSP960.CodegreeMomentAssembly
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open Finset Filter

noncomputable section

def t4WalkSupport {m n : ℕ} (f : Fin m→Fin n) (next : Fin m→Fin m) : Finset Edge :=
  univ.image (fun i => canonicalEdge (f i).val (f (next i)).val)

theorem t4WalkSupport_labels {m n : ℕ} (f : Fin m→Fin n) (next : Fin m→Fin m) :
    ∀ e∈t4WalkSupport f next,
      e.1∈Finset.univ.image (fun i=>(f i).val) ∧
      e.2∈Finset.univ.image (fun i=>(f i).val) := by
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  have ha : (f i).val ∈ univ.image (fun i=>(f i).val) := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have hb : (f (next i)).val ∈ univ.image (fun i=>(f i).val) :=
    mem_image.mpr ⟨next i,mem_univ _,rfl⟩
  rcases le_total (f i).val (f (next i)).val with h|h
  · simp [canonicalEdge,min_eq_left h,max_eq_right h,ha,hb]
  · simp [canonicalEdge,min_eq_right h,max_eq_left h,ha,hb]

theorem t4WalkSupport_complete {m n : ℕ} (f : Fin m→Fin n) (next : Fin m→Fin m)
    (hne : ∀ i,f i≠f (next i)) : ∀ e∈t4WalkSupport f next,e∈physicalCompleteGraph n := by
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact physicalCompleteGraph_pair n _ _ (hne i)

theorem t4WalkSupport_hit_iff {m n : ℕ} (f : Fin m→Fin n) (next : Fin m→Fin m)
    (hne : ∀ i,f i≠f (next i)) (g : Graph) :
    t4SeedHit (t4WalkSupport f next) g=true ↔
       ∀ i,(removalSimpleGraph n g).Adj (f i) (f (next i)) := by
  classical
  rw [t4SeedHit_spec]
  constructor
  · intro h i
    exact ⟨hne i,List.mem_toFinset.mp (h (mem_image.mpr ⟨i,mem_univ _,rfl⟩))⟩
  · intro h e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact List.mem_toFinset.mpr (h i).2

theorem t4_uniform_walk_positive (m k : ℕ) (hk : 2≤k)
    (hRange : ((k:ℝ)+55)*Timeline.sharedCutEta<1/2) (τ : ℝ) (hτ : 0<τ) :
    ∀ᶠ n : ℕ in atTop, ∀ (f : Fin m→Fin n) (next : Fin m→Fin m),
      (∀ i,f i≠f (next i)) → (t4WalkSupport f next).card=k →
      (∀ t : Offer,¬faceEdges t⊆t4WalkSupport f next) →
      |t4OriginalPositive n (t4WalkSupport f next)/(t4Nominal n)^k-1|<τ := by
  filter_upwards [t4_uniform_fixed_template_positive k m hk hRange τ hτ] with n hn
  intro f next hne hcard htf
  exact hn _ hcard (t4WalkSupport_complete f next hne) htf _ (t4WalkSupport_labels f next)
end
end JSP960.BookPrivateCavity.SameM
