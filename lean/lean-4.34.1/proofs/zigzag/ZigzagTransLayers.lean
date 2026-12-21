module

public import ZigzagTransActivate
@[expose] public section

/-! Append a prescribed disjoint layer to a given list of candidates.
This also allows the second, star layer to be charged separately. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard

theorem append_upper {X I : Type} [DecidableEq X] {B : Finset X} {o : X → ℝ}
    {s : I → Finset X} {D A J : Finset I} (hn : ∀ x, 0 ≤ o x) (hb : ∀ i, s i ⊆ B)
    (hd : Disjoint A D) (hj : ∀ i, i ∈ J ↔ i ∈ A ∨ i ∈ D) :
    surv B o s J ≤ surv B o s D * exp (-saving B o s J A) := by
  have e : A ∪ D = J := by ext; exact mem_union.trans (hj _).symm
  have h := upper hn hb hd e.le
  rw [e] at h
  simp only [saving,← sum_neg_distrib,neg_sub]
  exact h

theorem append_lower {X I : Type} [DecidableEq X] {B : Finset X} {o : X → ℝ}
    {s : I → Finset X} {D A J : Finset I} (hn : ∀ x, 0 ≤ o x)
    (hj : ∀ i, i ∈ J ↔ i ∈ A ∨ i ∈ D)
    (small : ∀ i ∈ A, cubeMarginal B o s i ≤ 1/2) :
    surv B o s D * exp (-fullCharge B o s A) ≤ surv B o s J := by
  have e : A ∪ D = J := by ext; exact mem_union.trans (hj _).symm
  exact (lower hn B s D small).trans_eq (congrArg _ e)

def base (Y : Finset (Label n b)) (F : ER.Edges n) (t : EdgeField n) :=
  surv (ER.pairs n) (odds t) (req (Zigzag.holes Y)) (unchanged Y F)

theorem base_eq (Y : Finset (Label n b)) (F : ER.Edges n) (t : EdgeField n) (hf : E ⊆ F) :
    base Y F t = surv (ER.pairs n) (odds t) (req (E ∪ Zigzag.holes Y)) (unchanged Y F) := by
  have eq (s) (hs : s ∈ unchanged Y F) :
      req (E ∪ Zigzag.holes Y) s = req (Zigzag.holes Y) s := by
    apply unchanged_req
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp hs).1,fun h =>
      (mem_filter.mp h).2 ((unchanged_disjoint hs).mono_right hf)⟩
  apply oddsProbability_congr
  intro S _
  exact ⟨fun a i hi => by rw [eq i hi]; exact a i hi,
    fun a i hi => by rw [← eq i hi]; exact a i hi⟩

def reduced (Y : Finset (Label n b)) (F E : ER.Edges n) (t : EdgeField n) :=
  surv (ER.pairs n) (odds t) (req (E ∪ Zigzag.holes Y)) (firstList Y F)

theorem reduced_le (Y : Finset (Label n b)) (t : EdgeField n) (hf : E ⊆ F) :
    reduced Y F E t ≤ base Y F t *
      exp (-saving (ER.pairs n) (odds t) (req (E ∪ Zigzag.holes Y)) (firstList Y F) (generic Y F)) := by
  rw [base_eq _ _ _ hf]
  exact append_upper (fun _ => (exp_pos _).le) (fun _ => sdiff_subset.trans (inside_subset _))
    (disjoint_sdiff_self_right.mono_left generic_active) (fun _ => mem_union)

theorem avoid_reduced (Y : Finset (Label n b)) (F E : ER.Edges n) (t : EdgeField n) :
    avoid Y E t ≤ reduced Y F E t := by
  exact surv_anti (o := odds t) (fun _ => (exp_pos _).le) (ER.pairs n)
    (req (E ∪ Zigzag.holes Y)) first_sub

theorem base_lower (Y : Finset (Label n b)) (t : EdgeField n) (hf : E ⊆ F)
    (small : ∀ i ∈ activeList Y F, cubeMarginal (ER.pairs n) (odds t) (req (E ∪ Zigzag.holes Y)) i ≤ 1/2) :
    base Y F t * exp (-fullCharge (ER.pairs n) (odds t) (req (E ∪ Zigzag.holes Y)) (activeList Y F)) ≤
      avoid Y E t := by
  rw [base_eq _ _ _ hf]
  apply append_lower (fun _ => (exp_pos _).le) _ small
  intro i
  constructor
  · intro h
    by_cases a : i ∈ activeList Y F
    · exact Or.inl a
    exact Or.inr (mem_sdiff.mpr ⟨h,a⟩)
  exact fun h => h.elim (fun a => (mem_filter.mp a).1) (fun d => (mem_sdiff.mp d).1)

theorem base_pos (G : Graph n) (F : ER.Edges n) (t : EdgeField n) (b : ℕ) :
    0 < base (seen G b) F t :=
  oddsProbability_avoid_positive (ER.pairs n) (odds t) (fun _ => (exp_pos _).le) _ _
    (fun i hi => observed_nz G b i (mem_sdiff.mp hi).1)
#print axioms reduced_le

end Response.Zigzag.Replica.FibreRepair.Transition
end
