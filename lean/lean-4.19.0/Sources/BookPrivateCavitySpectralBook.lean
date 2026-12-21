module

public import BookPrivateCavityIncidenceSemigroup
public import BookPrivateCavityCutoff
@[expose] public section

namespace JSP960.BookPrivateCavity
open NormedSpace Set MeasureTheory
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay
open JSP960.BookSingleSurvival.Eager
open scoped BigOperators ENNReal

theorem transition_row_norm {R T I : Type*} [Fintype R] [Fintype I]
    (C : PrivateIncidence R T I) {D B : ℝ} (hD : 0 < D) (hB : 0 ≤ B)
    (hCount : ∀ e, ((C.faces e).card : ℝ) / D ≤ B) :
    ‖C.transition D‖ ≤ 2*B := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro e
  rw [C.transition_apply, norm_div, Real.norm_of_nonneg hD.le]
  apply (div_le_iff₀ hD).mpr
  calc
    _ ≤ ∑ v ∈ C.faces e, ‖z (C.left v) + z (C.right v)‖ := norm_sum_le _ _
    _ ≤ ∑ _v ∈ C.faces e, 2*‖z‖ := by
      apply Finset.sum_le_sum
      intro v _
      rw [two_mul]
      exact (norm_add_le _ _).trans
        (add_le_add (norm_le_pi_norm z _) (norm_le_pi_norm z _))
    _ = ((C.faces e).card : ℝ) * (2*‖z‖) := by
      simp [nsmul_eq_mul]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hD).mp (hCount e))
        (show 0 ≤ 2*‖z‖ by positivity)
      linarith

noncomputable def spectralBudget (R : Type*) [Fintype R] (S B η : ℝ) (k : ℕ) : ℝ :=
    (∑ j ∈ Finset.range k, (S * (1+2*S) * (2*B+2))^j * (1+2*S)) +
         Real.sqrt (Fintype.card R) * (S * η)^k * Real.exp (S * η)

theorem spectralBudget_nonneg (R : Type*) [Fintype R] {S B η : ℝ}
    (hS : 0 ≤ S) (hB : 0 ≤ B) (hη : 0 ≤ η) (k : ℕ) :
    0 ≤ spectralBudget R S B η k := by
  unfold spectralBudget
  exact add_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)

theorem transition_spectral_semigroup {R T I X : Type*} [Fintype R] [Fintype I]
    [Fintype X] [Nonempty X] [DecidableEq X]
    (C : PrivateIncidence R T I) (l r : R → X)
    (hdeg : ∀ x, 0 < incidenceDegree l r x) {S D B η : ℝ}
    (hS : 0 ≤ S) (hD : 0 < D) (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hCount : ∀ e, ((C.faces e).card : ℝ) / D ≤ B)
    (hlink : ‖resourceOpEuclidean (C.transition D) -
      resourceOpEuclidean ((incidenceU l r).comp (incidenceV l r))‖ ≤ η)
    (k : ℕ) :
    ∀ t ∈ Icc 0 S, ‖exp ((-t) • C.transition D)‖ ≤ spectralBudget R S B η k := by
  have hs : ‖(incidenceU l r).comp (incidenceV l r)‖ ≤ 2 := by
    calc
      _ ≤ ‖incidenceU l r‖ * ‖incidenceV l r‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (2:ℝ)*1 := mul_le_mul (incidenceU_norm l r) (incidenceV_norm l r)
        (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hr := (norm_sub_le (C.transition D) ((incidenceU l r).comp (incidenceV l r))).trans
    (add_le_add (transition_row_norm C hD hB hCount) hs)
  exact incidence_semigroup (C.transition D) l r hdeg hS hη hr hlink k


def graphEndpoints (g : Graph) : Finset ℕ :=
  (g.toFinset.image Prod.fst) ∪ (g.toFinset.image Prod.snd)

abbrev GraphVertex (g : Graph) := {x // x ∈ graphEndpoints g}

def graphLeft (g : Graph) (e : CutEdge g) : GraphVertex g :=
  ⟨e.1.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ e.2)⟩

def graphRight (g : Graph) (e : CutEdge g) : GraphVertex g :=
  ⟨e.1.2, Finset.mem_union_right _ (Finset.mem_image_of_mem _ e.2)⟩

theorem graphDegree_pos (g : Graph) (x : GraphVertex g) :
    0 < incidenceDegree (graphLeft g) (graphRight g) x := by
  have h : x.1 ∈ graphEndpoints g := x.2
  change x.1 ∈ (g.toFinset.image Prod.fst) ∪ (g.toFinset.image Prod.snd) at h
  rw [Finset.mem_union] at h
  rcases h with hl | hr
  · obtain ⟨z,hz,hx⟩ := Finset.mem_image.mp hl
    let e : CutEdge g := ⟨z,hz⟩
    have he : graphLeft g e = x := Subtype.ext hx
    have h1 : 0 < lhit (graphLeft g) x e + lhit (graphRight g) x e := by
      rw [show lhit (graphLeft g) x e = 1 by simp [lhit,he]]
      linarith [lhit_nonneg (graphRight g) x e]
    unfold incidenceDegree
    exact lt_of_lt_of_le h1 (Finset.single_le_sum
      (fun j _ => add_nonneg (lhit_nonneg (graphLeft g) x j) (lhit_nonneg (graphRight g) x j))
      (Finset.mem_univ e))
  · obtain ⟨z,hz,hx⟩ := Finset.mem_image.mp hr
    let e : CutEdge g := ⟨z,hz⟩
    have he : graphRight g e = x := Subtype.ext hx
    have h1 : 0 < lhit (graphLeft g) x e + lhit (graphRight g) x e := by
      rw [show lhit (graphRight g) x e = 1 by simp [lhit,he]]
      linarith [lhit_nonneg (graphLeft g) x e]
    unfold incidenceDegree
    exact lt_of_lt_of_le h1 (Finset.single_le_sum
      (fun j _ => add_nonneg (lhit_nonneg (graphLeft g) x j) (lhit_nonneg (graphRight g) x j))
      (Finset.mem_univ e))


noncomputable local instance : DecidableEq Offer := Classical.decEq _

variable {Root : Type*} [Fintype Root] [DecidableEq Root] {g : Graph} {os : List Offer} {L : ℕ}

theorem canonical_private_book_with_good_link
    (hw : ∀ a ∈ os.toFinset, Eligible g a) (edgeWitness : CutEdge g) (tags : List Root)
    (e : Root → CutEdge g) (m : ℕ) (hn : 2*m = 0 ∨ 2*m - 1 ≤ L)
    {D r δ B η : ℝ} (k : ℕ) (hD : 0 < D) (hr0 : 0 < r) (hr : r ≤ 1/4)
    (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hLink : ‖resourceOpEuclidean (((physicalCatalog g os.toFinset hw).toPrivateIncidence
        (cutCatalog_incidence _ _ _)).transition D) -
      resourceOpEuclidean ((incidenceU (graphLeft g) (graphRight g)).comp
        (incidenceV (graphLeft g) (graphRight g)))‖ ≤ η)
    (hCount : ∀ e, (((physicalCatalog g os.toFinset hw).offers e).card : ℝ)/D ≤ B)
    (hForce : ∀ e, |1 - (((physicalCatalog g os.toFinset hw).offers e).card : ℝ)/D| ≤ δ)
    (hmin : ∀ e, 2 ≤ ((physicalCatalog g os.toFinset hw).offers e).card)
    (hSmall : spectralBudget (CutEdge g) (normalizedFinalTime D) B η k * normalizedFinalTime D *
        (δ + B * (3 * (8 * normalizedFinalTime D / D) + 400 * r^2)) +
        8 * normalizedFinalTime D / D < r)

    (hm : 2 * (2 * (B * D))^2 ≤ (m : ℝ) + 1)
    {ε : ℝ}
    (hε : 2 * r * benchmark D 1 + (B * D) *
      (1/2 : ℝ)^m ≤ ε * benchmark D 1)
    (hε1 : ε ≤ 1) :
    let J := tags.toFinset
    let mass := ((Measure.pi (fun _ : Address Root g os L => clockMeasure))
      {get | ((book (fun o => catalog (nextCall o)) (2*m)
        (rootInput tags (fun tag => {e tag}) (1:ℝ))).run get).2 = true}).toReal
    (1 - ε)^J.card ≤ mass / benchmark D 1 ^ J.card ∧
      mass / benchmark D 1 ^ J.card ≤ (1 + ε)^J.card := by
  let : Nonempty (GraphVertex g) := ⟨graphLeft g edgeWitness⟩
  let C := physicalCatalog g os.toFinset hw
  let A := C.toPrivateIncidence (cutCatalog_incidence _ _ _)
  have hS := (normalizedFinalTime_pos hD).le
  apply canonical_private_book_calibrated_even hw tags e m hn hD hr0 hr hδ hB
    (spectralBudget_nonneg (CutEdge g) hS hB hη k) _ hCount hForce hmin hSmall hm hε hε1
  apply transition_spectral_semigroup A (graphLeft g) (graphRight g) (graphDegree_pos g)
    hS hD hB hη _ hLink k
  intro i

  have hcard : (A.faces i).card = (C.offers i).card :=
    toPrivateIncidence_card C (cutCatalog_incidence _ _ _) i
  rw [hcard]
  exact hCount i

end JSP960.BookPrivateCavity

