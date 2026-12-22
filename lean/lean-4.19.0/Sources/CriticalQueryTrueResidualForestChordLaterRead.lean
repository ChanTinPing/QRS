module

public import CriticalQueryTrueResidualForestChordExpandedPath
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*}

/-- A clean chord's later endpoint avoids equality of its newly read
parent label with the fixed opposite endpoint. If the equality occurs,
the clean test simply has zero mass. -/
def forestLaterClean (G : SimpleGraph X) (p : Option X) (a z : X) : Prop :=
  G.Adj a z ∧ p.elim True (fun x=>x≠a)

theorem forest_clean_chord_later_parent (G : SimpleGraph X) (t : ForestShape)
    (f : ForestLabeling X t) (i j : ForestPosition t)
    (h : forestCleanChord G t f i j) :
    forestLaterClean G (forestPosParentLabel t f none j) (forestPosLabel t f i) (forestPosLabel t f j) := by
  refine ⟨h.1,?_⟩
  unfold forestPosParentLabel
  cases he : forestPosParent t j with
  | none => trivial
  | some a =>
    exact (h.2.1 a (forest_pos_parent_is_edge t j a he).1).symm

theorem forest_later_clean_root_mass (H : Finset X) (G : SimpleGraph X)
    (a : X) (μ : X→ℝ) (B : ℕ) (u : ℝ)
    (hu : 0≤u) (hμ : ∀ z∈H,μ z≤u)
    (hB : (H.filter (G.Adj a)).card≤B) :
    ∑ z∈H.filter (forestLaterClean G none a),μ z ≤ (B:ℝ)*u := by
  classical
  have he : H.filter (forestLaterClean G none a)=H.filter (G.Adj a) := by
    ext z
    simp [forestLaterClean]
  rw [he]
  calc
    _ ≤ ∑ z∈H.filter (G.Adj a),u := sum_le_sum (fun z hz=>hμ z (mem_filter.mp hz).1)
    _ = ((H.filter (G.Adj a)).card:ℝ) * u := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hB) hu

theorem forest_later_clean_nonroot_mass (H : Finset X) (G : SimpleGraph X)
    (a v : X) (K : X→ℝ) (B : ℕ) (u : ℝ)
    (hu : 0≤u) (hK : ∀ z∈H,K z≤u)
    (hSupp : ∀ z∈H,¬G.Adj v z→K z=0)
    (hB : v≠a → (H.filter (fun z=>G.Adj v z ∧ G.Adj a z)).card≤B) :
    ∑ z∈H.filter (forestLaterClean G (some v) a),K z ≤ (B:ℝ)*u := by
  classical
  by_cases h : v=a
  · have hz : H.filter (forestLaterClean G (some v) a)=∅ := by
      ext z
      simp [forestLaterClean,h]
    rw [hz,sum_empty]
    positivity
  · have he : H.filter (forestLaterClean G (some v) a)=H.filter (G.Adj a) := by
      ext z
      simp [forestLaterClean,h]
    rw [he]
    have he' : (∑ z∈H.filter (G.Adj a),K z) =
        ∑ z∈H.filter (fun z=>G.Adj v z ∧ G.Adj a z),K z := by
      symm
      apply sum_subset
      · intro z hz
        exact mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.2⟩
      · intro z hz hf
        obtain ⟨hh,ha⟩ := mem_filter.mp hz
        exact hSupp z hh (fun h=>hf (mem_filter.mpr ⟨hh,h,ha⟩))
    rw [he']
    exact forest_chord_two_test_conditional H G.Adj K v a u hK B (hB h) hu

theorem forest_later_clean_physical_mass (H : Finset X) (G : SimpleGraph X)
    (a v : X) (hv : v∈H) (B : ℕ) (d : ℝ) (hd : 0<d)
    (hD : ∀ x∈H,d≤forestHostDegree H (forestAdjMatrix G) x)
    (C : X→ℝ) (hC : ∀ z∈H, (3/4:ℝ)≤C z ∧ C z≤5/4)
    (hB : v≠a → (H.filter (fun z=>G.Adj v z ∧ G.Adj a z)).card≤B) :
    ∑ z∈H.filter (forestLaterClean G (some v) a),
      forestTiltedKernel H (forestHostTransition H (forestAdjMatrix G)) C v z≤(B:ℝ)*(5/(3*d)) := by
  classical
  apply forest_later_clean_nonroot_mass H G a v _ B _ (by positivity)
    (fun z hz=>forest_actual_marked_atom H G C d hd hD hC v z hv hz) _ hB
  intro z hz h
  simp [forestTiltedKernel,forestHostTransition,forestAdjMatrix,h]

/-- Integrate tests at separate later reveal steps. Each step sees the
complete earlier history, so no conditional independence of the tests
is required. -/
def forestRevealProduct (H : Finset X) (P : ℕ→List X→X→ℝ)
    (T : ℕ→List X→X→Prop) : ℕ→ℕ→List X→ℝ
  | 0, _, _ => 1
  | n+1,j,h => ∑ x∈H.filter (T j h),
      P j h x*forestRevealProduct H P T n (j+1) (x::h)

theorem forest_reveal_product_upper (H : Finset X) (P : ℕ→List X→X→ℝ)
    (T : ℕ→List X→X→Prop) (B : ℕ→ℝ)
    (hB : ∀ j,0≤B j) (hP : ∀ j h x,x∈H → 0≤P j h x)
    (hTest : ∀ j h, (∀ x∈h,x∈H) → ∑ x∈H.filter (T j h),P j h x≤B j)
    (n j : ℕ) (h : List X) (hh : ∀ x∈h,x∈H) :
    forestRevealProduct H P T n j h ≤ ∏ k∈range n,B (j+k) := by
  classical
  induction n generalizing j h with
  | zero => simp [forestRevealProduct]
  | succ n ih =>
    have hp : 0≤∏ k∈range n,B ((j+1)+k) := prod_nonneg (fun k hk=>hB _)
    rw [forestRevealProduct]
    calc
      _ ≤ ∑ x∈H.filter (T j h),P j h x*(∏ k∈range n,B ((j+1)+k)) := by
        refine sum_le_sum (fun x hx=>mul_le_mul_of_nonneg_left (ih (j+1) (x::h) ?_) (hP _ _ _ (mem_filter.mp hx).1))
        intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact (mem_filter.mp hx).1
        · exact hh y hy
      _ ≤ B j*(∏ k∈range n,B ((j+1)+k)) := by
        rw [←sum_mul]
        exact mul_le_mul_of_nonneg_right (hTest j h hh) hp
      _ = _ := by
        rw [Finset.prod_range_succ']
        simp only [Nat.add_zero]
        rw [mul_comm (B j)]
        congr 1
        exact prod_congr rfl (fun k hk=>by rw [show (j+1)+k=j+(k+1) from by omega])

/-- Any specified set of later reveal occasions pays one conditional
small probability per occasion, with all other reveals normalized. -/
theorem forest_reveal_selected_bounds (H : Finset X) (P : ℕ→List X→X→ℝ)
    (T : ℕ→List X→X→Prop) (n : ℕ) (J : Finset ℕ) (hJ : J⊆range n)
    (u : ℝ) (hu : 0≤u)
    (hP : ∀ j h x,x∈H → 0≤P j h x)
    (hNorm : ∀ j h, (∀ x∈h,x∈H) → ∑ x∈H,P j h x=1)
    (hTest : ∀ j∈J,∀ h, (∀ x∈h,x∈H) → ∑ x∈H.filter (T j h),P j h x≤u)
    (h : List X) (hh : ∀ x∈h,x∈H) :
    forestRevealProduct H P T n 0 h≤u^J.card := by
  classical
  let B := fun j=>if j∈J then u else 1
  have hB : ∀ j,0≤B j := by
    intro j
    by_cases h : j∈J <;> simp [B,h,hu]
  have he : ∀ j h,(∀ x∈h,x∈H) → ∑ x∈H.filter (T j h),P j h x≤B j := by
    intro j h hh
    by_cases hj : j∈J
    · simpa [B,hj] using hTest j hj h hh
    · simp only [B,ite_eq_right hj]
      rw [←hNorm j h hh]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x hx _=>hP _ _ _ hx)
  have hU := forest_reveal_product_upper H P T B hB hP he n 0 h hh
  rw [show (∏ k∈range n,B (0+k))=∏ k∈range n,B k from by simp] at hU
  have hProd : (∏ k∈range n,B k)=u^J.card := by
    rw [←prod_subset hJ (fun j hj hj'=>ite_eq_right hj')]
    simp
  exact hProd ▸ hU

end
end JSP960.CriticalQuery.FixedSample

