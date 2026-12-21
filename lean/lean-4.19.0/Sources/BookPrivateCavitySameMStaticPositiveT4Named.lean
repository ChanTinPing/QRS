module

public import BookPrivateCavitySameMStaticPositiveT4Finish
public import BookPrivateCavitySameMStaticPositiveT4Physical
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open Filter
set_option maxRecDepth 4096
noncomputable section

theorem t4_finite_pattern {v : ℕ} (H : Finset (Fin v×Fin v))
    (hr : ∀ e∈H,e.1.val<e.2.val)
    (ht : ∀ x y z : Fin v,x≠y → y≠z → x≠z →
      t4UnderlyingAdj H x y → t4UnderlyingAdj H y z → ¬t4UnderlyingAdj H x z)
    (hk : 2≤H.card) (hRange : ((H.card:ℝ)+55)*Timeline.sharedCutEta<1/2)
    (τ : ℝ) (hτ : 0<τ) :
    ∀ᶠ n : ℕ in atTop, ∀ f : Fin v↪Fin n,
      |t4OriginalPositive n (t4PhysicalEdges f H)/(t4Nominal n)^H.card-1|<τ := by
  filter_upwards [t4_uniform_fixed_template_positive H.card v hk hRange τ hτ] with n hn
  intro f
  exact hn _ (t4PhysicalEdges_card f H Fin.val hr) (t4PhysicalEdges_complete f H Fin.val hr)
    (t4PhysicalEdges_triangleFree f H ht) (fun i => (f i).val)
    (t4PhysicalEdges_labels f H id (fun e _ => ⟨⟨e.1,rfl⟩,⟨e.2,rfl⟩⟩))

def t4SixCycle : Finset (Fin 6 × Fin 6) := {(0,1),(1,2),(2,3),(3,4),(4,5),(0,5)}
def t4TwoMatching : Finset (Fin 4 × Fin 4) := {(0,1),(2,3)}
def t4BookOne : Finset (Fin 3 × Fin 3) := {(0,2),(1,2)}
def t4BookTwo : Finset (Fin 4 × Fin 4) := {(0,2),(1,2),(0,3),(1,3)}
def t4BookThree : Finset (Fin 5 × Fin 5) := {(0,2),(1,2),(0,3),(1,3),(0,4),(1,4)}

theorem t4_six_cycle_positive (τ : ℝ) (hτ : 0<τ) :
    ∀ᶠ n : ℕ in atTop, ∀ f : Fin 6↪Fin n,
      |t4OriginalPositive n (t4PhysicalEdges f t4SixCycle)/(t4Nominal n)^t4SixCycle.card-1|<τ := by
  apply t4_finite_pattern
  · decide
  · intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> unfold t4UnderlyingAdj <;> decide
  · decide
  · norm_num [show t4SixCycle.card = 6 by decide, show t4TwoMatching.card = 2 by decide,
      show t4BookOne.card = 2 by decide, show t4BookTwo.card = 4 by decide,
      show t4BookThree.card = 6 by decide, Timeline.sharedCutEta]
  · exact hτ

theorem t4_two_matching_positive (τ : ℝ) (hτ : 0<τ) :
    ∀ᶠ n : ℕ in atTop, ∀ f : Fin 4↪Fin n,
      |t4OriginalPositive n (t4PhysicalEdges f t4TwoMatching)/(t4Nominal n)^t4TwoMatching.card-1|<τ := by
  apply t4_finite_pattern
  · decide
  · intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> unfold t4UnderlyingAdj <;> decide
  · decide
  · norm_num [show t4SixCycle.card = 6 by decide, show t4TwoMatching.card = 2 by decide,
      show t4BookOne.card = 2 by decide, show t4BookTwo.card = 4 by decide,
      show t4BookThree.card = 6 by decide, Timeline.sharedCutEta]
  · exact hτ

theorem t4_book_one_positive (τ : ℝ) (hτ : 0<τ) :
    ∀ᶠ n : ℕ in atTop, ∀ f : Fin 3↪Fin n,
      |t4OriginalPositive n (t4PhysicalEdges f t4BookOne)/(t4Nominal n)^t4BookOne.card-1|<τ := by
  apply t4_finite_pattern
  · decide
  · intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> unfold t4UnderlyingAdj <;> decide
  · decide
  · norm_num [show t4SixCycle.card = 6 by decide, show t4TwoMatching.card = 2 by decide,
      show t4BookOne.card = 2 by decide, show t4BookTwo.card = 4 by decide,
      show t4BookThree.card = 6 by decide, Timeline.sharedCutEta]
  · exact hτ

theorem t4_book_two_positive (τ : ℝ) (hτ : 0<τ) :
    ∀ᶠ n : ℕ in atTop, ∀ f : Fin 4↪Fin n,
      |t4OriginalPositive n (t4PhysicalEdges f t4BookTwo)/(t4Nominal n)^t4BookTwo.card-1|<τ := by
  apply t4_finite_pattern
  · decide
  · intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> unfold t4UnderlyingAdj <;> decide
  · decide
  · norm_num [show t4SixCycle.card = 6 by decide, show t4TwoMatching.card = 2 by decide,
      show t4BookOne.card = 2 by decide, show t4BookTwo.card = 4 by decide,
      show t4BookThree.card = 6 by decide, Timeline.sharedCutEta]
  · exact hτ

theorem t4_book_three_positive (τ : ℝ) (hτ : 0<τ) :
    ∀ᶠ n : ℕ in atTop, ∀ f : Fin 5↪Fin n,
      |t4OriginalPositive n (t4PhysicalEdges f t4BookThree)/(t4Nominal n)^t4BookThree.card-1|<τ := by
  apply t4_finite_pattern
  · decide
  · intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> unfold t4UnderlyingAdj <;> decide
  · decide
  · norm_num [show t4SixCycle.card = 6 by decide, show t4TwoMatching.card = 2 by decide,
      show t4BookOne.card = 2 by decide, show t4BookTwo.card = 4 by decide,
      show t4BookThree.card = 6 by decide, Timeline.sharedCutEta]
  · exact hτ
end
end JSP960.BookPrivateCavity.SameM
