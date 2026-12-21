module

public import Response.ER.MixLaw
public import Response.Overlap.Safety
public import Response.Overlap.FullGap
@[expose] public section
open Real Finset
noncomputable section
namespace Response.Overlap.Shift
variable {I : Type} [Fintype I] {x : I → ℝ} {k d T v δ : ℝ} {y : ℕ → I → ℝ}

def score (k d : ℝ) (x : I → ℝ) (y : ℕ → I → ℝ) := -averageCost k d y + bonus k d x

theorem Rows.allowed (h : Rows k d y x) (hd : 0 ≤ d) (s : Safe T k d v) (δ : ℝ) :
    Allow k d δ v x (score k d x y) := by
  have hk : 0 < k := by linarith [s.size]
  unfold Allow score G
  constructor
  · intro _
    linarith [h.fee hk hd (one_div_pos.mpr hk) T,s.all h.average]
  intro j _
  linarith [h.fee hk hd zero_lt_one T,s.one h.average j]

theorem gap {X : I → I → ℝ} {Y : ℕ → I → I → ℝ}
    (H : Window k d) (h : Bistochastic X) (hk : k = Fintype.card I)
    (hδ : 0 < δ) (hu : δ ≤ 0.001) (ht : 100*exp 2*δ ≤ 0.05)
    (hb : 512 ≤ δ^2*log k)
    (hl : ∃ i j, δ ≤ X i j) (hr : ∃ i, ∀ j, X i j ≤ 1-δ)
    (hY : ∀ n i, Row k (Y n i))
    (hmix : ∀ i j, HasSum (fun n => ER.poissonMass d n * ((n:ℝ)/d*Y n i j)) (X i j)) :
    (∑ i, score k d (X i) (fun n => Y n i))/k ≤ -0.4/k := by
  apply perturbed H h hk hδ hu ht hb hl hr
  intro i
  have hs : Rows k d (fun n => Y n i) (X i) :=
    ⟨fun n => hY n i,⟨hk,h.nn i,h.row i⟩,hmix i⟩
  exact hs.allowed H.nn (setup H hδ hu hb) δ
end Response.Overlap.Shift
