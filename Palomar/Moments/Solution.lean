module

public import Response.QRS.MomentClosure
public import Response.QRS.MomentWitness
public import Response.QRS.SeparatedRows
public import Response.QRS.RetentionOrder

@[expose] public section

open Response.ER.Probe (Law avg)
open scoped Classical
noncomputable section

namespace Response.QRS.Separated

variable {J κ : Type} {A X Y : J → Type} [Fintype J] [∀ j, Fintype (A j)]
  [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)] [Fintype κ]

/-- If the row test passes and the experiment has positive mean fee,
all independent matched experiments have the same whole-table word
probabilities through the input moment order. -/
theorem rows_all_words {K : Table A κ} (h : Rows K) (hK : Live K)
    {μ : ∀ j, Law (X j)} {ν : ∀ j, Law (Y j)}
    {p : ∀ j, X j → Posterior (A j)} {q : ∀ j, Y j → Posterior (A j)}
    (hs : 0 < avg (independent μ) fun a => total K (fun j => p j (a j)))
    (ht : 0 < avg (independent ν) fun a => total K (fun j => q j (a j)))
    {k r : ℕ} (hh : ∀ j, FiniteMomentMatch k (μ j) (ν j) (p j) (q j))
    (hr : r ≤ k) (w : Fin r → κ) :
    weighted K μ p w = weighted K ν q w
 :=
  all_words (h.factors hK) hs ht hh hr w

end Response.QRS.Separated
