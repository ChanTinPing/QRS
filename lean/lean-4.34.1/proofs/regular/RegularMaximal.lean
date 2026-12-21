module

public import RegularSupport
@[expose] public section

/-! Pattern selections with as many distinct vertices as their prescribed sizes allow. -/

open Finset
open scoped Classical
noncomputable section
namespace Response.Regular.PairingLimit

def totalSize {I : Type} [Fintype I] (L k : I → ℕ) : ℕ :=
  ∑ i, L i * k i

def maximal {I : Type} [Fintype I] [DecidableEq I] {n d : ℕ}
    (C : Families I n d) (L k : I → ℕ) : Finset (Families I n d) :=
  (Fintype.piFinset (fun i => (C i).powersetCard (k i))).filter
    (fun A => (vertices (bundle A)).card = totalSize L k)

end Response.Regular.PairingLimit
