module

public import Response.ER.Balance
public import Response.ER.Component
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.ER.Warning.Net
open Balance
variable {S V C T L : Type} [Fintype V] [Fintype C] [Fintype T]
    {G : Net S V} {h : V → Option C} {m : S → Option C} {b : V → L}

theorem card_extensions (H : G.Valid m h) (hr : ∀ i, G.rev i ≠ i) (B : Finset V)
    (hs : ∀ v ∈ B, h v = none)
    (hb : ∀ i, G.residual m i → G.src i ∉ B) :
    2^B.card ≤ Fintype.card (G.Extensions m) := by
  obtain ⟨F,hi,he⟩ := choices H hr B hs hb
  let φ : (B → Bool) → G.Extensions m := fun x => ⟨F x,he x⟩
  have hf : Function.Injective φ := fun _ _ h => hi (congrArg Subtype.val h)
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] using
    Fintype.card_le_of_injective φ hf

def block (b : V → L) (x : V) := univ.filter fun y => b y = b x

def observe (G : Net S V) (m : S → Option C) (f : T → V → C → ℝ)
    (t : T) (v : V) (a : G.Extensions m) := f t v (a.val v)

theorem plentiful (H : G.Valid m h) (hr : ∀ i, G.rev i ≠ i) (B : Finset V)
    (hs : ∀ v ∈ B, h v = none)
    (hb : ∀ i, G.residual m i → G.src i ∉ B) (hc : Stable b G m)
    (f : T → V → C → ℝ) (hf : ∀ t v c, f t v c ∈ Set.Icc (0:ℝ) 1)
    {δ : ℝ} (hd : 0 < δ)
    (hcost : 2 * Fintype.card T * ∑ i, ((block b i).card:ℝ) ≤ δ^2) :
    2^B.card ≤ 2 * (balanced (G.observe m f) δ).card := by
  let := positive H hr
  apply (card_extensions H hr B hs hb).trans
  apply simultaneous _ (fun t v w => hf t v _) (block b) _ hd hcost
  intro t v w hn
  have hne : b w ≠ b v := by simpa [block] using hn
  exact ⟨exchange hc v,fun x => congrArg (f t v) (first hc v x),
    fun x => congrArg (f t w) (outside hc hne x)⟩
end Response.ER.Warning.Net
