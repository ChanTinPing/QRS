module

public import Response.Regular.ColouredProfile
public import Response.Regular.ColouredTail
public import Response.Regular.ResidualTransfer
@[expose] public section

open Finset Equiv Real Filter Topology Response.ER.Profile Response.ER.Warning
open Response.Regular.Residual Response.Regular.SelfClass
open scoped Classical
noncomputable section
namespace Response.Regular.Coloured

def sparseAt {W V : Type} (G : Net W V) (L : ℕ) (s : ℝ) :=
  ∃ bad : Finset W, G.locallySparse bad L ∧ (bad.card:ℝ) ≤ s

theorem sparse_loss {k : ℕ} (hk : 6 ≤ k) (n : ℕ) {p : ℝ}
    (i : p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)))
    (g : FixedInput (Fin k) n p) {η : ℝ} (he : η ≤ 1) (L : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        (P : StarProfile V E g η) (φ : E × Bool ≃ V × Fin (n+1)) {s : ℝ},
        Fintype.card V = N → 0 < s →
        testedMean φ (typeSet V P.t) (fun σ _ _ => ¬ sparseAt (groupedNet φ σ) L s) ≤
          (2*(branches ((n:ℝ)+1) (2*L)/density k)/s) *
            testedMean φ (typeSet V P.t) (fun _ _ _ => True) := by
  have hp : 0 < k := by omega
  have pos : 0 < density k := by unfold density; positivity
  have u := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const
    (by positivity : 0 < ((n:ℝ)+1)*density k)
  filter_upwards [u.eventually (eventually_gt_atTop (2*((2*L:ℕ):ℝ)))] with N large
  intro V E _ _ _ _ P φ s card hs
  have hl : ∀ a, 2/5 ≤ Fintype.card (Fin k) * plantedLetter (Fin k) p a :=
    letter_lower (by rw [Fintype.card_fin]; exact_mod_cast hk)
      (by simpa only [Fintype.card_fin] using i)
  refine transfer φ _ (fun _ h => P.live h) _ ?_
  intro x hx
  have z := port_floor P he hl φ hx
  rw [Fintype.card_fin] at z
  have deg (v : V) : ((sockets Prod.fst (univ : Finset (V × Fin (n+1))) v).card:ℝ) ≤ n+1 := by
    have sub : sockets Prod.fst (univ : Finset (V × Fin (n+1))) v ⊆
        univ.image (fun i : Fin (n+1) => (v,i)) := by
      intro a ha
      simp only [sockets,mem_filter] at ha
      exact mem_image.mpr ⟨a.2,mem_univ _,Prod.ext ha.2.symm rfl⟩
    have t := (card_le_card sub).trans card_image_le
    rw [card_univ,Fintype.card_fin] at t
    exact_mod_cast t
  have l : 2*((2*L:ℕ):ℝ) < Fintype.card (V × Fin (n+1))*density k := by
    rw [Fintype.card_prod,Fintype.card_fin,card,Nat.cast_mul N (n+1),Nat.cast_add,Nat.cast_one,mul_assoc]
    exact large
  refine le_trans ?_ ((actual φ x).marked_tail Prod.fst (by positivity : 0 ≤ (n:ℝ)+1)
    pos L deg z l hs)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro σ h
  simp only [mem_filter] at h
  exact mem_filter.mpr ⟨h.1,lt_of_not_ge (fun ge => h.2 ⟨_,sparse (groupedNet φ σ) L,ge⟩)⟩

end Response.Regular.Coloured
