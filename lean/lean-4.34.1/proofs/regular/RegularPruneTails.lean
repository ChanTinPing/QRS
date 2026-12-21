module

public import RegularPruneFrequency
public import RegularTiltLight
@[expose] public section

/-! Local estimates before averaging over the central window. -/
open Finset Filter Real Equiv Response.ER Response.ER.Profile Response.ER.Warning
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Planted

open Residual Coloured SelfClass

theorem iso_bound (C : ℝ) {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 0.001) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ p : ℝ, |(n:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      ∀ g : FixedInput (Fin k) n p, ∀ η, exp η-1 ≤ δ/2 →
      ∀ᶠ N : ℕ in atTop,
      ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        (φ : E × Bool ≃ V × Fin (n+1)) (x : StarTape V (Fin k) (n+1)),
        Fintype.card V = N → RegularTape g η x →
        (((pairs φ x).filter fun σ => (isolated φ σ x).card < isolatedFloor k N).card:ℝ) ≤
          (4000*k/N) * (pairs φ x).card := by
  filter_upwards [scales C,Twin.limits C hd,eventually_gt_atTop (0:ℕ)] with k r l hk
  intro n p win input g η small
  have y := r n p win input
  have z := l n p win input
  have f := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (floor_pos g η)
  filter_upwards [f.eventually (eventually_gt_atTop 1),eventually_gt_atTop (0:ℕ)]
    with N large pos
  intro V E _ _ _ _ φ x card P
  subst N
  have floor := P.wild_floor φ
  rw [Fintype.card_fin] at floor
  have count : 1 < (wilds x).card := by exact_mod_cast large.trans_le floor
  have soft := (P.centre_bounds z hu small).2.2
  rw [lineMass,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (k:ℝ)] at soft
  have hits := P.hits_cap
  rw [Fintype.card_fin] at hits
  have u := isolated_tail φ x P.live count
    (by positivity : 0 < 0.001 * Fintype.card V / (k:ℝ)) hits
    (by rw [Fintype.card_fin]; exact scalar g (by linarith only [hu,small,add_one_le_exp η]) y (by positivity) floor)
    (floor_budget (k:=k) (N:=Fintype.card V) ((div_le_iff₀ (by positivity)).mpr soft))
  exact u.trans_eq (by congr 1; field_simp; ring)

theorem sparse_bound {k : ℕ} (hk : 6 ≤ k) (n : ℕ) {p : ℝ}
    (i : p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)))
    (g : FixedInput (Fin k) n p) {η : ℝ} (he : η ≤ 1) (L : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        (φ : E × Bool ≃ V × Fin (n+1)) (x : StarTape V (Fin k) (n+1))
        (_ : RegularTape g η x) {s : ℝ},
        Fintype.card V = N → 0 < s →
        (((pairs φ x).filter fun σ => ¬ sparseAt (groupedNet φ σ) L s).card:ℝ) ≤
          (2*(branches ((n:ℝ)+1) (2*L)/Coloured.density k)/s) * (pairs φ x).card := by
  have hp : 0 < k := by omega
  have pos : 0 < Coloured.density k := by unfold Coloured.density; positivity
  have u := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const
    (by positivity : 0 < ((n:ℝ)+1)*Coloured.density k)
  filter_upwards [u.eventually (eventually_gt_atTop (2*((2*L:ℕ):ℝ)))] with N large
  intro V E _ _ _ _ φ x P s card hs
  have hl : ∀ a, 2/5 ≤ Fintype.card (Fin k) * plantedLetter (Fin k) p a :=
    letter_lower (by rw [Fintype.card_fin]; exact_mod_cast hk)
      (by simpa only [Fintype.card_fin] using i)
  have z := P.colour_floor he hl φ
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
  have l : 2*((2*L:ℕ):ℝ) < Fintype.card (V × Fin (n+1))*Coloured.density k := by
    rw [Fintype.card_prod,Fintype.card_fin,card,Nat.cast_mul N (n+1),Nat.cast_add,Nat.cast_one,mul_assoc]
    exact large
  refine le_trans ?_ ((actual φ x).marked_tail Prod.fst (by positivity : 0 ≤ (n:ℝ)+1)
    pos L deg z l hs)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro σ h
  simp only [mem_filter] at h
  exact mem_filter.mpr ⟨h.1,lt_of_not_ge (fun ge => h.2 ⟨_,sparse (groupedNet φ σ) L,ge⟩)⟩

theorem block_bound {k n : ℕ} {p η : ℝ} {g : FixedInput (Fin k) n p}
    {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (φ : E × Bool ≃ V × Fin (n+1)) {x : StarTape V (Fin k) (n+1)}
    (P : RegularTape g η x) (l : Light Prod.fst (join x) (wilds x) (size x))
    {s : ℝ} (hs : 0 < s) :
    (((pairs φ x).filter fun σ => ¬ smallBlocks (groupedNet φ σ) (outTape x) s).card:ℝ) ≤
      (Residual.constant k n p η * Fintype.card V / s) * (pairs φ x).card := by
  have z := total_size x
  have t := P.wild_floor φ
  rw [Fintype.card_fin] at z t
  have h := (self φ x).block_tail Prod.fst (join x) (size_one P.live) l
    (floor_pos g η) t z hs
  refine le_trans ?_ (h.trans_eq (by unfold Residual.constant; ring))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro σ hσ
  simp only [mem_filter] at hσ
  obtain ⟨e,fail⟩ := hσ
  exact mem_filter.mpr ⟨e,lt_of_not_ge (fun ge =>
    fail ⟨Residual.labels φ σ x,Residual.compatible P.live (mem_filter.mp e).2,ge⟩)⟩

end Response.Regular.PairingLimit.Planted
