module

public import RegularTapeSwitch
public import Response.Regular.JoinedCounts
@[expose] public section

/-! Exact formula for a local atom in a star histogram tilt of a matching. -/
open Finset Equiv
open scoped Classical
noncomputable section
namespace Response.Regular.PairingLimit.Planted

variable {U A W : Type} [Fintype U] [DecidableEq U] [DecidableEq A]
    [Fintype W] [DecidableEq W] {n d : ℕ}

def spent (c : U → A) (a : U) (L : List (U × U)) (b : U) :=
  ((a :: endpoints L).toFinset.filter fun i => c i = c b).card

def correction (rev : A → A) (c : U → A) (h : A → ℕ) : List (U × U) → ℝ
  | [] => 1
  | (a,b)::L =>
    (if c b = rev (c a) then ((h (c b) - spent c a L b : ℕ) : ℝ)⁻¹ else 0) *
      correction rev c h L

theorem available_card (c : U → A) (a : U) (L : List (U × U)) (b : U) :
    (available c a L b).card = histogram c (c b) - spent c a L b := by
  let S := (a :: endpoints L).toFinset
  let T := univ.filter (fun i => c i = c b)
  have he : available c a L b = T \ (S.filter fun i => c i = c b) := by
    ext x
    simp only [available,T,S,mem_sdiff,mem_filter,mem_univ,true_and]
    tauto
  have sub : (S.filter fun i => c i = c b) ⊆ T := fun _ h =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  rw [he,card_sdiff_of_subset sub,histogram,Fintype.card_subtype]
  rfl

theorem likelihood_eq (rev : A → A) (c g : U → A) (L : List (U × U))
    (h : ∀ i ∈ endpoints L, c i = g i) :
    likelihood rev c L = correction rev g (histogram c) L := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨a,b⟩ := e
    change ∀ i ∈ a :: b :: endpoints L, c i = g i at h
    have e (i) (hi : i ∈ endpoints L) := h i (by simp [hi])
    have s : spent c a L b = spent g a L b := by
      unfold spent
      apply congrArg Finset.card
      exact filter_congr (fun i hi => by
        have m : i ∈ a :: b :: endpoints L := by
          simp only [List.mem_toFinset,List.mem_cons] at hi ⊢
          tauto
        rw [h _ m,h b (by simp)])
    rw [likelihood,correction,available_card,s,h a (by simp),h b (by simp),ih e]
    by_cases q : g b = rev (g a) <;> simp only [q,↓reduceIte]

def colours (port : W → Fin d → A) (x : Fin n → W) (s : socket n d) :=
  port (x s.1) s.2

variable (τ : socket n d → socket n d) (rev : A → A) (port : W → Fin d → A)
    (tilt : (W → ℕ) → ℝ)

abbrev Sample (W : Type) (n d : ℕ) := (Fin n → W) × Config d n

def density (ω : Sample W n d) :=
  if aligned τ rev (colours port ω.1) ω.2 then tilt (histogram ω.1) else 0

def base (y : Fin n → W) :=
  tilt (histogram y) * matchCount τ rev (colours port y) []

omit [DecidableEq A] in
theorem base_total :
    (∑ y, base τ rev port tilt y) = ∑ ω, density τ rev port tilt ω := by
  rw [Fintype.sum_prod_type]
  simp only [base,matchCount,holds,mul_sum,density,mul_ite,List.not_mem_nil,
    false_implies,implies_true,and_true,mul_one,mul_zero]

omit [Fintype W] [DecidableEq A] in
theorem base_exchangeable : exchangeable (base τ rev port tilt) := by
  intro y σ
  let π := (σ.prodCongr (Equiv.refl (Fin d)))
  have eq (s : socket n d) : colours port y (π s) = colours port (y ∘ σ) s := rfl
  unfold base
  rw [histogram_comp]
  congr 1
  unfold matchCount
  rw [← Equiv.sum_comp (Equiv.mulLeft π)
    (fun z => if aligned τ rev (colours port y) z ∧ holds τ [] z then (1:ℝ) else 0)]
  refine sum_congr rfl fun z _ => ?_
  simp only [Equiv.coe_mulLeft,aligned_perm τ rev _ z π _ eq,holds,List.not_mem_nil,
    false_implies,implies_true,and_true]

def atom (P : Marked.Pattern n d) (x : Fin n → W) :=
  ∑ ω : Sample W n d,
    if Marked.pinned (mate τ ω.2) P ∧ specified x ω.1 (vertices P)
    then density τ rev port tilt ω else 0

def multiplier (P : Marked.Pattern n d) (x : Fin n → W) (h : W → ℕ) :=
  correction rev (colours port x) (joinedCounts port h) P.toList

private theorem fixed_word (inv : Function.Involutive τ) (free : ∀ i, τ i ≠ i)
    (P : Marked.Pattern n d) (nd : (endpoints P.toList).Nodup) (x y : Fin n → W) :
    (∑ σ : Config d n,
      if Marked.pinned (mate τ σ) P ∧ specified x y (vertices P)
      then density τ rev port tilt (y,σ) else 0) =
    if specified x y (vertices P) then
      base τ rev port tilt y * multiplier rev port P x (histogram y) else 0 := by
  by_cases same : specified x y (vertices P)
  · have eq : ∀ i ∈ endpoints P.toList, colours port y i = colours port x i := by
      intro i hi
      obtain ⟨p,hp,e⟩ := List.mem_flatMap.mp hi
      have m := mem_toList.mp hp
      have v : i.1 ∈ vertices P := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at e
        rcases e with rfl|rfl
        · exact mem_union_left _ (mem_image_of_mem _ m)
        · exact mem_union_right _ (mem_image_of_mem _ m)
      unfold colours
      rw [same _ v]
    have hist : histogram (colours port y) = joinedCounts port (histogram y) :=
      hist_join port y (Equiv.refl (socket n d))
    have step := matches_exact τ rev (colours port y) inv free _ nd
    rw [likelihood_eq _ _ _ _ eq,hist] at step
    rw [ite_eq_left same,base,multiplier,mul_assoc,mul_comm (matchCount _ _ _ []),← step]
    unfold matchCount
    rw [mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    simp only [same,and_true,density,Marked.pinned,holds,mem_toList]
    split_ifs <;> first | tauto | ring
  · simp [same]

/-- The order of the list of pinned pairs does not influence this identity.
Stars are sampled without replacement, then the pins consume available ports. -/
theorem atom_exact (inv : Function.Involutive τ) (free : ∀ i, τ i ≠ i)
    (P : Marked.Pattern n d) (nd : (endpoints P.toList).Nodup) (x : Fin n → W) :
    (n.descFactorial (vertices P).card : ℝ) * atom τ rev port tilt P x =
    ∑ y, base τ rev port tilt y * multiplier rev port P x (histogram y) *
      placements x (vertices P) (histogram y) := by
  rw [atom,Fintype.sum_prod_type]
  simp_rw [fixed_word τ rev port tilt inv free P nd x]
  have e : exchangeable (fun y =>
      base τ rev port tilt y * multiplier rev port P x (histogram y)) := by
    intro y σ
    simp only [histogram_comp,base_exchangeable τ rev port tilt y σ]
  simpa only [Fintype.card_fin] using tape_exact x (vertices P) _ e

#print axioms atom_exact
end Response.Regular.PairingLimit.Planted
