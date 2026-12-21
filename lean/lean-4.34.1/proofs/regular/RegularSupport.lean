module

public import RegularPatternLimit
@[expose] public section

/-! Any collection of pattern selections using at most j vertices has
size O(n^j), regardless of the number of repeated edges or patterns. -/
open Filter Real Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit


private theorem lift_image {α β : Type} [Fintype α] [DecidableEq β] (f : α → β)
    (s : Finset β) (h : ∀ b ∈ s, ∃ a, f a = b) :
    ∃ t : Finset α, t.image f = s := by
  refine ⟨univ.filter (fun a => f a ∈ s), ?_⟩
  ext b
  constructor
  · intro hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact (mem_filter.mp ha).2
  · intro hb
    obtain ⟨a,rfl⟩ := h b hb
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩

variable {I : Type} [Fintype I] [DecidableEq I] {d n j : ℕ}

abbrev Families (I : Type) (n d : ℕ) := I → Finset (Pins (socket n d))

def vertices (P : Pins (socket n d)) : Finset (Fin n) :=
  P.image (fun e => e.1.1) ∪ P.image (fun e => e.2.1)

def relabel (f : Fin j → Fin n) (A : Families I j d) : Families I n d :=
  fun i => (A i).image fun P => P.image fun e =>
    ((f e.1.1,e.1.2),(f e.2.1,e.2.2))

omit [DecidableEq I] in
private theorem labelled (A : Families I n d) (hj : j ≤ n)
    (hv : (vertices (bundle A)).card ≤ j) :
    ∃ (f : Fin j → Fin n) (B : Families I j d), relabel f B = A := by
  obtain ⟨s,hs,_,hc⟩ := exists_subsuperset_card_eq (subset_univ _) hv
    (by simpa using hj)
  let g : s ≃ Fin j := Fintype.equivFinOfCardEq (by simpa using hc)
  let f (a : Fin j) := (g.symm a).val
  have inv (v : Fin n) (h : v ∈ s) : f (g ⟨v,h⟩) = v := by simp [f]
  refine ⟨f, ?_⟩
  let L (e : socket j d × socket j d) := ((f e.1.1,e.1.2),(f e.2.1,e.2.2))
  have lift (i : I) : ∃ t : Finset (Pins (socket j d)),
      t.image (fun P => P.image L) = A i := by
    refine lift_image _ _ fun P hp => lift_image L P fun e he => ?_
    have hem : e ∈ bundle A :=
      mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨P,hp,he⟩⟩
    have h₁ : e.1.1 ∈ s := hs (mem_union_left _ (mem_image_of_mem _ hem))
    have h₂ : e.2.1 ∈ s := hs (mem_union_right _ (mem_image_of_mem _ hem))
    exact ⟨((g ⟨_,h₁⟩,e.1.2),(g ⟨_,h₂⟩,e.2.2)), by simp [L, inv]⟩
  choose B hB using lift
  exact ⟨B,funext hB⟩

theorem support_bound (S : Finset (Families I n d)) (hj : j ≤ n)
    (hv : ∀ A ∈ S, (vertices (bundle A)).card ≤ j) :
    (S.card : ℝ) ≤ (Fintype.card (Families I j d) : ℝ) * (n:ℝ)^j := by
  let F (z : Families I j d × (Fin j → Fin n)) := relabel z.2 z.1
  have h : S.card ≤ (univ : Finset (Families I j d × (Fin j → Fin n))).card := by
    refine card_le_card_of_surjOn F fun A hA => ?_
    obtain ⟨f,B,he⟩ := labelled A hj (hv A hA)
    exact ⟨(B,f),mem_univ _,he⟩
  rw [card_univ, Fintype.card_prod, show Fintype.card (Fin j → Fin n) = n^j by simp] at h
  exact_mod_cast h


/-- Only the leading class needs an enumeration. For every other compatible
selection, strict edge excess is enough. -/
def LeadingCounts (C : (n : ℕ) → I → Finset (Pins (socket n d))) (r : I → ℝ) : Prop :=
  ∀ k : I → ℕ, ∃ (t : ℕ) (good : (n : ℕ) → Finset (Families I n d)),
    ∀ᶠ n in admissible d, good n ⊆ compatible C k n ∧
      (∀ A ∈ good n, (bundle A).card = t) ∧
      (∀ A ∈ compatible C k n \ good n, (vertices (bundle A)).card < (bundle A).card ∧
        (bundle A).card ≤ t) ∧
      ((good n).card : ℝ) = fresh t n * ((d:ℝ)^t * ∏ i, factMean (r i) (k i))

theorem factorial_of_excess (τ : (n : ℕ) → socket n d → socket n d)
    (C : (n : ℕ) → I → Finset (Pins (socket n d))) (hd : 0 < d)
    (pairs : ∀ᶠ n in admissible d, Function.Involutive (τ n) ∧ ∀ i, τ n i ≠ i)
    (ho : ∀ᶠ n in admissible d, oriented (bundle (C n))) (r : I → ℝ)
    (counts : LeadingCounts C r) :
    FactorialLimits (fun n (_ : Config d n) => (Fintype.card (Config d n) : ℝ)⁻¹)
      (fun n σ => occurrences (τ n) (C n) σ) r (admissible d) := by
  refine factorial_of_counts τ C hd pairs ho r fun k => ?_
  obtain ⟨t,good,hg⟩ := counts k
  refine ⟨t,good,?_,hg.mono (fun _ h => h.2.2.2),?_⟩
  · filter_upwards [hg] with n hn
    refine ⟨hn.1,hn.2.1,fun A hA => ?_⟩
    obtain ⟨hv,ht⟩ := hn.2.2.1 A hA
    exact mem_Icc.mpr ⟨Nat.zero_lt_of_lt hv,ht⟩
  intro j _
  refine ⟨Fintype.card (Families I j d),?_⟩
  have hl : admissible d ≤ atTop := inf_le_left
  filter_upwards [hg,(eventually_ge_atTop j).filter_mono hl] with n hn hj
  refine support_bound _ hj fun A hA => ?_
  obtain ⟨ha,he⟩ := mem_filter.mp hA
  have hv := (hn.2.2.1 A ha).1
  change (bundle A).card = j+1 at he
  omega

#print axioms factorial_of_excess
#print axioms support_bound
end Response.Regular.PairingLimit
