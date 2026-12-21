module

public import Response.ER.ManyBits
public import Response.ER.Distinguish
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
namespace Response.ER.Warning.Net
variable {S V C : Type} (G : Net S V) [Fintype S] [Fintype V]

def exceptional (m : S → Option C) := univ.filter (G.exposed m)

theorem mem_exceptional (m : S → Option C) (v : V) :
    v ∈ G.exceptional m ↔ G.exposed m v := by simp [exceptional]

theorem fixed_extension {bad : Finset S} {g : ℕ} (hg : 0 < g) (hs : G.locallySparse bad g)
    (A : Finset (S → Option C)) (f : V → C)
    (ha : ∀ m ∈ A, ∃ h, G.Valid m h) (hf : ∀ m ∈ A, G.extendsList m f)
    (B : Finset V) (he : ∀ m ∈ A, G.exceptional m = B) :
    A.card ≤ 2^(bad.card + Fintype.card S / g) := by
  rcases A.eq_empty_or_nonempty with h|⟨n,hn⟩
  · simp [h]
  obtain ⟨k,hk⟩ := ha n hn
  apply G.count_centre hg hs k
  intro m hm
  obtain ⟨h,hh⟩ := ha m hm
  have eq : h = k := by
    apply unique_centre hh hk (hf _ hm) (hf _ hn)
    intro v
    rw [← mem_exceptional,← mem_exceptional,he m hm,he n hn]
  exact eq ▸ hh

theorem multiplicity {bad : Finset S} {g r : ℕ} (hg : 0 < g) (hs : G.locallySparse bad g)
    (A : Finset (S → Option C)) (f : V → C)
    (ha : ∀ m ∈ A, ∃ h, G.Valid m h) (hf : ∀ m ∈ A, G.extendsList m f)
    (he : ∀ m ∈ A, (G.exceptional m).card ≤ r) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    (A.card:ℝ) * t^r ≤ (t+1)^Fintype.card V * 2^(bad.card + Fintype.card S / g) := by
  let M := bad.card + Fintype.card S / g
  let L := fun B : Finset V => A.filter (fun m => G.exceptional m = B)
  have eq : ∑ B : Finset V, (L B).card = A.card := by
    simp only [L,card_filter]
    rw [sum_comm]; simp
  have hw : ∑ B : Finset V, t^B.card = (t+1)^Fintype.card V := by
    have h := prod_add (s := (univ : Finset V)) (fun _ => t) (fun _ => (1:ℝ))
    simpa using h.symm
  rw [← eq,Nat.cast_sum,sum_mul,← hw,sum_mul]
  apply sum_le_sum
  intro B _
  rcases (L B).eq_empty_or_nonempty with h|⟨m,hm⟩
  · rw [h,card_empty,Nat.cast_zero,zero_mul]
    positivity
  have h₀ := G.fixed_extension hg hs (L B) f
    (fun _ h => ha _ (mem_filter.mp h).1) (fun _ h => hf _ (mem_filter.mp h).1) B
    (fun _ h => (mem_filter.mp h).2)
  have hn : B.card ≤ r := (mem_filter.mp hm).2 ▸ he m (mem_filter.mp hm).1
  rw [mul_comm ((L B).card:ℝ)]
  exact mul_le_mul (pow_le_pow_of_le_one ht.le ht' hn)
    (by exact_mod_cast h₀) (by positivity) (by positivity)
end Response.ER.Warning.Net
