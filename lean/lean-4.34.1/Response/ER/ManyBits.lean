module

public import Response.ER.SendBit
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
@[expose] public section
open Finset
noncomputable section
namespace Response.ER.Warning.Net
variable {S V C : Type} (G : Net S V) [Fintype S]

def back (i j : S) := G.dst i = G.src j ∧ i ≠ G.rev j

def locallySparse (bad : Finset S) (g : ℕ) :=
  ∀ t : Finset S, Circuit.Supported G.back t → Disjoint t bad → g ≤ t.card

theorem count_centre {bad : Finset S} {g : ℕ} (hg : 0 < g) (hs : G.locallySparse bad g)
    (h : V → Option C) (A : Finset (S → Option C)) (ha : ∀ m ∈ A, G.Valid m h) :
    A.card ≤ 2^(bad.card + Fintype.card S / g) := by
  classical
  have hin : Set.InjOn (G.bit h) A := by
    intro m hm m' hm' he
    exact injective (ha m hm) (ha m' hm') he
  rw [← card_image_of_injOn hin]
  apply Circuit.count (G.follows h) bad hg
  · intro t ht hd
    apply hs t _ hd
    refine ⟨ht.1.1,?_⟩
    intro i hi
    obtain ⟨j,hj,h₁,h₂,_⟩ := ht.1.2 i hi
    exact ⟨j,hj,h₁,h₂⟩
  intro b hb
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hb
  exact fixed (ha m hm)

theorem count_range [DecidableEq V] [Fintype V] [Fintype C]
    {bad : Finset S} {g : ℕ} (hg : 0 < g) (hs : G.locallySparse bad g)
    (A : Finset (S → Option C)) (H : (S → Option C) → V → Option C)
    (ha : ∀ m ∈ A, G.Valid m (H m)) (B : Finset V) (h : V → Option C)
    (hh : ∀ m ∈ A, ∀ v ∉ B, H m v = h v) :
    A.card ≤ (Fintype.card C + 1)^B.card * 2^(bad.card + Fintype.card S / g) := by
  classical
  let code : (S → Option C) → (B → Option C) := fun m v => H m v
  have h₀ (a : B → Option C) : (A.filter (fun m => code m = a)).card ≤
      2^(bad.card + Fintype.card S / g) := by
    let full := fun v : V => if hv : v ∈ B then a ⟨v,hv⟩ else h v
    apply G.count_centre hg hs full
    intro m hm
    obtain ⟨hm,hc⟩ := mem_filter.mp hm
    have he : full = H m := by
      funext v
      by_cases hv : v ∈ B
      · simpa [full,hv,code] using (congrFun hc ⟨v,hv⟩).symm
      simp [full,hv,hh m hm v hv]
    exact he.symm ▸ ha m hm
  have hx := sum_le_sum (s := univ) (fun a _ => h₀ a)
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_option,Fintype.card_coe,
    nsmul_eq_mul, Nat.cast_id] at hx
  apply le_trans _ hx
  simp only [card_filter]
  rw [sum_comm]
  simp
end Response.ER.Warning.Net
