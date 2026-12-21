module

public import Response.ER.Leaf
@[expose] public section
open Finset
namespace Response.ER.Warning.Net
variable {S V C : Type} {G : Net S V} {h : V → Option C} {m : S → Option C}

theorem choices [Fintype V] (H : G.Valid m h) (hr : ∀ i, G.rev i ≠ i) (B : Finset V)
    (hs : ∀ v ∈ B, h v = none)
    (hb : ∀ i, G.residual m i → G.src i ∉ B) :
    ∃ F : (B → Bool) → V → C, Function.Injective F ∧
      ∀ x, G.extendsList m (F x) ∧ ∀ i, F x (G.src i) = F x (G.dst i) →
        G.exposed m (G.src i) ∧ G.exposed m (G.dst i) := by
  classical
  obtain ⟨f,hf,he⟩ := extend H hr
  have ex (v : B) : ∃ c, G.allowed m v c ∧ c ≠ f v := H.alternative (hs v v.property) (f v)
  choose c hc using ex
  let F (x : B → Bool) (v : V) := if hv : v ∈ B then
    if x ⟨v,hv⟩ then c ⟨v,hv⟩ else f v else f v
  have ok (x : B → Bool) : G.extendsList m (F x) := by
    intro v
    unfold F
    split
    · split
      · exact (hc ⟨v,by assumption⟩).1
      exact hf _
    exact hf _
  refine ⟨F,?_,fun x => ⟨ok x,?_⟩⟩
  · intro x y eq
    funext v
    have hop := congrFun eq v.val
    simp only [F,dite_eq_left v.property,Subtype.coe_eta] at hop
    cases ha : x v <;> cases hb' : y v <;> simp_all [(hc v).2,(hc v).2.symm]
  intro i hi
  have hh : G.residual m i := ⟨_,ok x _,hi.symm ▸ ok x _⟩
  have ho : G.dst i ∉ B := hb _ (reversed hh)
  exact he i (by simpa only [F,dite_eq_right (hb i hh),dite_eq_right ho] using hi)

theorem many [Fintype V] (H : G.Valid m h) (hr : ∀ i, G.rev i ≠ i) (B : Finset V)
    (hs : ∀ v ∈ B, h v = none)
    (hb : ∀ i, G.residual m i → G.src i ∉ B) :
    ∃ L : Finset (V → C), L.card = 2^B.card ∧
      ∀ f ∈ L, G.extendsList m f ∧ ∀ i, f (G.src i) = f (G.dst i) →
        G.exposed m (G.src i) ∧ G.exposed m (G.dst i) := by
  classical
  obtain ⟨F,hin,hF⟩ := choices H hr B hs hb
  refine ⟨univ.image F,?_,?_⟩
  · rw [card_image_of_injective _ hin,card_univ,Fintype.card_fun,Fintype.card_bool,
      Fintype.card_coe]
  intro f hf
  obtain ⟨x,_,rfl⟩ := mem_image.mp hf
  exact hF x
end Response.ER.Warning.Net
