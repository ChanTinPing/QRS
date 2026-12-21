module

public import Response.SATGraph.PaidRepair
@[expose] public section

/-!
# Numbering the unused sockets of a bipartite graph

The two sides have a common number of holes. A single numbering per
side works simultaneously for *every* hidden state giving that graph;
no colours are used in the numbering.
-/

open scoped Classical
open Finset Fintype Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph.Bipartite
open Pairing

variable {A L R I : Type}

def side : L ⊕ R → Bool := Sum.elim (fun _ => false) (fun _ => true)

theorem side_eq (l : L → A) (r : R → A) (z : L ⊕ R) : (col l r z).1 = side z := by
  cases z <;> rfl

abbrev Open (G : Graph (L ⊕ R)) (b : Bool) :=
  {z : L ⊕ R // side z = b ∧ ∀ y, ¬ G z y}

section Counts

variable [Fintype L] [Fintype R] [Fintype A] [Fintype I]

theorem pile_total (v : I → A) : ∑ a, pile v a = card I := by
  simp only [pile_eq]
  rw [sum_comm]
  simp

theorem open_total (l : L → A) (r : R → A) (P : Pairing flip (col l r)) (b : Bool) :
    card (Open P.adj b) = ∑ a, P.stock (b,a) := by
  let e : (Σ a, P.Supply (b,a)) ≃ Open P.adj b :=
    { toFun := fun ⟨_,z⟩ => ⟨z.val,by rw [← side_eq l r,z.property.1],z.property.2⟩
      invFun := fun z => ⟨(col l r z.val).2,z.val,Prod.ext
        ((side_eq _ _ _).trans z.property.1) rfl,z.property.2⟩
      left_inv := by
        rintro ⟨a,⟨z,h,_⟩⟩
        have : (col l r z).2 = a := congrArg Prod.snd h
        subst a
        rfl
      right_inv := fun _ => rfl }
  rw [← card_congr e,Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro a _
  unfold stock
  congr 1
  exact Subsingleton.elim _ _

theorem open_size (l : L → A) (r : R → A) (u : I → A)
    (P : Pairing flip (col l r)) (hP : P.stock = tally l r (pile u))
    (hu : ∀ a, pile u a ≤ cap l r a)
    {H : ℕ} (hl : card L = card I + H) (hr : card R = card I + H) (b : Bool) :
    card (Open P.adj b) = H := by
  have h := sum_congr (s₁ := univ) rfl
    (fun a _ => paired_count l r a _ (hu a) b)
  rw [sum_add_distrib,pile_total] at h
  rw [open_total l r,hP]
  cases b
  · simp only [pile_false,pile_total] at h
    omega
  · simp only [pile_true,pile_total] at h
    omega

end Counts

variable (G : Graph (L ⊕ R)) (slots : ∀ b, I ≃ Open G b)

def site (b : Bool) : I ↪ L ⊕ R where
  toFun i := (slots b i).val
  inj' := fun _ _ h => (slots b).injective (Subtype.ext h)

theorem site_inj {a b : Bool} {i j : I} (h : site G slots a i = site G slots b j) : i = j := by
  have eq : a = b := ((slots a i).property.1.symm.trans (congrArg side h)).trans
    (slots b j).property.1
  subst b
  exact (site G slots a).injective h

def board : Tables (Bool × A) I (L ⊕ R) where
  pick a := site G slots a.1
  separate := fun h => site_inj G slots h

theorem board_exact (l : L → A) (r : R → A) (P : Pairing flip (col l r)) (e : P.adj = G) :
    (board G slots).Exact P := by
  constructor
  · intro a i y
    rw [e]
    exact (slots a.1 i).property.2 y
  · intro z hz
    have h : ∀ y, ¬ G z y := by rw [← e]; exact hz
    obtain ⟨i,hi⟩ := (slots (col l r z).1).surjective ⟨z,(side_eq l r z).symm,h⟩
    exact ⟨i,congrArg Subtype.val hi⟩

end Response.SATGraph.Bipartite
