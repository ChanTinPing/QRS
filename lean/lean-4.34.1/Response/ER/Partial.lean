module

public import Response.ER.Edges
@[expose] public section
open Real Finset
noncomputable section
namespace Response.ER.Delay
open Probe
variable {V C : Type} [Fintype V] [DecidableEq V]
def gone (σ : V → Option C) := univ.filter (fun v => (σ v).isNone)
def proper (G : Graph V) (σ : V → Option C) :=
  ∀ e ∈ G, ∀ i, σ e.1 ≠ some i ∨ σ e.2 ≠ some i

def base (C : Type) (v : V) (j : ℕ) (G : Graph V) : Family V C :=
  {σ | σ v = none ∧ (gone σ).card ≤ j+1 ∧ proper G σ}

open scoped Classical in
def live (C : Type) (v : V) (j : ℕ) (G : Graph V) : ℝ :=
  if (base C v j G).Nonempty then 1 else 0

open scoped Classical in
def lost (C : Type) (j : ℕ) (G : Graph V) : ℝ :=
  if ∃ σ : V → Option C, (gone σ).card ≤ j ∧ proper G σ then 0 else 1

omit [Fintype V] in
theorem proper_edge (G : Graph V) (x y : V) (σ : V → Option C) :
    proper (edge x y G) σ ↔ proper G σ ∧ ∀ i, σ x ≠ some i ∨ σ y ≠ some i := by
  constructor
  · intro h
    exact ⟨fun e he => h e (by simp [edge,he]), h (x,y) (by simp [edge])⟩
  rintro ⟨hg,h⟩ e he i
  simp only [edge,mem_insert] at he
  rcases he with rfl|rfl|he
  · exact h i
  · exact (h i).symm
  exact hg e he i

theorem base_edge (G : Graph V) (v x y : V) (j : ℕ) :
    base C v j (edge x y G) = hit x y (base C v j G) := by
  ext σ
  simp [base,hit,proper_edge,and_assoc]

theorem live_star (G : Graph V) (v x : V) (j : ℕ) :
    live C v j (edge v x G) = live C v j G := by
  have he : base C v j (edge v x G) = base C v j G := by
    rw [base_edge]
    ext σ
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h,fun _ => Or.inl (by rw [h.1]; simp)⟩
  have h : (base C v j (edge v x G)).Nonempty ↔ (base C v j G).Nonempty :=
    congrArg Set.Nonempty he |>.to_iff
  unfold live
  split <;> split <;> first | rfl | tauto

theorem live_dec (G : Graph V) (v x y : V) (j : ℕ) :
    live C v j (edge x y G) ≤ live C v j G := by
  unfold live
  split
  · rename_i h
    rw [base_edge] at h
    obtain ⟨σ,hσ⟩ := h
    rw [ite_eq_left (show (base C v j G).Nonempty from ⟨σ,hσ.1⟩)]
  split <;> norm_num

theorem restore {G : Graph V} {v : V} {j : ℕ} {σ : V → Option C}
    (hG : G ∈ clear v) (hσ : σ ∈ base C v j G) (i : C) :
    (gone (Function.update σ v (some i))).card ≤ j ∧
      proper G (Function.update σ v (some i)) := by
  have he : gone (Function.update σ v (some i)) = (gone σ).erase v := by
    ext w
    by_cases hw : w = v
    · subst w; simp [gone]
    simp [gone,hw]
  constructor
  · have hv : v ∈ gone σ := by simp [gone,hσ.1]
    rw [he,card_erase_of_mem hv]
    have h := hσ.2.1
    omega
  intro e he i'
  rw [Function.update_of_ne (hG e he).1,Function.update_of_ne (hG e he).2]
  exact hσ.2.2 e he i'

variable [Nontrivial V]

def Stable (v : V) (f : Graph V → ℝ) := ∀ x G, f (edge v x G) = f G

theorem same (v : V) {f : Graph V → ℝ} (h : Stable v f) :
    (skip v).L f = (draw V).L f := by
  have ht : (star v).L f = f := by
    ext G
    change avg (off v) (fun y => f (edge v y G)) = _
    simp only [h _ _,avg_const]
  simp [skip,rest,ht]

theorem stable_next (v : V) {f : Graph V → ℝ} (h : Stable v f) :
    Stable v ((draw V).L f) := by
  intro x G
  change avg (uniform V) (fun y => avg (off y) (fun z => f (edge y z (edge v x G)))) = _
  simp_rw [edge_comm _ _ v x,h _ _]
  rfl

theorem agree (v : V) {f : Graph V → ℝ} (h : Stable v f) (u : ℕ) :
    H (skip v) f u = H (draw V) f u ∧ Stable v (H (skip v) f u) := by
  induction u with
  | zero => exact ⟨rfl,h⟩
  | succ u ih =>
    rw [H_step,H_step,same v ih.2]
    exact ⟨congrArg _ ih.1,stable_next v ih.2⟩

theorem product (v : V) {f : Graph V → ℝ} (h : Stable v f) (d : Graph V → ℝ) (k : ℕ) :
    (((star v).L : Op _)^k) (d*f) = (((star v).L : Op _)^k) d * f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',_root_.mul_apply_eq_comp,ih,_root_.mul_apply_eq_comp]
    ext G
    let r := (((star v).L : Op _)^k) d
    change avg (off v) (fun y => r (edge v y G) * f (edge v y G)) = _
    simp only [h _ _,scale_right]
    rfl
omit [Nontrivial V] in
theorem base_stable (v : V) (j : ℕ) : Stable v (live C v j) := fun x G => live_star G v x j

theorem live_step (v : V) (j : ℕ) : (skip v).L (live C v j) ≤ live C v j := by
  rw [same v (base_stable _ _)]
  intro G
  exact (Probe.mono (uniform V) (g := fun _ => live C v j G)
    (fun x => (Probe.mono (off x) (g := fun _ => live C v j G)
      (fun y => live_dec G v x y j)).trans_eq (avg_const _ _))).trans_eq (avg_const _ _)
end Response.ER.Delay
