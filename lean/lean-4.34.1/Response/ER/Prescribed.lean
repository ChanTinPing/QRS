module

public import Response.ER.Partial
public import Response.ER.Loops
public import Response.ER.Three
@[expose] public section
open Real Finset
noncomputable section
namespace Response.ER.Delay
open Probe
variable {V C : Type} [Fintype V] [DecidableEq V] [Nontrivial V]

theorem base_probability (G : Graph V) (v : V) (j t : ℕ) :
    rho V ^ t * H (skip v) (live C v j) t G ≤ survives (uniform V) t (base C v j G) := by
  rw [(agree v (base_stable _ _) t).1]
  induction t generalizing G with
  | zero =>
    simp only [pow_zero,one_mul,survives]
    exact le_refl _
  | succ t ih =>
    rw [H_step,survives,pow_succ' (rho V)]
    change _ * avg (uniform V) (fun x => avg (off x)
      (fun y => H (draw V) (live C v j) t (edge x y G))) ≤ _
    rw [← scale]
    apply Probe.mono
    intro x
    rw [mul_assoc,← scale (off x)]
    apply drop_loop _ _ _ (fun y => (Probe.mem _ _ _).1)
    intro y _
    rw [← base_edge]
    exact ih _

omit [Nontrivial V] [Fintype V] in
theorem graft_ok {G : Graph V} (v : V) (k : ℕ) (a : Fin k → V) {σ : V → Option C}
    (h : proper G σ) (ha : ∀ u, a u ≠ v → ∀ i, σ v ≠ some i ∨ σ (a u) ≠ some i) :
    proper (graft v k a G) σ := by
  induction k generalizing G with
  | zero => exact h
  | succ k ih =>
    rw [graft]
    apply ih
    · split
      · exact h
      · exact (proper_edge _ _ _ _).mpr ⟨h,ha 0 (by assumption)⟩
    · exact fun u => ha u.succ

omit [Nontrivial V] in
theorem forces_all (v : V) {G : Graph V} (hG : G ∈ clear v)
    (j k : ℕ) (T : Finset C) :
    Forces T (base C v j G) (fun a : Fin k → V => lost C j (graft v k a G)) := by
  intro a hl σ hσ i _
  by_contra! hn
  obtain ⟨hc,hp⟩ := restore hG hσ i
  have h := graft_ok v k a hp (by
    intro u hu c
    rw [Function.update_self,Function.update_of_ne hu]
    by_cases he : i = c
    · subst c; exact Or.inr (hn u)
    exact Or.inl (by simp [he]))
  apply hl
  change lost C j (graft v k a G) = 0
  unfold lost
  split
  · rfl
  · rename_i hno; exact False.elim (hno ⟨_,hc,h⟩)

omit [Nontrivial V] [DecidableEq V] in
theorem lost_bit (C : Type) (j : ℕ) (G : Graph V) :
    lost C j G ∈ Set.Icc (0:ℝ) 1 := by unfold lost; split <;> simp

variable [Fintype C] [DecidableEq C]

theorem prescribed (T : Finset C) (hc : T.card = 3) (v : V) {G : Graph V} (hG : G ∈ clear v)
    (j k t : ℕ) {x : ℝ} (hx : 18 ≤ x) (ht : (t:ℝ) = x^480)
    (hl : log (4*t) ≤ x) (hk : (k:ℝ) ≤ x)
    (hs : exp (-x) ≤ rho V ^ t * H (skip v) (live C v j) t G) :
    rho V ^ k * (((star v).L : Op _)^k) (lost C j) G ≤ 4*(x^498)⁻¹ := by
  apply (neighbours v _ (fun g => (lost_bit C j g).1) G k).trans
  exact three_colours (uniform V) hx ht hl (by simpa using hk : (Fintype.card (Fin k):ℝ) ≤ x)
    T _ _ hc (hs.trans (base_probability G v j t)) (fun _ => lost_bit _ _ _)
    (forces_all v hG j k T)
end Response.ER.Delay
