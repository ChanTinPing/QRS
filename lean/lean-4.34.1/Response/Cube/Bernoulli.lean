module

public import Response.Cube.Sampling
public import Response.Cube.Kernel
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube
variable {α : Type} [DecidableEq α] {τ : ℝ} {s : Finset α} {P : Law α}

theorem bits_expansion (h : Bits τ s P) (F : Event α) :
    P F = ∑ A ∈ s.powerset, τ^A.card * (1-τ)^(s.card-A.card) * (if F A then 1 else 0) := by
  induction h generalizing F with
  | nil => simp
  | @step s P a ha h ih =>
    change (1-τ)*P F + τ * P (fun x => F (insert a x)) = _
    rw [sum_powerset_insert ha,card_insert_of_notMem ha,ih,ih,mul_sum,mul_sum]
    congr 1
    · apply sum_congr rfl
      intro A hA
      have hle := card_le_card (mem_powerset.mp hA)
      rw [show s.card+1-A.card = s.card-A.card+1 by omega,pow_succ]
      ring
    · apply sum_congr rfl
      intro A hA
      have hne : a ∉ A := fun e => ha (mem_powerset.mp hA e)
      rw [card_insert_of_notMem hne,Nat.add_sub_add_right,pow_succ]
      ring

variable [Fintype α]
theorem move (A B : Finset α) (h : A.card = B.card) :
    ∃ σ : Equiv.Perm α, A.map σ.toEmbedding = B := by
  have e : Fintype.card {x // x ∈ A} = Fintype.card {x // x ∈ B} := by simpa using h
  let f := Fintype.equivOfCardEq e
  have ec : Fintype.card {x // x ∉ A} = Fintype.card {x // x ∉ B} := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,e]
  let g := Fintype.equivOfCardEq ec
  let σ := ((Equiv.sumCompl (fun x => x ∈ A)).symm.trans
    (Equiv.sumCongr f g)).trans (Equiv.sumCompl (fun x => x ∈ B))
  refine ⟨σ,eq_of_subset_of_card_le ?_ (by rw [card_map,h])⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  simp [σ,Equiv.sumCompl_symm_apply_of_pos hx]

variable {d : ℕ}

theorem draw_size (π : Order d) (A : Finset (Edge d)) : (draw π A).2.card = A.card := by
  change ((schedule π).take A.card).toFinset.card = _
  rw [List.toFinset_card_of_nodup ((nodup_schedule π).take), List.length_take]
  exact min_eq_left (by simpa [schedule] using card_le_univ A)

theorem draw_action (π : Order d) (A : Finset (Edge d)) :
    (draw π A).2 = (draw 1 A).2.map π.toEmbedding := by
  have eq : schedule π = (schedule 1).map π := by rw [schedule,schedule,List.map_ofFn]; rfl
  unfold draw
  simp only [eq,← List.map_take]
  ext x
  simp only [List.mem_toFinset,List.mem_map,Finset.mem_map,Equiv.coe_toEmbedding]

theorem sum_draw (A : Finset (Edge d)) (f : Finset (Edge d) → ℝ) :
    (∑ π : Order d, f (draw π A).2) = ∑ π : Order d, f (A.map π.toEmbedding) := by
  obtain ⟨σ,hσ⟩ := move A (draw 1 A).2 (draw_size 1 A).symm
  rw [← Equiv.sum_comp (Equiv.mulRight σ) (fun π : Order d => f (A.map π.toEmbedding))]
  apply sum_congr rfl
  intro π _
  rw [draw_action,← hσ,map_map]
  rfl

theorem average_active (τ : ℝ) (f : Finset (Edge d) → ℝ) :
    average d τ (fun ω => f ω.2) = ∑ A, weight τ A * f A := by
  change (∑ π : Order d, ∑ A, weight τ A * f (draw π A).2) / _ = _
  rw [sum_comm]
  simp_rw [← mul_sum,sum_draw]
  simp_rw [mul_sum]
  rw [sum_comm]
  have eq : ∀ π : Order d, (∑ A, weight τ A * f (A.map π.toEmbedding)) =
      ∑ A, weight τ A * f A := by
    intro π
    simpa [Equiv.finsetCongr_apply,weight,card_compl] using
      π.finsetCongr.sum_comp (fun A => weight τ A * f A)
  simp_rw [eq]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ (by positivity)]

theorem active_bits (d : ℕ) (τ : ℝ) (ht : 0 ≤ τ) (hu : τ ≤ 1) :
    Bits τ (univ : Finset (Edge d)) (fun F =>
      (clockSampling d τ ht hu).E (fun ω => if F ω.2 then 1 else 0)) := by
  obtain ⟨Q,hQ⟩ := bits_exist τ (univ : Finset (Edge d))
  have eq : (fun F : Event (Edge d) =>
      (clockSampling d τ ht hu).E (fun ω => if F ω.2 then 1 else 0)) = Q := by
    funext F
    rw [bits_expansion hQ,powerset_univ,card_univ]
    simpa [clockSampling,weight,card_compl] using average_active τ (fun A => if F A then 1 else 0)
  rw [eq]
  exact hQ

end Response.Cube
