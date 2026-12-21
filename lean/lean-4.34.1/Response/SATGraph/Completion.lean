module

public import Response.SATGraph.Uniform
public import Response.SATGraph.Processing
public import Mathlib.Logic.Equiv.Fintype
@[expose] public section

/-!
# Completing an observed bipartite partial matching

An outcome consists of its left holes and an injection from the remaining
left sockets to the right sockets. This is the actual, unordered graph,
with no colours or hidden edge labels. Given such a graph choose uniformly
from the permutations extending its edges. We prove the reference law is
preserved by this kernel, using equal fibres in two successive steps.
-/

noncomputable section
open scoped Classical
open Equiv Fintype Finset Response.ER Response.ER.Probe
namespace Response.SATGraph

abbrev Gaps (I : Type) [Fintype I] (h : ℕ) := {D : Finset I // D.card = h}
abbrev Used {I : Type} [Fintype I] {h : ℕ} (D : Gaps I h) := {i : I // i ∉ D.val}
abbrev OpenGraph (I : Type) [Fintype I] (h : ℕ) := Σ D : Gaps I h, Used D ↪ I

variable {I : Type} [Fintype I] [DecidableEq I] {h : ℕ}

def restrictTo (D : Gaps I h) (e : Perm I) : Used D ↪ I :=
  ⟨fun i => e i.val, e.injective.comp Subtype.val_injective⟩

abbrev Completions (P : OpenGraph I h) := {e : Perm I // restrictTo P.1 e = P.2}

instance inhabited_completions (P : OpenGraph I h) : Nonempty (Completions P) := by
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair (fun i : Used P.1 => i.val)
    P.2 Subtype.val_injective P.2.injective
  exact ⟨⟨e,Function.Embedding.ext he⟩⟩

omit [DecidableEq I] in
theorem restrict_eq (P : OpenGraph I h) (e : Completions P) (i : Used P.1) :
    e.val i.val = P.2 i := DFunLike.congr_fun e.property i

theorem same_size (D : Gaps I h) (v w : Used D ↪ I) :
    Fintype.card (Completions (I := I) (h := h) ⟨D,v⟩) =
      Fintype.card (Completions (I := I) (h := h) ⟨D,w⟩) := by
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair v w v.injective w.injective
  apply Fintype.card_congr
  apply Equiv.subtypeEquiv (Equiv.mulLeft e)
  intro σ
  change restrictTo D σ = v ↔ restrictTo D (e*σ) = w
  have hb : restrictTo D (e*σ) = (restrictTo D σ).trans e.toEmbedding := rfl
  rw [hb]
  constructor
  · intro hv
    rw [hv]
    exact Function.Embedding.ext he
  · intro hw
    apply Function.Embedding.ext
    intro x
    apply e.injective
    exact (DFunLike.congr_fun hw x).trans (he x).symm

def completion (P : OpenGraph I h) : Probe.Law (Perm I) :=
  push (uniform (Completions P)) Subtype.val

theorem used_card (D : Gaps I h) : Fintype.card (Used D) = Fintype.card I - h := by
  change Fintype.card {i : I // i ∉ D.val} = _
  rw [Fintype.card_subtype_compl, Fintype.card_coe,D.property]

theorem graphs_each (D : Gaps I h) :
    Fintype.card (Used D ↪ I) = (Fintype.card I).descFactorial (Fintype.card I - h) := by
  rw [Fintype.card_embedding_eq,used_card]

theorem graph_count (I : Type) [Fintype I] [DecidableEq I] (h : ℕ) :
    Fintype.card (OpenGraph I h) = (Fintype.card I).choose h *
      (Fintype.card I).descFactorial (Fintype.card I - h) := by
  rw [Fintype.card_sigma]
  simp only [graphs_each, sum_const, card_univ, smul_eq_mul]
  congr 1
  exact Fintype.card_finset_len (α := I) h

instance embeddings_nonempty (D : Gaps I h) : Nonempty (Used D ↪ I) :=
  ⟨restrictTo D (Equiv.refl I)⟩

theorem complete_fixed (D : Gaps I h) (f : Perm I → ℝ) :
    avg (uniform (Used D ↪ I)) (fun v => avg (completion (I := I) (h := h) ⟨D,v⟩) f) =
      avg (uniform (Perm I)) f := by
  let : ∀ v, Nonempty {e // restrictTo D e = v} :=
    fun v => inhabited_completions (I := I) (h := h) ⟨D,v⟩
  let v₀ := restrictTo D (Equiv.refl I)
  have ht := uniform_sigma (Equiv.sigmaFiberEquiv (restrictTo D))
    (fun v => same_size D v v₀) f
  rw [ht]
  apply congrArg (avg _)
  funext v
  rw [completion,avg_push]
  rfl

theorem complete_uniform [Nonempty (OpenGraph I h)] :
    mix (uniform (OpenGraph I h)) completion = uniform (Perm I) := by
  let : Nonempty (Gaps I h) := ⟨(Classical.arbitrary (OpenGraph I h)).1⟩
  apply law_ext
  intro f
  rw [avg_mix,uniform_sigma (Equiv.refl (OpenGraph I h)) graphs_each]
  simp only [Equiv.refl_apply,complete_fixed,avg_const]

theorem complete_cost [Nonempty (OpenGraph I h)] (q : Probe.Law (OpenGraph I h)) :
    flatCost (mix q completion) ≤ flatCost q :=
  flat_processing q _ complete_uniform

end Response.SATGraph
