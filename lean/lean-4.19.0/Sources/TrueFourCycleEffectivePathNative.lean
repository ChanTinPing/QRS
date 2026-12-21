module

public import TrueFourCycleEffectivePathNativeGate
public import TrueFourCycleEffectivePathExpansion
@[expose] public section

/-! Exact correspondence between the signed prefix polynomial and
a chronological effective path with off-core deadlines. The proof
re-roots at the next spoke using the parent mark as the cutoff.
No edge queries after that time enter the recursive answer. -/
namespace JSP960.TrueFourCycle
open scoped List
noncomputable section

variable {G V : Type*} [DecidableEq V] [Fintype V]

def EffectiveNativeChain (support : G → Finset V) :
    V → List (G × V) → Prop
  | _, [] => True
  | root, (g,next)::rest =>
      support g = {root,next} ∧ (∀ p ∈ rest, root ∉ support p.1) ∧
        EffectiveNativeChain support next rest

def effectiveNativeSteps (clock sideDeath : G → ℝ) (death : V → ℝ)
    (L : List (G × V)) : List EffectivePathStep :=
  L.map (fun p => ⟨clock p.1,death p.2,sideDeath p.1⟩)

private theorem local_effective_path_bool_reduce (D t : ℝ) (p : EffectivePathStep)
    (rest : List EffectivePathStep) :
    effectivePathEndpoint D (p::rest) t = true ↔
      t < D ∧ ¬ (p.mark < t ∧ p.mark < p.sideDeath ∧
        effectivePathEndpoint p.nextDeath rest p.mark = true) := by
  by_cases hD : t < D <;> by_cases h₁ : p.mark < t <;>
    by_cases h₂ : p.mark < p.nextDeath <;> by_cases h₃ : p.mark < p.sideDeath <;>
    cases hb : normalizedEffectivePath rest p.mark <;>
    simp [effectivePathEndpoint, normalizedEffectivePath, EffectivePathStep.eligible,
      hD, h₁, h₂, h₃, hb]

theorem effective_native_path_exact (support : G → Finset V)
    (clock sideDeath : G → ℝ) (death : V → ℝ) (root : V) (L : List (G × V))
    (hPath : EffectiveNativeChain support root L) :
    ∀ (order : List G), order.Perm (L.map Prod.fst) →
      order.Pairwise (fun f h => clock f < clock h) →
      ∀ t, effectiveChronologicalAlive support clock sideDeath death Finset.univ order root t ↔
        effectivePathEndpoint (death root) (effectiveNativeSteps clock sideDeath death L) t = true := by
  induction L generalizing root with
  | nil =>
    intro order hPerm _ t
    have ho : order = [] := (List.perm_nil.mp hPerm)
    subst order
    simp [effectiveChronologicalAlive,effectiveScheduledBefore,effectiveCoreRun,
      effectivePathEndpoint,effectiveNativeSteps,normalizedEffectivePath]
  | cons x L ih =>
    rcases x with ⟨g,next⟩
    obtain ⟨hSupport,hOnly,hTail⟩ := hPath
    intro order hPerm hOrd t
    have hg : g ∈ order := hPerm.symm.mem_iff.mp (by simp)
    obtain ⟨before,after,rfl⟩ := List.append_of_mem hg
    have hRest : (before++after).Perm (L.map Prod.fst) := by
      exact ((List.perm_middle.symm).trans hPerm).cons_inv
    have hOrdRest : (before++after).Pairwise (fun f h => clock f < clock h) :=
      hOrd.sublist (((List.sublist_cons_self g after).append_left before))
    have hCheck (f : G) (hf : f ∈ before++after) : root ∉ support f := by
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (hRest.mem_iff.mp hf)
      exact hOnly p hp
    rw [effective_native_endpoint_one_gate support clock sideDeath death Finset.univ
      before after g root next t hOrd hSupport (Finset.mem_univ _) (fun f hf => hCheck f
        (List.mem_append_left _ hf)) (fun f hf => hCheck f (List.mem_append_right _ hf))]
    rw [ih next hTail (before++after) hRest hOrdRest]
    exact (local_effective_path_bool_reduce (death root) t
      ⟨clock g,death next,sideDeath g⟩ (effectiveNativeSteps clock sideDeath death L)).symm

end
end JSP960.TrueFourCycle

