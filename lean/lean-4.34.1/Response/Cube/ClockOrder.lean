module

public import Response.Cube.Proposal
public import Mathlib.Data.Fin.Tuple.Sort
@[expose] public section

noncomputable section
open Set MeasureTheory
namespace Response.Cube.Ideal

open scoped Classical

abbrev clocks (ι : Type) [Fintype ι] : Space where
  Ω := ι → ℝ
  ms := inferInstance
  μ := Measure.pi (fun _ => uniform)
  prob := inferInstance

namespace Clock
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem reindex (f : κ ≃ ι) :
    Draw (clocks ι) (clocks κ) (fun x => x ∘ f) := by
  have eq : (fun x : ι → ℝ => x ∘ f) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ => ℝ) f.symm) := by
    funext x i
    obtain ⟨j,rfl⟩ := f.symm.surjective i
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    simp
  rw [eq]
  exact measurePreserving_piCongrLeft (fun _ => uniform) f.symm

theorem across (p : ι → Prop) [DecidablePred p] (a : Subtype p) (b : {z // ¬p z}) :
    Draw (clocks ι) (pair coin coin) (fun x => (x a.val,x b.val)) := by
  exact ((measurePreserving_eval (fun _ => uniform) a).prod
    (measurePreserving_eval (fun _ => uniform) b)).comp
      (measurePreserving_piEquivPiSubtypeProd (fun _ => uniform) p)

theorem pairwise {i j : ι} (ne : i ≠ j) :
    Draw (clocks ι) (pair coin coin) (fun x => (x i,x j)) := by
  let p := fun a : ι => a = i
  let a : Subtype p := ⟨i,rfl⟩
  let b : {z // ¬p z} := ⟨j,ne.symm⟩
  exact across p a b

theorem untied (ι : Type) [Fintype ι] :
    ∀ᵐ x ∂(clocks ι).μ, Function.Injective x := by
  let : NullSingletonClass uniform := by unfold uniform; infer_instance
  have neq : ∀ᵐ p ∂uniform.prod uniform, p.1 ≠ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    filter_upwards with a
    filter_upwards [uniform.ae_ne a] with b h
    exact h.symm
  suffices g : ∀ᵐ x ∂(clocks ι).μ, ∀ i j, x i = x j → i = j by
    filter_upwards [g] with x hx
    exact fun _ _ => hx _ _
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  by_cases h : i = j
  · exact Filter.Eventually.of_forall fun _ _ => h
  filter_upwards [(pairwise h).quasiMeasurePreserving.ae neq] with x hx
  exact fun e => False.elim (hx e)

variable {d : ℕ} {K : Finset (Edge d)}

def orderedBy (σ : Ranking K) := {x : K → ℝ | StrictMono (x ∘ σ)}

theorem ordered_meas (σ : Ranking K) : MeasurableSet (orderedBy σ) := by
  have e : orderedBy σ =
      ⋂ i, ⋂ j, ⋂ (_ : i < j), {x : K → ℝ | x (σ i) < x (σ j)} := by
    ext x
    simp [orderedBy,StrictMono]
  rw [e]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)

theorem unique {σ ρ : Ranking K} {x : K → ℝ} (a : x ∈ orderedBy σ) (b : x ∈ orderedBy ρ) :
    σ = ρ := by
  let f : Fin K.card → ℝ := x ∘ σ
  let π := ρ.trans σ.symm
  have eq : f ∘ π = x ∘ ρ := by funext i; simp [f,π]
  have u : Monotone (f ∘ Equiv.refl _) := StrictMono.monotone a
  have v : Monotone (f ∘ π) := by rw [eq]; exact StrictMono.monotone b
  have same := Tuple.unique_monotone u v
  rw [eq] at same
  have inj : Function.Injective x := by
    intro i j h
    obtain ⟨k,rfl⟩ := σ.surjective i
    obtain ⟨l,rfl⟩ := σ.surjective j
    exact congrArg σ (StrictMono.injective a h)
  exact Equiv.ext fun i => inj (congrFun same i)

theorem sorted {x : K → ℝ} (hx : Function.Injective x) :
    ∃ σ : Ranking K, x ∈ orderedBy σ := by
  let g := ranking 1 K
  let p := Tuple.sort (x ∘ g)
  exact ⟨p.trans g,(Tuple.monotone_sort _).strictMono_of_injective
    ((hx.comp g.injective).comp p.injective)⟩

end Clock
end Response.Cube.Ideal
