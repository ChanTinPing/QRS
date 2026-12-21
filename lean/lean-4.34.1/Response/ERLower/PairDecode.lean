module

public import Response.ER.Forget
public import Response.SATGraph.Processing
public import Response.SATGraph.Shannon
@[expose] public section

/-! The ER decoder targets iid unsigned endpoints, using a physical
unordered pairing represented by its uniformly ordered/oriented slots. -/
open Finset Real Equiv Response.ER Response.ER.Probe Response.ER.Profile
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.SATGraph
variable {V : Type} [Fintype V] [Nonempty V] {m k r : ℕ}
abbrev PairWord (V : Type) (m : ℕ) := Slots m → V

def endpointDecoder (order : PairWord V m → Perm (Slots m)) (e : Perm (Slots m)) :
    Probe.Law (PairWord V m) :=
  push (uniform (PairWord V m)) (fun v => v ∘ order v ∘ e)

theorem average_uniform_perm {A : Type} [Fintype A] [Nonempty A] (e : Perm A) (f : A → ℝ) :
    avg (uniform A) (fun x => f (e x)) = avg (uniform A) f :=
  Equiv.sum_comp e (fun x => (Fintype.card A:ℝ)⁻¹*f x)

def reorderWords (V : Type) (e : Perm (Slots m)) : Perm (PairWord V m) where
  toFun v := v ∘ e
  invFun v := v ∘ e.symm
  left_inv v := by funext i; simp
  right_inv v := by funext i; simp

theorem endpointDecoder_uniform (order : PairWord V m → Perm (Slots m)) :
    mix (uniform (Perm (Slots m))) (endpointDecoder order) = uniform (PairWord V m) := by
  apply law_ext
  intro f
  simp only [avg_mix,endpointDecoder,avg_push]
  rw [Probe.swap]
  have hu (v : PairWord V m) :
      avg (uniform (Perm (Slots m))) (fun e => f (v ∘ order v ∘ e)) =
      avg (uniform (Perm (Slots m))) (fun e => f (v ∘ e)) := by
    let u : Perm (Perm (Slots m)) :=
      { toFun e := e.trans (order v)
        invFun e := e.trans (order v).symm
        left_inv := by intro e; apply Equiv.ext; intro x; simp
        right_inv := by intro e; apply Equiv.ext; intro x; simp }
    exact average_uniform_perm u (fun e => f (v ∘ e))
  simp_rw [hu]
  rw [Probe.swap]
  have hb (e : Perm (Slots m)) :
      avg (uniform (PairWord V m)) (fun v => f (v ∘ e)) = avg (uniform (PairWord V m)) f :=
    average_uniform_perm (reorderWords V e) f
  simp only [hb,avg_const]

theorem endpointDecoder_cost (q : Probe.Law (Perm (Slots m)))
    (order : PairWord V m → Perm (Slots m)) :
    flatCost (mix q (endpointDecoder order))≤flatCost q :=
  flat_processing q _ (endpointDecoder_uniform order)

theorem portfolio_cost {D A B : Type} [Fintype D] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (p : Probe.Law D) (q : D → Probe.Law A) (K : D → A → Probe.Law B)
    (href : ∀ t,mix (uniform A) (K t)=uniform B) :
    flatCost (mix p (fun t => mix (q t) (K t)))≤avg p (fun t => flatCost (q t)) := by
  have H := entropy_mix p (fun t => mix (q t) (K t))
  have H' : flatCost (mix p (fun t => mix (q t) (K t)))≤
      avg p (fun t => flatCost (mix (q t) (K t))) := by
    unfold flatCost
    rw [avg_sub,avg_const]
    exact sub_le_sub_left H _
  exact H'.trans (Probe.mono _ (fun t => flat_processing (q t) (K t) (href t)))

theorem portfolio_expected_cost {D A B : Type} [Fintype D] [Fintype A] [Fintype B]
    (p : Probe.Law D) (q : D → Probe.Law A) (K : D → A → Probe.Law B)
    (F : B → ℝ) (G : D → A → ℝ) (fee : D → ℝ)
    (hfee : ∀ t a,avg (K t a) F≤G t a+fee t) :
    avg (mix p (fun t => mix (q t) (K t))) F ≤
      avg p (fun t => avg (q t) (G t) + fee t) := by
  simp_rw [avg_mix]
  apply Probe.mono
  intro t
  exact (Probe.mono _ (hfee t)).trans_eq (by rw [Probe.add,avg_const])

def endpointMismatches [DecidableEq V] (a b : PairWord V m) : ℕ := (univ.filter fun i => a i ≠ b i).card

theorem endpoint_conflict_edit (a b : PairWord V m) (e : Perm (Slots m)) (σ : V → Fin k)
    [DecidableEq V] [Nontrivial V] :
    (Delay.conflicts (read (a ∘ e)) σ).card ≤
      (Delay.conflicts (read (b ∘ e)) σ).card+endpointMismatches a b := by
  let BadA := Delay.conflicts (read (a ∘ e)) σ
  let BadB := Delay.conflicts (read (b ∘ e)) σ
  let M := (univ : Finset (Slots m)).filter (fun i => a i≠b i)
  let owner := fun u : Slots m => (e.symm u).1
  have sub : BadA ⊆ BadB ∪ M.image owner := by
    intro i hi
    by_cases hB : i∈BadB
    · exact mem_union_left _ hB
    · apply mem_union_right
      have ha : σ (a (e (i,false))) = σ (a (e (i,true))) := (mem_filter.mp hi).2
      have hb : ¬ σ (b (e (i,false))) = σ (b (e (i,true))) :=
        fun ee => hB (mem_filter.mpr ⟨mem_univ _,ee⟩)
      have hne : a (e (i,false)) ≠ b (e (i,false)) ∨ a (e (i,true)) ≠ b (e (i,true)) := by
        by_contra! hh
        rw [hh.1,hh.2] at ha
        exact hb ha
      rcases hne with h|h
      · exact mem_image.mpr ⟨e (i,false),mem_filter.mpr ⟨mem_univ _,h⟩,by simp [owner]⟩
      · exact mem_image.mpr ⟨e (i,true),mem_filter.mpr ⟨mem_univ _,h⟩,by simp [owner]⟩
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem possible_recode (a b : PairWord V m) (e : Perm (Slots m)) (d : Perm V)
    [DecidableEq V] [Nontrivial V] :
    possible k r (b ∘ e)≤possible k (r+endpointMismatches a (d ∘ b)) (a ∘ e) := by
  have hd : possible k r ((d ∘ b) ∘ e)=possible k r (b ∘ e) :=
    possible_rename (b ∘ e) d
  rw [← hd]
  unfold possible
  split
  · rename_i hv
    obtain ⟨σ,hσ⟩ := hv
    have he := endpoint_conflict_edit a (d ∘ b) e σ
    rw [ite_eq_left ⟨σ,he.trans (Nat.add_le_add_right hσ _)⟩]
  · split <;> norm_num

end Response.ERLower

#print axioms Response.ERLower.endpointDecoder_uniform
#print axioms Response.ERLower.portfolio_cost
#print axioms Response.ERLower.possible_recode
