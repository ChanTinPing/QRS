module

public import Response.ER.Iid
@[expose] public section
open Finset
noncomputable section
namespace Response.ER.Branching
open Probe
variable {X J : Type} [Fintype X] [Fintype J] [DecidableEq J] (μ : Probe.Law X)

def centered (i : J) (f : (J → X) → ℝ) :=
  ∀ a, avg μ (fun x => f (Function.update a i x)) = 0

def ignores (i : J) (f : (J → X) → ℝ) :=
  ∀ a x, f (Function.update a i x) = f a

theorem orthogonal {i : J} {f g : (J → X) → ℝ} (hf : centered μ i f)
    (hg : ignores i g) :
    avg (iid μ J) (fun a => f a * g a) = 0 := by
  rw [refresh μ i,swap]
  unfold ignores at hg
  unfold centered at hf
  simp only [hg,scale_right,hf,zero_mul,avg_const]

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
abbrev Live (n : ℕ) (I : Type) := Fin n × I

/-- At round t a slot may use the complete past and its own new random
seed. Each seed can encode the random choices of a whole new layer. -/
structure Innovation (p : Live n I → (Live n I → X) → ℝ) : Prop where
  zero : ∀ i, centered μ i (p i)
  past : ∀ i j, i ≠ j → i.1 ≤ j.1 → ignores j (p i)

theorem Innovation.pairwise {p : Live n I → (Live n I → X) → ℝ}
    (h : Innovation μ p) (i j : Live n I) (hne : i ≠ j) :
    avg (iid μ _) (fun a => p i a * p j a) = 0 := by
  rcases le_total j.1 i.1 with hji|hij
  · exact orthogonal μ (h.zero i) (h.past j i hne.symm hji)
  simp_rw [mul_comm (p i _)]
  exact orthogonal μ (h.zero j) (h.past i j hne hij)

theorem slot_cross {p : Live n I → (Live n I → X) → ℝ}
    (h : Innovation μ p) (i j : I) (hne : i ≠ j) :
    avg (iid μ _) (fun a => (∑ t, p (t,i) a) * ∑ t, p (t,j) a) = 0 := by
  simp only [avg,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro t _
  rw [sum_comm]
  exact sum_eq_zero fun s _ => Innovation.pairwise μ h (s,i) (t,j) (by simp [hne])
end Response.ER.Branching

open Finset
noncomputable section
namespace Response.ER.Branching
open Probe
variable {X J : Type} [Fintype X] [Fintype J] [DecidableEq J] (μ : Probe.Law X)

def hide (S : Finset J) (f : (J → X) → ℝ) (a : J → X) :=
  avg (iid μ J) fun b => f (splice S a b)

theorem hidden {S : Finset J} {i : J} (hi : i ∈ S) (f : (J → X) → ℝ) :
    ignores i (hide μ S f) := by
  intro a x
  apply congrArg (avg _)
  funext b
  apply congrArg f
  funext j
  by_cases hj : j = i
  · subst j; simp [splice,hi]
  simp [splice,hj]

theorem redraw (S : Finset J) (i : J) (f : (J → X) → ℝ) (a : J → X) :
    avg μ (fun x => hide μ S f (Function.update a i x)) = hide μ (insert i S) f a := by
  by_cases hi : i ∈ S
  · have h := hidden μ hi f
    unfold ignores at h
    simp only [h,avg_const,insert_eq_of_mem hi]
  unfold hide
  conv_rhs => rw [refresh μ i]
  apply congrArg (avg _)
  funext x
  apply congrArg (avg _)
  funext b
  apply congrArg f
  funext j
  by_cases hj : j = i
  · subst j; simp [splice,hi]
  simp [splice,hj]

def increment (S : Finset J) (i : J) (f : (J → X) → ℝ) :=
  hide μ S f - hide μ (insert i S) f

theorem centered_step (S : Finset J) (i : J) (f : (J → X) → ℝ) :
    centered μ i (increment μ S i f) := by
  intro a
  have he := hidden μ (mem_insert_self i S) f
  unfold ignores at he
  have hs (u v : X → ℝ) : avg μ (fun x => u x - v x) = avg μ u - avg μ v := by
    simp only [avg,mul_sub,sum_sub_distrib]
  simp only [increment,Pi.sub_apply,he,hs,avg_const,redraw,sub_self]

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

theorem reveal (S : Live n I → Finset (Live n I))
    (hs : ∀ i j, i ≠ j → i.1 ≤ j.1 → j ∈ S i)
    (f : Live n I → (Live n I → X) → ℝ) :
    Innovation μ (fun i => increment μ (S i) i (f i)) where
  zero i := centered_step μ (S i) i (f i)
  past i j hn ht := by
    intro a x
    rw [increment,Pi.sub_apply,Pi.sub_apply,hidden μ (hs i j hn ht) (f i) a x,
      hidden μ (show j ∈ insert i (S i) from mem_insert_of_mem (hs i j hn ht)) (f i) a x]
end Response.ER.Branching
