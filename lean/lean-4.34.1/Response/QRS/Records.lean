module

public import Response.QRS.Foundation
@[expose] public section
open NNReal Finset Function
noncomputable section
namespace Response.QRS
abbrev Input {ι : Type} (A : ι → Type) := ∀ j, Mass (A j)
variable {ι : Type} [DecidableEq ι] [Fintype ι] {A : ι → Type} {B : Type}
  {F G : ι → Type} [∀ i, Fintype (F i)]
  {T : Input A → B → ℝ≥0}

/-- Each input experiment is a table of joint masses of records and answers. -/
abbrev Record (F A : ι → Type) := ∀ i, F i → A i → ℝ≥0

def respond (T : Input A → B → ℝ≥0) (p : Record F A) (a : ∀ i, F i) :=
  T (fun i => p i (a i))

def collapse (p : Record F A) : Input A := fun i => ∑ a, p i a

theorem MergeLaw.forget (h : MergeLaw T) (p : Record F A) :
    ∑ a, respond T p a = T (collapse p) :=
  ((multilinearOf T h).map_sum p).symm

def reduce (p : Record F A) (g : ∀ i, F i → G i → ℝ≥0) : Record G A :=
  fun i b => ∑ a, g i a b • p i a

def route (g : ∀ i, F i → G i → ℝ≥0) (a : ∀ i, F i) (b : ∀ i, G i) :=
  ∏ i, g i (a i) (b i)

/-- Any product of local record randomizations commutes with the response. -/
theorem MergeLaw.transport (h : MergeLaw T) (p : Record F A)
    (g : ∀ i, F i → G i → ℝ≥0) (b : ∀ i, G i) :
    respond T (reduce p g) b =
      ∑ a : ∀ i, F i, route g a b • respond T p a := by
  refine ((multilinearOf T h).map_sum (fun i a => g i a (b i) • p i a)).trans ?_
  exact sum_congr rfl fun a _ =>
    (multilinearOf T h).map_smul_univ (fun i => g i (a i) (b i)) (fun i => p i (a i))

omit [∀ i, Fintype (F i)] in
theorem route_sum [∀ i, Fintype (G i)] (g : ∀ i, F i → G i → ℝ≥0)
    (hg : ∀ i a, ∑ b, g i a b = 1) (a : ∀ i, F i) :
    ∑ b, route g a b = 1 := by
  unfold route
  rw [← Fintype.prod_sum (fun i b => g i (a i) b)]
  simp [hg]

/-- Joint records may share a source. The correct condition is an identity of
joint answer masses after coarsening, even when it does not factor by slot. -/
def joint (p : Record F A) (x : ∀ i, F i) (a : ∀ i, A i) :=
  ∏ i, p i (x i) (a i)

theorem MergeLaw.joint_transport [∀ i, Fintype (A i)] (h : MergeLaw T)
    (p : Record F A) (q : Record G A) (w : (∀ i, F i) → ℝ≥0) (b : ∀ i, G i)
    (hw : ∀ a, joint q b a = ∑ x, w x * joint p x a) :
    respond T q b = ∑ x, w x • respond T p x := by
  rw [merge_table_representation T h]
  funext k
  change (∑ a, joint q b a * tableOf T a k) = _
  simp only [hw,sum_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  change _ = w x * ∑ a, joint p x a * tableOf T a k
  rw [mul_sum]
  exact sum_congr rfl fun a _ => mul_assoc _ _ _
end Response.QRS
#print axioms Response.QRS.MergeLaw.transport
#print axioms Response.QRS.MergeLaw.joint_transport
