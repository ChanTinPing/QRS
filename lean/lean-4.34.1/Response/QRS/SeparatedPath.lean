module

public import Response.QRS.SeparatedTests
@[expose] public section
open Finset Polynomial
open Response.ER.Probe (Law avg)
open scoped Classical NNReal
noncomputable section
namespace Response.QRS.Separated

variable {J ι κ : Type} {A : J → Type} [Fintype J] [∀ j, Fintype (A j)]
  [Fintype ι] [Fintype κ]

abbrev T := Set.Icc (0:ℝ) 1
def start : T := ⟨0,le_rfl,zero_le_one⟩
def finish : T := ⟨1,zero_le_one,le_rfl⟩

def arc (q p r : Inputs A) (t : T) : Inputs A :=
  fun j => ⟨fun i => (1-t.val)^2*(p j).val i+t.val^2*(r j).val i+
      2*t.val*(1-t.val)*(q j).val i, by
    refine ⟨fun i => ?_,?_⟩
    · have h := t.property.1
      have h' := sub_nonneg.mpr t.property.2
      have := (q j).property.1 i
      have := (p j).property.1 i
      have := (r j).property.1 i
      positivity
    · rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,
        (q j).property.2,(p j).property.2,(r j).property.2]
      ring⟩

omit [Fintype J] in
lemma arc_start (q p r : Inputs A) : arc q p r start = p := by
  funext j; apply Subtype.ext;funext a;simp [arc,start]

omit [Fintype J] in
lemma arc_finish (q p r : Inputs A) : arc q p r finish = r := by
  funext j; apply Subtype.ext;funext a;simp [arc,finish]

omit [Fintype J] in
lemma arc_full {q : Inputs A} (hq : Full q) (p r : Inputs A)
    (t : T) (ht : t.val ∈ Set.Ioo (0:ℝ) 1) : Full (arc q p r t) := by
  intro j i
  have h := ht.1
  have h' := sub_pos.mpr ht.2
  have := hq j i
  have := (p j).property.1 i
  have := (r j).property.1 i
  unfold arc
  dsimp only
  positivity

def Along (f : T → ℝ) : Prop := ∃ p : ℝ[X], ∀ t, f t = p.eval t.val

lemma Along.const (k : ℝ) : Along fun _ => k := ⟨C k,fun _ => (eval_C).symm⟩

lemma Along.mul {f g : T → ℝ} (hf : Along f) (hg : Along g) :
    Along fun t => f t*g t := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨r,hr⟩ := hg
  exact ⟨p*r,fun t => by dsimp only; rw [hp,hr,eval_mul]⟩

lemma Along.sub {f g : T → ℝ} (hf : Along f) (hg : Along g) :
    Along fun t => f t-g t := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨r,hr⟩ := hg
  exact ⟨p-r,fun t => by dsimp only; rw [hp,hr,eval_sub]⟩

lemma Along.sum {D : Type} [Fintype D] (f : D → T → ℝ)
    (hf : ∀ i, Along (f i)) : Along (fun t => ∑ i, f i t) := by
  choose p hp using hf
  exact ⟨∑ i,p i,fun t => by rw [eval_finsetSum]; exact sum_congr rfl fun i _ => hp i t⟩

lemma Along.prod {D : Type} [Fintype D] (f : D → T → ℝ)
    (hf : ∀ i, Along (f i)) : Along (fun t => ∏ i, f i t) := by
  choose p hp using hf
  exact ⟨∏ i,p i,fun t => by rw [eval_prod]; exact prod_congr rfl fun i _ => hp i t⟩

lemma Along.zero {f : T → ℝ} (hf : Along f)
    (h : ∀ t : T, t.val ∈ Set.Ioo (0:ℝ) 1 → f t = 0) : ∀ t, f t = 0 := by
  obtain ⟨p,hp⟩ := hf
  have hz : p = 0 := by
    apply eq_of_infinite_eval_eq
    refine (Set.Ioo_infinite (zero_lt_one: (0:ℝ)<1)).mono ?_
    intro x hx
    let t : T := ⟨x,Set.Ioo_subset_Icc_self hx⟩
    change p.eval t.val = eval t.val 0
    rw [←hp,h t hx,eval_zero]
  intro t; rw [hp,hz,eval_zero]

lemma Along.choose {f g : T → ℝ} (hf : Along f) (hg : Along g)
    (h : ∀ t : T, t.val ∈ Set.Ioo (0:ℝ) 1 → f t = 0 ∨ g t = 0)
    (hs : f start ≠ 0) : g finish = 0 := by
  have hh : ∀ t,f t*g t = 0 := (hf.mul hg).zero fun t ht => mul_eq_zero.mpr (h t ht)
  obtain ⟨p,hp⟩ := hf
  obtain ⟨r,hr⟩ := hg
  have hz : p*r = 0 := by
    apply eq_of_infinite_eval_eq
    refine (Set.Ioo_infinite (zero_lt_one: (0:ℝ)<1)).mono ?_
    intro x hx
    let t : T := ⟨x,Set.Ioo_subset_Icc_self hx⟩
    change eval t.val (p*r) = eval t.val 0
    rw [eval_mul,←hp,←hr,hh,eval_zero]
  rcases mul_eq_zero.mp hz with hl|hr'
  · exact False.elim (hs (by rw [hp,hl,eval_zero]))
  · rw [hr,hr',eval_zero]

def Walk (p : T → Inputs A) : Prop := ∀ j a, Along fun t => (p t j).val a

omit [Fintype J] in
lemma arc_walk (q p r : Inputs A) : Walk (arc q p r) := by
  intro j a
  refine ⟨(1-X)^2*C ((p j).val a)+X^2*C ((r j).val a)+
    C 2*X*(1-X)*C ((q j).val a),fun t => ?_⟩
  simp [arc]; ring

omit [Fintype J] in
lemma Walk.fix {p : T → Inputs A} (hp : Walk p) (j : J) (x : Posterior (A j)) :
    Walk (fun t => Function.update (p t) j x) := by
  intro l a
  by_cases hh : l=j
  · subst l; simp only [Function.update_self]; exact Along.const _
  · simp only [Function.update_of_ne hh]; exact hp l a

omit [Fintype κ] in
lemma Walk.value {p : T → Inputs A} (hp : Walk p) (K : Table A κ) (b : κ) :
    Along fun t => value K (p t) b := by
  unfold Separated.value
  refine Along.sum (fun a t => (∏ j, (p t j).val (a j)) * (K a b:ℝ)) ?_
  intro a
  exact (Along.prod (fun j t => (p t j).val (a j)) (fun j => hp j _)).mul (Along.const _)

lemma Walk.total {p : T → Inputs A} (hp : Walk p) (K : Table A κ) :
    Along fun t => total K (p t) := Along.sum (fun b t => Separated.value K (p t) b) (hp.value K)

def surface (a : ∀ j, A j) : Inputs A := fun j => point (a j)

omit [Fintype J] in
lemma surface_change (a : ∀ j, A j) (j : J) (i : A j) :
    surface (Function.update a j i) = Function.update (surface a) j (point i) := by
  funext l
  by_cases h : l=j
  · subst l;simp [surface]
  · simp [surface,h]

lemma total_surface (K : Table A κ) (a : ∀ j,A j) :
    total K (surface a) = (massTotal (K a) : ℝ) := by
  rw [total,massTotal,NNReal.coe_sum]
  exact sum_congr rfl fun b _ => at_point K a b

def Marked (K : Table A κ) (j : J) : Prop :=
  ∃ (a : ∀ j,A j) (i : A j), massTotal (K (Function.update a j i)) ≠ massTotal (K a)

theorem inactive {K : Table A κ} (hk : Live K) {q : Inputs A} (hq : Full q)
    {j : J} (hm : Marked K j) {k : ℕ} (test : Tests K q j k)
    (p : Inputs A) (b : κ) :
    value K p b * total K (Function.update p j (q j)) =
      value K (Function.update p j (q j)) b * total K p := by
  obtain ⟨a,i,hi⟩ := hm
  let g := arc q (surface a) p
  let f (u : Posterior (A j)) (t : T) := Function.update (g t) j u
  let d (t : T) := total K (f (point i) t) - total K (f (point (a j)) t)
  let e (t : T) := value K (f (p j) t) b * total K (f (q j) t) -
    value K (f (q j) t) b * total K (f (p j) t)
  have wf (u : Posterior (A j)) : Walk (f u) := (arc_walk q (surface a) p).fix j u
  have w₁ : Along d := ((wf _).total K).sub ((wf _).total K)
  have w₂ : Along e := (((wf _).value K b).mul ((wf _).total K)).sub
    (((wf _).value K b).mul ((wf _).total K))
  have hz : d start ≠ 0 := by
    unfold d f g
    rw [arc_start,←surface_change,←surface_change,Function.update_eq_self,
      total_surface,total_surface]
    exact sub_ne_zero.mpr fun h => hi (NNReal.eq h)
  have hw (t : T) (ht : t.val ∈ Set.Ioo (0:ℝ) 1) : d t = 0 ∨ e t = 0 := by
    rcases at_interior hk hq j test (g t) (arc_full hq _ _ t ht) with h|h
    · left
      have hx := (h (point i)).trans (h (point (a j))).symm
      rw [freeze_total,freeze_total] at hx
      exact sub_eq_zero.mpr hx
    · right
      have hx := h (p j) b
      simp only [freeze_eval,freeze_total] at hx
      exact sub_eq_zero.mpr hx
  have hend := w₁.choose w₂ hw hz
  unfold e f g at hend
  rw [arc_finish,Function.update_eq_self] at hend
  exact sub_eq_zero.mp hend

end Response.QRS.Separated
