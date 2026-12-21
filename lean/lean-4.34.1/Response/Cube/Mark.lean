module

public import Response.Cube.Transport
@[expose] public section

noncomputable section
open Set MeasureTheory
namespace Response.Cube.Ideal

theorem liftAux (Y Z A : Space) :
    Draw (timed (pair (pair Z A) Y)) (pair (timed (pair Z Y)) A)
      (fun p => ((p.1,p.2.1.1,p.2.2),p.2.1.2)) :=
  (measurePreserving_prodAssoc uniform (Z.μ.prod Y.μ) A.μ).symm.comp
    ((MeasurePreserving.id uniform).prod
      ((measurePreserving_prodAssoc Z.μ Y.μ A.μ).symm.comp
        (((MeasurePreserving.id Z.μ).prod Measure.measurePreserving_swap).comp
          (measurePreserving_prodAssoc Z.μ A.μ Y.μ))))

def arrival (d : ℕ) : (n : ℕ) → (subtree d n).X.Ω → ℝ
  | 0, x => x.1
  | _+1, x => x.1

theorem arrival_uniform (d n : ℕ) : Draw (subtree d n).X coin (arrival d n) := by
  cases n <;> exact measurePreserving_fst

def triple (d n : ℕ) (t : ℝ) :=
  atAll (subtree d n).X 3 (arrival d n ⁻¹' Iic t)

theorem triple_meas (d n : ℕ) (t : ℝ) : MeasurableSet (triple d n t) :=
  measurable_all _ _ _ (measurableSet_Iic.preimage (arrival_uniform d n).measurable)

theorem triple_mass (d n : ℕ) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    (iid 3 (subtree d n).X).μ.real (triple d n t) = t^3 := by
  rw [triple,iid_event,(arrival_uniform d n).measureReal_preimage
    measurableSet_Iic.nullMeasurableSet]
  exact congrArg (fun x => x^3) (uniform_below lo hi)

namespace Traced
variable {d n m k : ℕ} {A : Space}

def Fresh (p : Traced d n m k) (a : (row (subtree d n) m).Ω → A.Ω) :=
  ∃ q : (row (subtree d n) m).Ω → p.P.X.Ω,
    Draw (row (subtree d n) m) (pair p.P.X A) (fun x => (q x,a x)) ∧
      ∀ x, p.P.first (q x) = p.time x ∧ (q x ∈ p.P.valid ↔ p.proj x ∈ p.P.valid)

theorem Fresh.mass {p : Traced d n m k} {a : (row (subtree d n) m).Ω → A.Ω}
    (h : Fresh (A:=A) p a) (t : ℝ) {E : Set A.Ω} (he : MeasurableSet E) :
    (row (subtree d n) m).μ.real (p.visits t ∩ a ⁻¹' E) =
      (row (subtree d n) m).μ.real (p.visits t) * A.μ.real E := by
  obtain ⟨q,hq,eq⟩ := h
  rw [p.visits_eq,← rect,← hq.measureReal_preimage
    (((p.P.below_meas t).prod he).nullMeasurableSet)]
  congr 1
  ext x
  simp only [visits,Spine.below,mem_inter_iff,mem_preimage,mem_ofPred_eq,mem_prod]
  rw [(eq x).1,(eq x).2]
  rfl

def bottom (d n m : ℕ) (hm : 0 < m) : Traced d n m 0 :=
  let X := (subtree d n).X
  let h := (subtree_uniform d n).choose_spec
  let p := measurePreserving_eval (fun _ : Fin m => (iid 3 X).μ) (⟨0,hm⟩ : Fin m)
  let q := measurePreserving_eval (fun _ : Fin 3 => X.μ) (0 : Fin 3)
  ⟨Spine.empty,.nil,_,h.comp (q.comp p)⟩

theorem bottom_fresh (d n m : ℕ) (hm : 0 < m) (i : Fin (m+1)) :
    Fresh (A:=iid 3 (subtree d n).X) (bottom d n (m+1) (by omega)) (fun x => x i) := by
  let X := (subtree d n).X
  obtain ⟨u,h⟩ := subtree_uniform d n
  have p := measurePreserving_eval (fun _ : Fin m => (iid 3 X).μ) (⟨0,hm⟩ : Fin m)
  have q := measurePreserving_eval (fun _ : Fin 3 => X.μ) (0 : Fin 3)
  have f := ((h.comp (q.comp p)).prod (MeasurePreserving.id (iid 3 X).μ)).comp
    (Measure.measurePreserving_swap.comp (pick (iid 3 X) i))
  exact ⟨fun x => u (x (i.succAbove ⟨0,hm⟩) 0),f,fun _ => ⟨rfl,iff_of_true (mem_univ _) (mem_univ _)⟩⟩

theorem Fresh.step {p : Traced d n (d-2) k}
    {a : (row (subtree d n) (d-2)).Ω → A.Ω} (ha : Fresh (A:=A) p a)
    (hm : d-2 ≤ m+1) (j : Fin (m+1)) (i : Fin 3) (flip sib : Bool) :
    Fresh (A:=A) (p.step hm j i flip sib) (fun x => a (x j i).2) := by
  obtain ⟨q,hq,eq⟩ := ha
  let Y := row (subtree d n) (d-2)
  let Z := branches (subtree d n) d m
  let f := extract (Y:=Y) (Z:=p.P.X) q j i flip sib
  have h := (liftAux Z p.P.X A).comp (extract_law hq j i flip sib)
  refine ⟨f,?_,?_⟩
  · cases sib <;> exact h
  · intro x
    have e := eq (x j i).2
    have l : ∀ t (z : Z.Ω),
        (t,q (x j i).2,z) ∈ (p.P.extend d n m sib).valid ↔
        (t,p.proj (x j i).2,z) ∈ (p.P.extend d n m sib).valid := by
      intro t z
      change (q (x j i).2 ∈ p.P.valid ∧ p.P.first (q (x j i).2) ≤ t ∧
        z ∈ checkStep _ _ _ sib (p.P.first (q (x j i).2)) t) ↔ _
      rw [e.1,e.2]
      rfl
    cases sib <;> exact ⟨rfl,l _ _⟩

theorem Fresh.mark {p : Traced d n m k} {b : ℕ}
    {a : (row (subtree d n) m).Ω → (iid 3 (subtree d b).X).Ω}
    (ha : Fresh (A:=iid 3 (subtree d b).X) p a) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    (row (subtree d n) m).μ.real (p.visits t ∩ a ⁻¹' triple d b t) =
      (row (subtree d n) m).μ.real (p.visits t) * t^3 := by
  rw [ha.mass t (triple_meas d b t),triple_mass d b lo hi]

end Traced
end Response.Cube.Ideal
