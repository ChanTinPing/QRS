module

public import Response.Cube.Pool
@[expose] public section

noncomputable section
open Set MeasureTheory
namespace Response.Cube.Ideal

/-- A specified factor in the independent branches. The complement
is retained in full, in a new product order. -/
structure Focus (X A R : Space) where
  get : X.Ω → A.Ω
  rest : X.Ω → R.Ω
  law : Draw X (pair A R) (fun x => (get x,rest x))

namespace Focus
variable {X A B C R S : Space}

def first (A R : Space) : Focus (pair A R) A R :=
  ⟨Prod.fst,Prod.snd,MeasurePreserving.id _⟩

def second (A R : Space) : Focus (pair R A) A R :=
  ⟨Prod.snd,Prod.fst,Measure.measurePreserving_swap⟩

def nth (A : Space) {m : ℕ} (j : Fin (m+1)) : Focus (iid (m+1) A) A (iid m A) :=
  ⟨fun x => x j,fun x i => x (j.succAbove i),pick A j⟩

def inside (p : Focus X A R) (q : Focus A B S) : Focus X B (pair S R) where
  get x := q.get (p.get x)
  rest x := (q.rest (p.get x),p.rest x)
  law := (measurePreserving_prodAssoc B.μ S.μ R.μ).comp
    ((q.law.prod (MeasurePreserving.id R.μ)).comp p.law)

def left (p : Focus X A R) (Y : Space) : Focus (pair X Y) A (pair R Y) :=
  (first X Y).inside p

def right (p : Focus X A R) (Y : Space) : Focus (pair Y X) A (pair R Y) :=
  (second X Y).inside p

theorem remaining {m : ℕ} {i j : Fin (m+1)} (h : i ≠ j) (A : Space) :
    ∃ k, ∀ x : (iid (m+1) A).Ω, (nth A j).rest x k = x i := by
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq h
  exact ⟨k,fun x => congrArg x hk⟩

end Focus

namespace Clock.Pool
variable {X Y U A R Z : Space} {d : ℕ} {K W : Finset (Edge d)}
    {a : Layout X Y K}

def focus (p : Pool a U Z) (s : Focus U A R) : Pool a (pair A R) Z :=
  p.rearrange s.law

def extract (p : Pool a U Z) (s : Focus U (iid 3 (timed A)) R) (f : W ≃ Fin 3) :=
  (p.focus s).collect f

theorem hit (p : Pool a U Z) (s : Focus U (iid 3 (timed A)) R) (f : W ≃ Fin 3)
    (x : X.Ω) (t : ℝ) :
    x ∈ (p.extract s f).clocksFrom.active t ↔
      ∀ i, (s.get (p.take (a.other x)) i).1 ≤ t := by
  change (fun i : W => (s.get (p.take (a.other x)) (f i)).1) ∈ activeAll W t ↔ _
  rw [active_iff]
  exact ((show (∀ i, (s.get (p.take (a.other x)) i).1 ≤ t) ↔
    ∀ i, (s.get (p.take (a.other x)) (f i)).1 ≤ t from f.surjective.forall).symm)

theorem child_clocks (p : Pool a U Z) (s : Focus U (iid 3 (timed A)) R)
    (f : W ≃ Fin 3) (h : Disjoint K W) (x : X.Ω) (i : W) :
    restrict Finset.subset_union_right (((p.extract s f).clocksFrom.grow h).times x) i =
      (s.get (p.take (a.other x)) (f i)).1 :=
  congrFun (Clock.right h _ _) i

theorem retained (p : Pool a U Z) (s : Focus U (iid 3 (timed A)) R)
    (f : W ≃ Fin 3) (h : Disjoint K W) (t : ℝ) (x : X.Ω) :
    let q := p.extract s f
    let target := ((fun i => (s.get (p.take (a.other x)) i).2),s.rest (p.take (a.other x)))
    (q.onSuccess h).take ((q.clocksFrom.grow h).other x) = target ∧
      (q.onFailure t).take ((q.clocksFrom.fail t).other x) = target :=
  ⟨rfl,rfl⟩

end Clock.Pool
end Response.Cube.Ideal
