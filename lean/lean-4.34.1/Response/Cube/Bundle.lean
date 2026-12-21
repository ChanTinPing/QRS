module

public import Response.Cube.Focus
@[expose] public section

noncomputable section
open Set MeasureTheory
namespace Response.Cube.Ideal.Clock

/-- A family of coordinates of the original ideal sample, together
with the marginal space needed when requesting them. -/
structure Bundle (X : Space) where
  target : Space
  read : X.Ω → target.Ω

namespace Bundle
variable {X Y Z : Space} {d : ℕ} {K : Finset (Edge d)}

def join (p q : Bundle X) : Bundle X :=
  ⟨pair p.target q.target,fun x => (p.read x,q.read x)⟩

def empty (X : Space) : Bundle X := ⟨trivialTail,fun _ => 0⟩

def pack : List (Bundle X) → Bundle X
  | [] => empty X
  | p::l => join p (pack l)

def Gives (p q : Bundle X) :=
  ∃ f : p.target.Ω → q.target.Ω, Draw p.target q.target f ∧ ∀ x, f (p.read x) = q.read x

def Available (a : Layout X Y K) (p : Bundle X) :=
  ∃ (Z : Space) (s : Pool a p.target Z), ∀ x, s.take (a.other x) = p.read x

variable {p q r u : Bundle X} {a : Layout X Y K}

theorem Available.change (h : Available a p) (g : Gives p q) : Available a q := by
  obtain ⟨Z,s,eq⟩ := h
  obtain ⟨f,law,map⟩ := g
  exact ⟨Z,s.rearrange law,fun x => (congrArg f (eq x)).trans (map x)⟩

namespace Gives

theorem refl (p : Bundle X) : Gives p p := ⟨id,MeasurePreserving.id _,fun _ => rfl⟩

theorem trans (h : Gives p q) (g : Gives q r) : Gives p r := by
  obtain ⟨f,hf,ef⟩ := h
  obtain ⟨g,hg,eg⟩ := g
  exact ⟨g ∘ f,hg.comp hf,fun x => (congrArg g (ef x)).trans (eg x)⟩

theorem both (h : Gives p q) (g : Gives r u) : Gives (join p r) (join q u) := by
  obtain ⟨f,hf,ef⟩ := h
  obtain ⟨g,hg,eg⟩ := g
  exact ⟨Prod.map f g,hf.prod hg,fun x => Prod.ext (ef x) (eg x)⟩

theorem right (p : Bundle X) (g : Gives q r) : Gives (join p q) (join p r) :=
  (refl p).both g

theorem left (q : Bundle X) (h : Gives p r) : Gives (join p q) (join r q) :=
  h.both (refl q)

theorem swap (p q : Bundle X) : Gives (join p q) (join q p) :=
  ⟨Prod.swap,Measure.measurePreserving_swap,fun _ => rfl⟩

theorem assoc (p q r : Bundle X) : Gives (join (join p q) r) (join p (join q r)) :=
  ⟨_,measurePreserving_prodAssoc p.target.μ q.target.μ r.target.μ,fun _ => rfl⟩

theorem insertEmpty (p : Bundle X) : Gives p (join p (empty X)) :=
  ⟨fun x => (x,(0 : ℝ)),⟨measurable_id.prodMk measurable_const,(Measure.prod_dirac _).symm⟩,fun _ => rfl⟩

theorem dropRight (p q : Bundle X) : Gives (join p q) p :=
  ⟨Prod.fst,measurePreserving_fst,fun _ => rfl⟩

theorem dropLeft (p q : Bundle X) : Gives (join p q) q :=
  ⟨Prod.snd,measurePreserving_snd,fun _ => rfl⟩

theorem perm {l m : List (Bundle X)} (eq : l.Perm m) : Gives (pack l) (pack m) := by
  induction eq with
  | nil => exact refl _
  | cons x _ ih => exact right x ih
  | swap x y l => exact ⟨_,turn y.target x.target (pack l).target,fun _ => rfl⟩
  | trans _ _ g h => exact g.trans h

theorem append (l m : List (Bundle X)) : Gives (join (pack l) (pack m)) (pack (l ++ m)) := by
  induction l with
  | nil => exact dropLeft _ _
  | cons p l ih => exact (assoc p (pack l) (pack m)).trans (right p ih)

end Gives
end Bundle
end Response.Cube.Ideal.Clock
