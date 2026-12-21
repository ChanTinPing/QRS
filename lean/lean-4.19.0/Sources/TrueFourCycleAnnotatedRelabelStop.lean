module

public import TrueFourCycleNativeFiniteOwnedStop
@[expose] public section

/-! A finite labeled clock space gives the very same first conflict
and actual action log as its physical-label embedding. Extra
unreachable integer addresses are not random coordinates. -/
namespace JSP960.TrueFourCycle.AnnotatedProgram
open JSP960.BookJointSurvival JSP960.BookJointSurvival.FirstRead

variable {Q Q' K K' V E A : Type*}
variable [DecidableEq Q] [DecidableEq Q'] [DecidableEq K] [DecidableEq K']

def mapMarker (emb : Q→Q') (p : Q×E) : Q'×E := (emb p.1,p.2)

def mapAliasAnswer (emb : Q→Q') :
    (A⊕((Q×E)×(Q×E)))→(A⊕((Q'×E)×(Q'×E))) :=
  Sum.map id (fun q => (mapMarker emb q.1,mapMarker emb q.2))

theorem stopWithMarkers_relabel_run (emb : Q↪Q') (key : K↪K')
    (kind : Q→K) (kind' : Q'→K') (hKind : ∀ q,kind' (emb q)=key (kind q))
    (s : SeenMarkers Q K E) (s' : SeenMarkers Q' K' E)
    (hState : ∀ k,s' (key k)=(s k).map (mapMarker emb))
    (P : AnnotatedProgram Q V E A) (get : Q'→V) :
    (((P.relabel emb).stopWithMarkers kind' s').run get) =
      (((P.stopWithMarkers kind s).run (get∘emb)).1,
        mapAliasAnswer emb ((P.stopWithMarkers kind s).run (get∘emb)).2) := by
  induction P generalizing s s' with
  | stop a => rfl
  | emit e p ih => simp only [relabel,stopWithMarkers,run,ih _ _ hState]
  | ask q e next ih =>
    have hS' : s' (kind' (emb q))=(s (kind q)).map (mapMarker emb) := by rw [hKind,hState]
    cases hs : s (kind q) with
    | none =>
      have hh : s' (kind' (emb q))=none := by simpa only [hs,Option.map_none] using hS'
      have hreg (k : K) :
          (rememberMarker s' (kind' (emb q)) (emb q) e) (key k) =
            (rememberMarker s (kind q) q e k).map (mapMarker emb) := by
        by_cases h : k=kind q
        · subst k
          simp [rememberMarker,hKind,mapMarker]
        · have h' : key k≠key (kind q) := fun he=>h (key.injective he)
          simp [rememberMarker,hKind,h,h',hState]
      simp only [relabel,stopWithMarkers,hs,hh,run,Function.comp_apply,ih _ _ _ hreg]
    | some u =>
      rcases u with ⟨r,d⟩
      have hh : s' (kind' (emb q))=some (emb r,d) := by
        simpa only [hs,Option.map_some,mapMarker] using hS'
      by_cases h : r=q
      · subst r
        simp only [relabel,stopWithMarkers,hs,hh,mapMarker,if_true,run,
          Function.comp_apply,ih _ _ _ hState]
      · have h' : emb r≠emb q := fun he=>h (emb.injective he)
        simp only [relabel,stopWithMarkers,hs,hh,mapMarker,h',h,if_false,run,mapAliasAnswer,Sum.map_inr]

theorem empty_stopWithMarkers_relabel_run (emb : Q↪Q') (key : K↪K')
    (kind : Q→K) (kind' : Q'→K') (hKind : ∀ q,kind' (emb q)=key (kind q))
    (P : AnnotatedProgram Q V E A) (get : Q'→V) :
    (((P.relabel emb).stopWithMarkers kind' (fun _=>none)).run get) =
      (((P.stopWithMarkers kind (fun _=>none)).run (get∘emb)).1,
        mapAliasAnswer emb ((P.stopWithMarkers kind (fun _=>none)).run (get∘emb)).2) :=
  stopWithMarkers_relabel_run emb key kind kind' hKind _ _ (by intro; rfl) P get

end JSP960.TrueFourCycle.AnnotatedProgram

