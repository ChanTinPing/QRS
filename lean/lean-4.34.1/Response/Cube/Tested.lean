module

public import Response.Cube.Station
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube.Station
open _root_.Response.Cube.Ideal
open _root_.Response.Cube.Ideal.Clock

variable {d n B : ℕ} {M : Mode d} {X Z : Space} {t : ℝ}
    {s u : Station M X t B} {e : Edge d} {k : Fin d}
    {q : Bundle.Slot X (young d n)} {l : List (Bundle X)} {f : others e k ≃ Fin 3}

/-- The only new physical labels on a continuing positive branch
are the three labels just tested. A negative branch records a
universal real rejection, including a redundant spoke rejection. -/
structure Tested (s u : Station M X t B) (e : Edge d) (k : Fin d)
    (q : Bundle.Slot X (young d n)) (f : others e k ≃ Fin 3)
    (l : List (Bundle X)) : Prop extends After s u where
  keep : ∀ j, s.pending j → j ≠ (e,k) → u.pending j
  result : (u.K = s.K ∧ (∀ ω, u.real ω → ¬query (others e k) ω) ∧
      (∀ z ∈ u.ideal, q z ∉ Ideal.triple d (n+1) t) ∧ u.haveList (Bundle.children (young d n) q ++ l)) ∨
    (u.K = s.K ∪ others e k ∧ Safe M.inside s.K e k ∧ u.C = s.C ∧
      (∀ z, ∀ i : others e k, value (u.a.times z) i.val = (q z (f i)).1) ∧
      u.haveList (Bundle.children (young d n) q ++ l))

variable {a : Unread s.a (others e k) Z}
    (eq : ∀ z i, a.read (s.a.other z) i = (q z (f i)).1)

include eq

theorem failed (p : s.pending (e,k)) (avail : Bundle.Available (a.fail t) (Bundle.pack (Bundle.children (young d n) q ++ l)))
    {D : Cell X} (state : D.set = (a.fail t).condition (bin t s.ρ)) :
    ∃ u, Tested s u e k q f l ∧ u.D = D ∧
      u.real = transcript s.K s.ρ (insert (others e k) s.C) := by
  obtain ⟨C,h,hC,cs⟩ := M.rejected s.valid p
  let v : Station M X t B :=
    ⟨s.K,s.ρ,C,hC,s.base,s.known,s.bound,s.Y,a.fail t,D,state⟩
  have real : ∀ ω, v.real ω → s.real ω ∧ ¬query (others e k) ω := by
    intro ω hw
    change (fun ω => transcript s.K s.ρ s.C ω ∧ ¬query (others e k) ω) ω
    rw [h]
    exact hw
  have ideal : v.ideal ⊆ s.ideal \ a.active t := by
    change D.set ⊆ s.D.set \ a.active t
    rw [state,s.state,a.fail_eq]
  refine ⟨v,⟨⟨Subset.rfl,fun ω hw => (real ω hw).1,fun _ hz => (ideal hz).1,fun _ => rfl⟩,
    ?_,.inl ⟨rfl,fun ω hw => (real ω hw).2,?_,avail⟩⟩,rfl,?_⟩
  · intro j hj ne
    change Pending M.inside s.K C j.1 j.2
    rcases cs with rfl|rfl
    · exact hj
    · exact p.after_no hj ne
  · intro z hz all
    apply (ideal hz).2
    apply active_iff.mpr
    intro i
    change a.read (s.a.other z) i ≤ t
    rw [eq]
    exact all (f i) (Set.mem_univ _)
  · rw [← failure_transcript,h]

theorem hit (p : s.pending (e,k)) (safe : Safe M.inside s.K e k)
    (room : s.K.card+3 ≤ M.base.card+B)
    (avail : Bundle.Available (a.grow safe.new.symm)
      (Bundle.pack (Bundle.children (young d n) q ++ l)))
    {σ : Ranking (s.K ∪ others e k)} (ok : σ ∈ extensions s.ρ (s.K ∪ others e k))
    {D : Cell X} (state : D.set = (a.grow safe.new.symm).condition (bin t σ)) :
    ∃ u, Tested s u e k q f l ∧ u.D = D ∧ u.real = transcript (s.K ∪ others e k) σ s.C := by
  have bound : (s.K ∪ others e k).card ≤ M.base.card+B := by
    apply le_trans (card_union_le _ _)
    rw [others,children_card _ p.proper]
    exact room
  let v : Station M X t B :=
    ⟨_,σ,s.C,M.positive s.valid p safe ok,s.base.trans subset_union_left,
      s.known.trans subset_union_left,bound,Z,a.grow safe.new.symm,D,state⟩
  refine ⟨v,⟨⟨subset_union_left,?_,?_,fun _ => Clock.left _ _ _⟩,?_,
    .inr ⟨rfl,safe,rfl,?_,avail⟩⟩,rfl,rfl⟩
  · intro ω hw
    change transcript (s.K ∪ others e k) σ s.C ω at hw
    exact ⟨⟨subset_union_left.trans hw.1.1,hw.1.2⟩,
      (extension_iff subset_union_left ω.1).mp (hw.2.symm ▸ ok)⟩
  · intro z hz
    apply Set.inter_subset_left (t:=a.active t)
    change z ∈ s.D.set ∩ a.active t
    rw [s.state,a.grow_eq safe.new.symm]
    change z ∈ D.set at hz
    rw [state] at hz
    exact ⟨⟨hz.1.1,(extends_iff subset_union_left hz.1.2).mp ok⟩,hz.2⟩
  · intro j hj ne
    exact p.after_yes safe hj ne
  · intro z i
    rw [agrees _ (show i.val ∈ v.K from mem_union.mpr (.inr i.property))]
    exact (congrFun (Clock.right safe.new.symm (s.a.times z) (a.read (s.a.other z))) i).trans
      (eq z i)

end Response.Cube.Station
