module

public import Response.Cube.GroupScan
public import Response.Cube.Labels
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube.Chart
open _root_.Response.Cube.Ideal
open _root_.Response.Cube.Ideal.Clock

variable {d m n B : ℕ} {W : Finset (Edge d)} {M : Mode d} {X : Space} {t : ℝ}
    {s u v : Station M X t B} {a : Chart X W (n+1) m} {A : Finset (Loc W m)}
    {j : Loc W m}

structure Registered (a : Chart X W (n+1) m) (s u : Station M X t B) (j : Loc W m) : Prop where
  known : kids (a.event j) ⊆ u.K
  fresh : Disjoint (kids (a.event j)) s.K
  inside : ∀ e ∈ kids (a.event j), M.inside e
  labels : ∃ f : kids (a.event j) ≃ Fin 3,
    ∀ z, ∀ i : kids (a.event j), value (u.a.times z) i.val = (a.slot j z (f i)).1
  children : ∀ e ∈ kids (a.event j), ∃ p : Fin d, p ≠ e.val.1 ∧
    face e p = face (a.event j).1 (a.event j).2 ∧
    ∀ k ≠ e.val.1, k ≠ p → u.pending (e,k)

def Rejected (a : Chart X W (n+1) m) (u : Station M X t B) (j : Loc W m) :=
  (∀ ω, u.real ω → ¬query (kids (a.event j)) ω) ∧
  (∀ z ∈ u.ideal, a.slot j z ∉ Ideal.triple d (n+1) t)

theorem Rejected.unknown (r : a.Rejected u j) : ¬kids (a.event j) ⊆ u.K :=
  denied u.feasible r.1

theorem Tape.status (h : Tape a s u A) (fit : a.Fits s) (hj : j ∈ A) :
    a.Rejected u j ∨ a.Registered s u j := by
  induction h with
  | start => simp at hj
  | @step u v P i f prev new test ih =>
    rcases mem_insert.mp hj with rfl|mem
    · rcases test.result with ⟨_,off,no⟩|⟨eq,safe,cs,lab⟩
      · exact .inl ⟨off,no⟩
      right
      refine ⟨by rw [eq]; exact subset_union_right,disjoint_of_subset_right prev.after.sub safe.new,
        safe.inside,⟨f,lab⟩,?_⟩
      intro e he
      obtain ⟨p,hp,ep,openRows⟩ := (prev.next fit new).open_child safe
        (M.facts u.valid).2.2 he
      refine ⟨p,hp,ep,?_⟩
      intro k hk ne
      change Pending M.inside v.K v.C e k
      rw [eq,cs]
      exact openRows k hk ne
    · rcases ih mem with r|r
      · exact .inl ⟨fun ω hw => r.1 ω (test.real ω hw),fun z hz => r.2 z (test.ideal hz)⟩
      right
      refine ⟨r.known.trans test.sub,r.fresh,r.inside,?_,?_⟩
      · obtain ⟨b,hb⟩ := r.labels
        exact ⟨b,fun z e => (test.toAfter.eq z (r.known e.property)).trans (hb z e)⟩
      · intro e he
        obtain ⟨p,hp,ep,op⟩ := r.children e he
        refine ⟨p,hp,ep,fun k hk ne => test.keep _ (op k hk ne) ?_⟩
        intro eq
        exact disjoint_left.mp r.fresh he (fit.known
          ((show e = i.1.val from congrArg Prod.fst eq).symm ▸ i.1.property))

theorem Tape.registered (h : Tape a s u A) (fit : a.Fits s) (hj : j ∈ A)
    (on : kids (a.event j) ⊆ u.K) : a.Registered s u j :=
  (h.status fit hj).resolve_left (fun r => r.unknown on)

end Response.Cube.Chart
