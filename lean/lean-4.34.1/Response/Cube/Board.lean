module

public import Response.Cube.Travel
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube.Chart
open _root_.Response.Cube.Ideal
open _root_.Response.Cube.Ideal.Clock

variable {d m n B g j : ℕ} {W : Finset (Edge d)} {M : Mode d} {X : Space} {t c : ℝ}
    {s u v : Station M X t B} {a : Chart X W (n+1) (m+1)} {R : Multiset (Bundle X)}
    {E : Ideal.Experiment X}

structure Board (a : Chart X W (n+1) (m+1)) (s u : Station M X t B) where
  hd : 4 ≤ d
  hm : d-2 ≤ m+1
  upper : m+1 ≤ d
  fit : a.Fits s
  tape : a.Tape s u univ
  branches : ∀ q ∈ agenda u.ρ W, a.Branch u q

namespace Board
variable (b : Board a s u)

def stockAt (q : EventSlot d) :=
  if h : q ∈ agenda u.ρ W then (b.branches q h).child.resources else 0

def queue (F : Finset (EventSlot d)) := ∑ q ∈ F, b.stockAt q

def credit (z : X.Ω) (q : EventSlot d) :=
  if h : q ∈ agenda u.ρ W then
    fuel b.hd le_rfl (u.a.times z) ((b.branches q h).child.data z) t else 0

def reserve (g : ℕ) (v : Station M X t B) (j : ℕ) (F : Finset (EventSlot d)) :=
  ∀ z ∈ v.ideal, a.Clean s z → ∀ ω, v.real ω → ∀ U ⊆ F,
    (∀ q ∈ U, Entered u.ρ (u.a.times z) (a.data z) t ω q) →
    spend v j + ∑ q ∈ U, b.credit z q ≤
      spend s g + fuel b.hd b.hm (s.a.times z) (a.data z) t

theorem initial (g : ℕ) : b.reserve g u (g+W.card) (agenda u.ρ W) := by
  intro z hz clean ω _ U sub entered
  let L := fun q : U => (b.branches q.val (sub q.property)).child.data z
  have clean' := clean.extend b.tape.after b.fit.known
  have h := child_bill b.hd b.hm b.upper (L:=L)
    (fun q => (b.branches q.val (sub q.property)).desc z)
    (Station.ord hz) (b.fit.known.trans b.tape.after.sub) (b.tape.ready b.fit z hz)
    (fun q => entered q.val q.property) clean'.pos clean'.reg
  rw [b.tape.after.balance b.fit.known] at h
  have eq : ∑ q ∈ U, b.credit z q =
      ∑ q : U, fuel b.hd le_rfl (u.a.times z) (L q) t := by
    rw [← sum_attach]
    apply sum_congr rfl
    intro q _
    rw [credit,dite_eq_left (sub q.property)]
  rw [eq]
  have x := b.tape.local z hz
  unfold spend
  rw [Nat.cast_add]
  linarith

theorem supply (start : u.Stock (a.left univ + R)) :
    u.Stock (b.queue (agenda u.ρ W) + R) := by
  let F := agenda u.ρ W
  let f := fun q : F => (b.branches q.val q.property).idx
  have fi : Function.Injective f := by
    intro q p eq
    apply Subtype.ext
    exact (b.branches _ q.property).eq.symm.trans
      ((congrArg a.event eq).trans (b.branches _ p.property).eq)
  apply start.trim
  apply add_le_add _ le_rfl
  have e : b.queue F = ∑ i ∈ F.attach.image f, Station.below (a.slot i) := by
    unfold queue
    rw [← sum_attach,sum_image fi.injOn]
    apply sum_congr rfl
    intro q _
    rw [stockAt,dite_eq_left q.property]
    exact (b.branches _ q.property).resources
  rw [e]
  exact sum_le_sum_of_subset (subset_univ _)

end Board
end Response.Cube.Chart
