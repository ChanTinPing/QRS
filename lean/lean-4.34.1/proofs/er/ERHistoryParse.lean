module

public import ERHistoryBlend
@[expose] public section

/-! When a reader uses only the outgoing half, every active request
in a physical star is the representative of the incoming half. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro ReportFixed Information
open scoped Classical Topology

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

variable {n : ℕ}

variable (t : Half H.J k → Letters hd hk H)
    {Γ : Channel (Letters hd hk H)} (K : Reader Γ)
    (hs : Stationary hk H.ν H.U hd H.build)

def direct (i : Fin n → H.J) (w : Word k n) (b : Fin n) := t (i b,w b)

def barePacket (i : Fin n → H.J) := Information.observe (direct hd hk H t i) (mixWord hk H i)

def halfReader := K.remap (fun a => t a.val.1)

include hs in
theorem half_live (j : Z l) (i : Fin (j.val+1) → H.J) (w : Word k (j.val+1))
    (hi : (bare H (j.val+1)).w i ≠ 0) (hw : (mixWord hk H i).w w ≠ 0)
    (b : Fin (j.val+1)) :
    ∃ a : Letters hd hk H, a.val.1 = (i b,w b) := by
  let S := stars hk H.ν H.U H.build
  have pos := Stock.used hd S _ (used_mix hk H j i w hi hw) b
  have sy := symmetric hk H.ν H.U hd H.build
  let rev := Stock.reverse hd S Prod.swap
  let a : Letters hd hk H := ⟨_,pos⟩
  exact ⟨rev a,congrArg Prod.fst (Stock.reverse_val hd S Prod.swap (sy hs) a)⟩

include hs in
theorem parse_leaf (j : Z l) :
    parsed K (leafPacket (actual hd hk H) (reflectTag hd hk H) j)
      (bare H (j.val+1)) (barePacket hd hk H t) (halfReader hd hk H t K) := by
  intro q
  let S := stars hk H.ν H.U H.build
  let F (z : Star l (Letters hd hk H) k j) :=
    (halfReader hd hk H t K).likelihood (fun b => reflectTag hd hk H (z b).tag) q
  change avg (SATGraph.push (S j) (Stock.mapWord hd S)) F =
    avg (bare H (j.val+1)) (fun i => avg (mixWord hk H i)
      (fun w => K.likelihood (direct hd hk H t i w) q))
  rw [SATGraph.avg_push]
  unfold S
  rw [star_mix]
  unfold avg
  apply sum_congr rfl
  intro i _
  by_cases hi : (bare H (j.val+1)).w i = 0
  · rw [hi,zero_mul,zero_mul]
  congr 1
  apply sum_congr rfl
  intro w _
  by_cases hw : (mixWord hk H i).w w = 0
  · rw [hw,zero_mul,zero_mul]
  have use := used_mix hk H j i w hi hw
  simp only [F,Reader.likelihood,halfReader,Reader.remap,reflectTag,Stock.reverse_val hd _
    Prod.swap (symmetric hk H.ν H.U hd H.build hs),Prod.swap,Stock.map_tag hd _ _ use]
  rfl

#print axioms parse_leaf
end Response.ERLower.WordKernel
