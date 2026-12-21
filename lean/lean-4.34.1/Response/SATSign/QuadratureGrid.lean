module

public import Response.SATSign.GammaMesh
@[expose] public section

namespace Response.SATSign

def meshNodes : List (ℕ × ℕ) :=
  ((List.range 129).flatMap fun j => (List.range 33).map fun n => (j,n)).filter
    (fun (j,n) => j+n≠0)

set_option maxRecDepth 6000 in
theorem meshNodes_count : meshNodes.length = 4256 := by decide +kernel

theorem meshNodes_supported (p : ℕ × ℕ) (hp : p ∈ meshNodes) :
    p.1 ≤ 128 ∧ p.2 ≤ 32 ∧ (0 < p.1 ∨ 0 < p.2) := by
  obtain ⟨j,n⟩ := p
  simp only [meshNodes, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map,
    Prod.mk.injEq,decide_eq_true_eq] at hp
  obtain ⟨⟨a,ha,b,hb,he,he'⟩, hne⟩ := hp
  omega

noncomputable def normalizedWeight (j n : ℕ) : ℝ :=
  gammaWeight n ((j:ℝ)/8) / (if j=0 then 32 else 16)

def normalizedWeightBox (j n : ℕ) : Box :=
  (gammaMesh j n).divPos (if j=0 then 32 else 16)

theorem normalizedWeightBox_sound (j n : ℕ) (h : 0 < j ∨ 0 < n) :
    (normalizedWeightBox j n).Holds meshScale (normalizedWeight j n) := by
  unfold normalizedWeightBox normalizedWeight
  split_ifs with hj
  · exact Box.holds_divPos (by norm_num) (gammaMesh_sound j n h)
  · exact Box.holds_divPos (by norm_num) (gammaMesh_sound j n h)

end Response.SATSign
