module

public import BookPrivateCavityAcyclicSupport
@[expose] public section

namespace JSP960.BookPrivateCavity
open SimpleGraph SimpleGraph.Walk
open scoped BigOperators

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {adj : W → W → Prop} [DecidableRel adj]

omit [Fintype V] [DecidableRel G.Adj] in
theorem walk_exists_crossing (S : Finset V) {x y : V} (p : G.Walk x y)
    (hx : x ∈ S) (hy : y ∉ S) :
    ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons x z y h p ih =>
    by_cases hz : z ∈ S
    · exact ih hz hy
    · exact ⟨x,hx,z,hz,h⟩

def restrictMap {A B : Finset V} (h : A ⊆ B) (f : B → W) (a : A) : W :=
  f ⟨a.1,h a.2⟩

abbrev constrainedMap (G : SimpleGraph V) (adj : W → W → Prop) (S : Finset V) (f : S → W) :=
  {g : V → W // (∀ x y, G.Adj x y → adj (g x) (g y)) ∧ ∀ x : S, g x = f x}

theorem connected_extension_card (hconn : G.Connected) {Δ : ℕ}
    (hdegree : ∀ w : W, Fintype.card {z // adj w z} ≤ Δ)
    (S : Finset V) (hne : S.Nonempty) (f : S → W) :
    Fintype.card (constrainedMap (G:=G) (adj:=adj) S f) ≤ Δ ^ (Fintype.card V - S.card) := by
  classical
  generalize hk : Fintype.card V - S.card = k
  induction k using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    by_cases htop : S = Finset.univ
    · have hS (x : V) : x ∈ S := by simp [htop]
      have hsub : Subsingleton (constrainedMap G adj S f) := ⟨fun u v => by
        apply Subtype.ext
        funext x
        exact (u.2.2 ⟨x,hS x⟩).trans (v.2.2 ⟨x,hS x⟩).symm⟩
      have hk0 : k = 0 := by simp [htop] at hk; omega
      simpa [hk0] using (Fintype.card_le_one_iff_subsingleton.mpr hsub : Fintype.card (constrainedMap G adj S f) ≤ 1)
    · obtain ⟨x,hx⟩ := hne
      obtain ⟨y,hy⟩ : ∃ y : V, y ∉ S := by
        simpa [Finset.eq_univ_iff_forall, not_forall] using htop
      obtain ⟨a,ha,b,hb,hab⟩ := walk_exists_crossing S (hconn x y).some hx hy
      let S' := insert b S
      have he (t : S') : t.1 ≠ b → t.1 ∈ S := by
        intro h
        exact (Finset.mem_insert.mp t.2).resolve_left h
      let f' (w : {z // adj (f ⟨a,ha⟩) z}) (t : S') : W :=
        if h : t.1 = b then w.1 else f ⟨t.1, he t h⟩
      let encode (g : constrainedMap G adj S f) :
          Σ w : {z // adj (f ⟨a,ha⟩) z}, constrainedMap G adj S' (f' w) := by
        let w : {z // adj (f ⟨a,ha⟩) z} :=
          ⟨g.1 b, g.2.2 ⟨a,ha⟩ ▸ g.2.1 a b hab⟩
        refine ⟨w, ⟨g.1,g.2.1,?_⟩⟩
        intro t
        unfold f'
        split
        · rename_i h
          change g.1 t.1 = g.1 b
          rw [h]
        · rename_i hh
          exact g.2.2 ⟨t.1, he t hh⟩
      have hinj : Function.Injective encode := by
        intro u v huv
        exact Subtype.ext (congrArg (fun z => z.2.1) huv)
      have hc' : S'.card = S.card+1 := Finset.card_insert_of_notMem hb
      have hcbd : S'.card ≤ Fintype.card V :=
        (Finset.card_le_card (Finset.subset_univ _)).trans_eq Finset.card_univ
      have hk' : Fintype.card V - S'.card = k-1 := by omega
      have hkpos : 0 < k := by omega
      have hne' : S'.Nonempty := ⟨b, Finset.mem_insert_self _ _⟩
      calc
        _ ≤ Fintype.card (Σ w : {z // adj (f ⟨a,ha⟩) z}, constrainedMap G adj S' (f' w)) :=
          Fintype.card_le_of_injective encode hinj
        _ ≤ Fintype.card {z // adj (f ⟨a,ha⟩) z} * Δ^(k-1) := by
          rw [Fintype.card_sigma]
          simpa [nsmul_eq_mul] using Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) =>
            ih (k-1) (by omega) S' hne' (f' w) hk')
        _ ≤ Δ ^ k := by
          convert Nat.mul_le_mul_right (Δ^(k-1)) (hdegree (f ⟨a,ha⟩)) using 1
          conv_lhs => rw [show k = (k-1)+1 by omega, pow_succ, Nat.mul_comm]

abbrev anchorMaps (G : SimpleGraph V) (adj : W → W → Prop) (S : Finset V)
    (A : Finset (S → W)) :=
  {g : V → W // (∀ x y, G.Adj x y → adj (g x) (g y)) ∧ (fun x : S => g x) ∈ A}

/-- Count implementations of a connected support by a set of possible anchored
labels times one maximum-degree factor per remaining support vertex. -/
theorem connected_anchored_card (hconn : G.Connected) {Δ : ℕ}
    (hdegree : ∀ w : W, Fintype.card {z // adj w z} ≤ Δ)
    (S : Finset V) (hne : S.Nonempty) (A : Finset (S → W)) :
    Fintype.card (anchorMaps G adj S A) ≤ A.card * Δ ^ (Fintype.card V - S.card) := by
  classical
  let encode (g : anchorMaps G adj S A) :
      Σ a : A, constrainedMap G adj S a.1 :=
    ⟨⟨_,g.2.2⟩,⟨g.1,g.2.1,fun _ => rfl⟩⟩
  have hi : Function.Injective encode := fun _ _ h =>
    Subtype.ext (congrArg (fun z => z.2.1) h)
  calc
    _ ≤ Fintype.card (Σ a : A, constrainedMap G adj S a.1) :=
      Fintype.card_le_of_injective encode hi
    _ ≤ _ := by
      rw [Fintype.card_sigma]
      calc
        _ ≤ ∑ _a : A, Δ^(Fintype.card V-S.card) :=
          Finset.sum_le_sum (fun a _ => connected_extension_card hconn hdegree S hne a.1)
        _ = _ := by simp

end JSP960.BookPrivateCavity

