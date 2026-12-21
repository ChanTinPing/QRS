module

public import RegularDisjoint
public import RegularLiftCycle
@[expose] public section

/-! A survivor has a simple underlying graph and acyclic menu edges.
An exposed socket would extend backwards to paths of every length. -/
open Finset Equiv Response.ER.Warning Response.ER.Warning.Net SimpleGraph
open scoped Classical
noncomputable section
namespace Response.Regular.PairingLimit.Planted

open Marked

private theorem no_exposed_of_acyclic {S V C : Type} [Fintype V]
    {net : Net S V} {H : SimpleGraph V} {m : S → Option C}
    (forest : H.IsAcyclic) (edge : ∀ i, net.residual m i → H.Adj (net.src i) (net.dst i))
    (unique : ∀ i j, net.src i = net.src j → net.dst i = net.dst j → i = j) :
    ∀ v, ¬ net.exposed m v := by
  intro v hv
  obtain ⟨T, ⟨i, hi, _⟩, prev⟩ := hv
  have paths (r : ℕ) (i : S) (hi : T i) :
      ∃ (u : V) (w : H.Walk u (net.dst i)),
        w.IsPath ∧ w.length = r+1 ∧ w.penultimate = net.src i := by
    induction r generalizing i with
    | zero =>
      let a := edge i (prev i hi).1
      exact ⟨_, .cons a .nil, by simp [a.ne], rfl, rfl⟩
    | succ r ih =>
      obtain ⟨j, hj, hjoin, hne⟩ := (prev i hi).2
      obtain ⟨u, w, hw, len, last⟩ := ih j hj
      let w' := w.copy rfl hjoin
      have hw' : w'.IsPath := (Walk.isPath_copy _ _ _).mpr hw
      have len' : w'.length = r+1 := by simpa only [w', Walk.length_copy] using len
      have last' : w'.penultimate = net.src j := by
        simpa only [w', Walk.penultimate, Walk.getVert_copy, Walk.length_copy] using last
      let a := edge i (prev i hi).1
      have avoid : net.dst i ∉ w'.support := by
        intro hover
        have eq := (forest.eq_penultimate_of_adj_end hw' a hover).trans last'
        exact hne (unique j (net.rev i) eq.symm (hjoin.trans (net.dst_rev i).symm))
      exact ⟨u, w'.concat a, hw'.concat avoid a, by rw [Walk.length_concat, len'],
        Walk.penultimate_concat w' a⟩
  obtain ⟨u, w, hw, len, _⟩ := paths (Fintype.card V) i hi
  have short := hw.length_lt
  omega

variable {k d m n : ℕ} (τ : (n : ℕ) → socket n (d+1) → socket n (d+1))
    (φ : Fin m × Bool ≃ socket n (d+1))
    (hτ : ∀ a b, τ n (φ (a,b)) = φ (a,!b)) (σ : Perm (Fin m × Bool))
    (tilt : ℕ → (Star k (d+1) → ℕ) → ℝ)
    (good : (n : ℕ) → Sample (Star k (d+1)) n (d+1) → Prop)

include hτ in
theorem survivors_unexposed (x : Twin.Msg (Fin n) k d)
    (hx : x ∈ survivors τ tilt good (φ.permCongr σ)) :
    ∀ v, ¬ (groupedNet φ σ).exposed x v := by
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  have paired : pairedTape φ σ y := (tape_retained τ φ hτ σ tilt good y hy).1
  have clear : ∀ i, violations τ (menuRule k (d+1)) n (y,φ.permCongr σ) i = 0 :=
    (mem_filter.mp hy).2.2.2
  have noBan (i : ℕ) (P : Pattern n (d+1)) (hP : P ∈ rings n (d+1) i)
      (hit : fits (τ n) (φ.permCongr σ) P) : ¬ menuRule k (d+1) n P y := by
    intro hb
    have h := clear i
    unfold violations at h
    exact filter_eq_empty_iff.mp (card_eq_zero.mp h) hP ⟨hit,hb⟩
  let net := groupedNet φ σ
  have rev_eq : mate (τ n) (φ.permCongr σ) = net.rev := mate_permCongr φ (τ n) hτ σ
  have inv : Function.Involutive (τ n) := by
    intro s
    obtain ⟨⟨a,b⟩,rfl⟩ := φ.surjective s
    simp only [hτ, Bool.not_not]
  obtain ⟨G, hG⟩ : ∃ G, realizes G (mate (τ n) (φ.permCongr σ)) := by
    apply (simple_iff (rev_eq ▸ net.turn) (fun i => rev_eq ▸ Twin.turns φ σ i)).mpr
    funext i
    rw [← short_occurrences _ _ inv i]
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro P hP hit
    have hr : P ∈ rings n (d+1) i.val := by fin_cases i <;> exact hP
    exact noBan i.val P hr hit (Or.inl (by rw [(rings_circuit _ _ hr).2]; omega))
  let H : SimpleGraph (Fin n) := {
    Adj := fun v w => G.Adj v w ∧ ∃ c, c ∈ Twin.menu (y v) ∧ c ∈ Twin.menu (y w)
    symm := ⟨by rintro v w ⟨e,c,hv,hw⟩; exact ⟨e.symm,c,hw,hv⟩⟩
    loopless := ⟨fun v h => h.1.ne rfl⟩ }
  have forest : H.IsAcyclic := by
    by_contra cyc
    obtain ⟨i,P,hp,hit,edges⟩ := lift_cycle hG H (Function.Embedding.refl _) (fun _ _ h => h.1) cyc
    apply noBan (i+2) P hp hit
    refine Or.inr fun e he => ?_
    obtain ⟨a,b,hab,ha,hb⟩ := edges e he
    change a = e.1.1 at ha
    change b = e.2.1 at hb
    rw [← ha, ← hb]
    exact hab.2
  have dst (s : socket n (d+1)) : net.dst s = (mate (τ n) (φ.permCongr σ) s).1 := by
    rw [rev_eq]
    rfl
  have menu (v : Fin n) (c : Fin k) :
      net.allowed (outTape y) v c ↔ c ∈ Twin.menu (y v) := by
    rw [tape_allowed net rfl, show inTape net (outTape y) = y from paired]
    simp only [Twin.menu, mem_filter, mem_univ, true_and]
  refine no_exposed_of_acyclic forest ?_ ?_
  · intro s hs
    obtain ⟨c,ha,hb⟩ := hs
    refine ⟨(hG.2.2 _ _).mpr ⟨s.2,dst s |>.symm⟩,c,(menu _ _).mp ha,(menu _ _).mp hb⟩
  · rintro ⟨v,a⟩ ⟨w,b⟩ hv hd
    change v = w at hv
    subst w
    rw [dst, dst] at hd
    exact Prod.ext rfl (hG.2.1 v hd)

end Response.Regular.PairingLimit.Planted
