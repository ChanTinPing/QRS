module

public import BookPrivateCavityWalkPatterns
@[expose] public section

namespace JSP960.BookPrivateCavity
open SimpleGraph SimpleGraph.Walk
open scoped BigOperators

variable {W : Type*} [Fintype W] [DecidableEq W]
variable {adj : W → W → Prop} [DecidableRel adj]

abbrev SimpleCycleTuple (adj : W → W → Prop) [DecidableRel adj] (r : ℕ) :=
    {f : CycleTuple adj r // Function.Injective f.1}

theorem pattern_tree_bound {r : ℕ} {p : Pattern r} {Δ : ℕ}
    (hSym : Std.Symm adj) (hΔ : 1 ≤ Δ)
    (hD : ∀ w : W, Fintype.card {z // adj w z} ≤ Δ)
    (active : Finset W) (hAct : ∀ x y, adj x y → x ∈ active)
    (hl : ∀ i, p i ≠ p (rimNext i)) (hA : (patternGraph p hl).IsAcyclic) :
    Fintype.card (PatternClass adj p) ≤ active.card * Δ^((r+3)/2) := by
  classical
  let G := patternGraph p hl
  obtain ⟨z,w,hw,hv,he⟩ := patternWalk p hl
  have hCon : G.Connected := by
    let : Nonempty (PatternVertex p) := ⟨z⟩
    exact ⟨fun x y => ((w.takeUntil x (hv x)).reverse.append (w.takeUntil y (hv y))).reachable⟩
  have hsize := acyclic_support_size hA w hv (fun e hm => he e (mem_edgeFinset.mp hm))
  let a := patternVertex p 0
  let S : Finset (PatternVertex p) := {a}
  let A : Finset (S → W) := active.image (fun x _ => x)
  have hn : S.Nonempty := by simp [S]
  have hc : S.card = 1 := Finset.card_singleton _
  have ha : A.card ≤ active.card := Finset.card_image_le
  let enc (c : PatternClass adj p) : anchorMaps G adj S A := by
    refine ⟨patternLabel c,fun _ _ h => patternLabel_adj hSym c h,?_⟩
    apply Finset.mem_image.mpr
    refine ⟨c.1.1 0,hAct _ _ (c.1.2 0),?_⟩
    funext x
    have he : x.1 = a := Finset.mem_singleton.mp x.2
    change c.1.1 0 = patternLabel c x.1
    rw [he]
    exact (patternLabel_vertex c 0).symm
  have hinj : Function.Injective enc := fun _ _ hh => patternLabel_unique (congrArg Subtype.val hh)
  refine (Fintype.card_le_of_injective enc hinj).trans ((connected_anchored_card hCon hD S hn A).trans ?_)
  rw [hc]
  exact Nat.mul_le_mul ha (Nat.pow_le_pow_right hΔ (by omega))

theorem pattern_cycle_bound {r : ℕ} {p : Pattern r} {Δ : ℕ}
    (hSym : Std.Symm adj)
    (hD : ∀ w : W, Fintype.card {z // adj w z} ≤ Δ)
    (hl : ∀ i, p i ≠ p (rimNext i)) (hA : ¬ (patternGraph p hl).IsAcyclic) :
    ∃ b : ℕ, b+3 ≤ Fintype.card (PatternVertex p) ∧
      Fintype.card (PatternClass adj p) ≤
        Fintype.card (SimpleCycleTuple adj b) * Δ^(Fintype.card (PatternVertex p)-(b+3)) := by
  classical
  let G := patternGraph p hl
  obtain ⟨z,w,_,hv,_⟩ := patternWalk p hl
  have hCon : G.Connected := by
    let : Nonempty (PatternVertex p) := ⟨z⟩
    exact ⟨fun x y => ((w.takeUntil x (hv x)).reverse.append (w.takeUntil y (hv y))).reachable⟩
  obtain ⟨u,q,hq⟩ : ∃ (u : PatternVertex p) (q : G.Walk u u), q.IsCycle := by
    simpa [SimpleGraph.IsAcyclic,not_forall] using hA
  obtain ⟨b,v,_,hadj⟩ := cycle_anchors hq
  refine ⟨b,by simpa using Fintype.card_le_of_injective v v.injective,?_⟩
  let S : Finset (PatternVertex p) := Finset.univ.map v
  let ord (i : Fin (b+3)) : S := ⟨v i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have hSurj : Function.Surjective ord := by
    intro s
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp s.2
    exact ⟨i,Subtype.ext hi⟩
  have hn : S.Nonempty := ⟨_,(ord 0).2⟩
  have hc : S.card = b+3 := by simp [S]
  let A : Finset (S → W) := Finset.univ.image
    (fun c : SimpleCycleTuple adj b => fun t => c.1.1 (Function.invFun ord t))
  have ha : A.card ≤ Fintype.card (SimpleCycleTuple adj b) :=
    Finset.card_image_le.trans_eq Finset.card_univ
  let enc (c : PatternClass adj p) : anchorMaps G adj S A := by
    refine ⟨patternLabel c,fun _ _ h => patternLabel_adj hSym c h,?_⟩
    let q : SimpleCycleTuple adj b :=
      ⟨⟨fun i => patternLabel c (v i), fun i => patternLabel_adj hSym c (hadj i)⟩,
        (patternLabel_injective c).comp v.injective⟩
    apply Finset.mem_image.mpr
    refine ⟨q,Finset.mem_univ _,?_⟩
    funext t
    change patternLabel c (v (Function.invFun ord t)) = patternLabel c t.1
    apply congrArg (patternLabel c)
    exact congrArg Subtype.val (Function.invFun_eq (hSurj t))
  have hinj : Function.Injective enc := fun _ _ hh => patternLabel_unique (congrArg Subtype.val hh)
  refine (Fintype.card_le_of_injective enc hinj).trans ((connected_anchored_card hCon hD S hn A).trans ?_)
  rw [hc]
  exact Nat.mul_le_mul_right _ ha

theorem pattern_degenerate_count {r : ℕ} {Δ : ℕ} {D C : ℝ}
    (hSym : Std.Symm adj) (hLoop : Std.Irrefl adj) (hΔpos : 1 ≤ Δ) (hDpos : 1 ≤ D)
    (hΔ : (Δ:ℝ) ≤ 2*D)
    (hDegree : ∀ w : W, Fintype.card {z // adj w z} ≤ Δ)
    (active : Finset W) (hAct : ∀ x y, adj x y → x ∈ active)
    (hC : 0 ≤ C)
    (hCycle : ∀ b : ℕ, b+3 < r+3 →
      (Fintype.card (SimpleCycleTuple adj b):ℝ) ≤ C * D^(b+3)) :
    (Fintype.card {f : CycleTuple adj r // ¬ Function.Injective f.1} : ℝ) ≤
      ((r+3):ℝ)^(r+3) * ((active.card:ℝ)*(2*D)^((r+3)/2) + C*2^(r+3)*D^(r+2)) := by
  classical
  let T (p : Pattern r) := {f : PatternClass adj p // ¬Function.Injective p}
  let enc (f : {f : CycleTuple adj r // ¬Function.Injective f.1}) : Σ p : Pattern r, T p :=
    ⟨canonicalPattern f.1.1,⟨⟨f.1,canonicalPattern_eq f.1.1⟩,fun h => f.2
      (fun i j h' => h ((canonicalPattern_eq f.1.1 i j).mp h'))⟩⟩
  have hinj : Function.Injective enc := fun _ _ h => Subtype.ext
    (congrArg (fun z : Σ p : Pattern r, T p => z.2.1.1) h)
  let bound := (active.card:ℝ)*(2*D)^((r+3)/2) + C*2^(r+3)*D^(r+2)
  have hb0 : 0 ≤ bound := by dsimp [bound]; positivity
  have localB (p : Pattern r) : (Fintype.card (T p):ℝ) ≤ bound := by
    by_cases he : Nonempty (T p)
    · rcases he with ⟨f⟩
      have hl := pattern_has_no_loop hLoop f.1
      have hinj' : Function.Injective (Subtype.val : T p → PatternClass adj p) :=
        Subtype.val_injective
      have hn := Fintype.card_le_of_injective _ hinj'
      have hc0 : (Fintype.card (T p):ℝ) ≤ (Fintype.card (PatternClass adj p):ℝ) := by
        exact_mod_cast hn
      by_cases hA : (patternGraph p hl).IsAcyclic
      · have hh := pattern_tree_bound hSym hΔpos hDegree active hAct hl hA
        have hh' : (Fintype.card (PatternClass adj p):ℝ) ≤ (active.card:ℝ)*(Δ:ℝ)^((r+3)/2) := by
          exact_mod_cast hh
        have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hΔ ((r+3)/2))
          (show (0:ℝ) ≤ active.card by positivity)
        exact hc0.trans (hh'.trans (h.trans (le_add_of_nonneg_right (by positivity))))
      · obtain ⟨b,hb,hh⟩ := pattern_cycle_bound hSym hDegree hl hA
        let n := Fintype.card (PatternVertex p) - (b+3)
        have hcard : Fintype.card (PatternVertex p) < r+3 := by
          have hN : ¬Function.Injective (patternVertex p) :=
            fun hinj => f.2 (fun i j h => hinj (Subtype.ext h))
          simpa using Fintype.card_lt_of_surjective_not_injective
            (patternVertex p) (patternVertex_surjective p) hN
        have hbn : b+3+n < r+3 := by dsimp [n]; omega
        have hh' : (Fintype.card (PatternClass adj p):ℝ) ≤
            (Fintype.card (SimpleCycleTuple adj b):ℝ)*(Δ:ℝ)^n := by exact_mod_cast hh
        have hlast : C*2^(r+3)*D^(r+2) ≤ bound :=
          le_add_of_nonneg_left (by positivity)
        refine hc0.trans (hh'.trans ((?_ : _ ≤ C*2^(r+3)*D^(r+2)).trans hlast))
        calc
          _ ≤ (C*D^(b+3))*(2*D)^n := by
            exact mul_le_mul (hCycle b (by omega))
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hΔ _) (by positivity) (by positivity)
          _ = C*2^n*D^(b+3+n) := by rw [mul_pow,pow_add]; ring
          _ ≤ C*2^(r+3)*D^(r+2) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hC
            · exact pow_le_pow_right₀ hDpos (by omega)
            · positivity
            · positivity
    · let : IsEmpty (T p) := not_nonempty_iff.mp he
      simpa using hb0
  have hc := Fintype.card_le_of_injective enc hinj
  have hok : (Fintype.card {f : CycleTuple adj r // ¬ Function.Injective f.1}:ℝ) ≤
      (Fintype.card (Σ p : Pattern r, T p):ℝ) := by exact_mod_cast hc
  refine hok.trans ?_
  rw [Fintype.card_sigma,Nat.cast_sum]
  calc
    _ ≤ ∑ _p : Pattern r, bound := Finset.sum_le_sum (fun p _ => localB p)
    _ = _ := by
      simp [bound, nsmul_eq_mul]
      ring

end JSP960.BookPrivateCavity

