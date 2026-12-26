module
public import KSUrectLaw
@[expose] public section
namespace URect
open Finset KS KSWarning KSLocal KSRandom KSScalar KSAttachment U ULocal Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [LinearOrder V]
variable {c z w δ ε : ℝ} {K u t n : ℕ} {E : V → V → Prop}

omit [Fintype V] in
theorem lost {S T D : Finset V} (h : ∀ x ∈ S, x ∉ D → x ∈ T) :
    S.card ≤ T.card + D.card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  by_cases d : x ∈ D
  · exact mem_union_right _ d
  exact mem_union_left _ (h x hx d)

theorem Stats.outside (sym : rev E = E) (a : Stats c δ K u t n E) (ut : u ≤ t)
    (W : Finset V) (small : ((W.card * volume K (radius t) : ℕ) : ℝ) ≤ δ*n) :
    (alpha c - 3*δ)*n ≤ (active (root (2*u+1)) (ext E W) \ W).card ∧
    (beta c - 3*δ)*n ≤ (active (root (2*u+1+1)) (ext E W) \ W).card ∧
    ((transition u t K (ext E W)).card:ℝ) ≤ 4*δ*n := by
  classical
  let X := dirty E K (radius t) ∪ spoiled E K (radius t) W
  have sz : (X.card:ℝ) ≤ 2*δ*n := by
    have h := (card_union_le (dirty E K (radius t)) (spoiled E K (radius t) W)).trans
      (Nat.add_le_add_left (spoiled_le E K (radius t) W) _)
    have b : (X.card:ℝ) ≤ (dirty E K (radius t)).card + ((W.card * volume K (radius t) : ℕ):ℝ) :=
      by exact_mod_cast h
    linarith [a.1]
  have ok (x : V) (hx : x ∉ X) :
      clean K (radius t) (ext E W) x ∧ x ∉ W ∧
      ∀ d ≤ 2*t+1, (root (d+1) E x ↔ root (d+1) (ext E W) x) := by
    obtain ⟨g,f⟩ := not_or.mp (mt mem_union.mpr hx)
    have cl := not_not.mp (mt mem_dirty.mpr g)
    obtain ⟨b,h⟩ := untouched (d := 2*t+2) sym cl f
    exact ⟨clean_mono (fun _ _ e => e.1) cl,b,fun d hd => h d (by omega)⟩
  have bd (d : ℕ) (hd : d ≤ 2*t+1) : ((active (root (d+1)) E).card:ℝ) ≤
      (active (root (d+1)) (ext E W) \ W).card + (X.card:ℝ) := by
    rw [← Nat.cast_add]
    apply Nat.cast_le.mpr
    exact lost (fun x h e => mem_sdiff.mpr ⟨mem_active.mpr
      (((ok x e).2.2 d hd).mp (mem_active.mp h)),(ok x e).2.1⟩)
  obtain ⟨_,l,g,b,w⟩ := a
  refine ⟨by linarith [bd (2*u) (by omega)],by linarith [bd (2*u+1) (by omega)],?_⟩
  let A := active (root (2*u+1+1)) E
  let B := active (root (2*t+1+1)) E
  have sub : B ⊆ A := by
    intro i hi
    apply mem_active.mpr
    rw [root_arrival sym]
    intro arr
    have h := (root_arrival sym).mp (mem_active.mp hi)
    obtain ⟨a,b⟩ := (depth_iff E i (u+1)).mpr arr
    exact h ((depth_iff E i (t+1)).mp ⟨a,by omega⟩)
  have m : (transition u t K (ext E W)).card ≤ (A \ B).card + X.card := by
    apply lost
    intro x hx e
    have q := ok x e
    obtain ⟨f,h⟩ := (mem_filter.mp hx).2.resolve_left (not_not.mpr q.1)
    exact mem_sdiff.mpr ⟨mem_active.mpr ((q.2.2 (2*u+1) (by omega)).mpr f),
      fun hh => h ((q.2.2 (2*t+1) le_rfl).mp (mem_active.mp hh))⟩
  have p : ((transition u t K (ext E W)).card:ℝ) + B.card ≤ A.card + (X.card:ℝ) := by
    have := card_sdiff_add_card_eq_card sub
    exact_mod_cast (show (transition u t K (ext E W)).card + B.card ≤ A.card + X.card by omega)
  unfold A B at p
  linarith

def Regular (δ : ℝ) (u t K : ℕ) (_n : ℕ) (W : Finset V) (E : V → V → Prop) :=
  let N := (W.card:ℝ)
  let M := (errors E W K u t).card
  ((inside W E).card:ℝ) ≤ (1+δ)*N ∧ (M:ℝ) ≤ δ*N

theorem errors_rare (hc : 0 < c) (hd : 0 < δ) :
    ∃ ζ > (0:ℝ), ∀ K u t : ℕ, ∃ ε > (0:ℝ), ∀ κ > (0:ℝ), ∃ ρ > (0:ℝ),
    ∀ z > (0:ℝ), Usually c z (fun n s =>
      ∀ W : Finset (Fin n), κ*n ≤ W.card → (W.card:ℝ) ≤ ε*n →
      (1-ρ)*W.card ≤ ((inside W (U.net s)).card:ℝ) →
      ((transition u t K (ext (U.net s) W)).card:ℝ) ≤ ζ*n →
      Regular δ u t K n W (U.net s)) := by
  obtain ⟨ζ,hζ,η,hη,f⟩ := dense hc hd
  refine ⟨ζ,hζ,?_⟩
  intro K u t
  obtain ⟨ε,hε,h⟩ := f (volume K (radius t))
  refine ⟨ε,hε,?_⟩
  intro κ hκ
  obtain ⟨ρ,hρ,b⟩ := h κ hκ
  refine ⟨ρ,hρ,?_⟩
  intro z hz
  let P := fun (n : ℕ) (W : Finset (Fin n)) (s : Board n) =>
    (1-ρ)*W.card ≤ ((inside W (U.net s)).card:ℝ) ∧
    ((transition u t K (ext (U.net s) W)).card:ℝ) ≤ ζ*n ∧
    ¬ Regular δ u t K n W (U.net s)
  have l := b P (Eventually.of_forall (by
    intro n W _ _ s hs
    refine ⟨hs.1,fun _ => ⟨_,hs.2.1,proximity W W (ext (U.net s) W) K (radius t),
      proximity_le _ _ _ _ _,?_,?_⟩⟩
    · intro x y
      rw [mem_prox,mem_prox]
      exact ⟨fun h => near_symm h,fun h => near_symm h⟩
    intro r hr tame' same
    have eq : ext (U.net r) W = ext (U.net s) W := same
    have g : δ*W.card ≤ ((errors (U.net r) W K u t).card:ℝ) :=
      le_of_not_ge (fun q => hr.2.2 ⟨tame'.1,q⟩)
    rw [errors,eq] at g
    exact g))
  refine Usually.imp hc.le (Usually.not_event l hz) ?_
  intro n _ s h W a d i m
  exact Classical.byContradiction fun r => h ⟨W,a,d,i,m,r⟩

end
end URect
