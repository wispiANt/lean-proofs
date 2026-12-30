module

public import Spanning.Five
public import Spanning.CutScore
public import Spanning.SixEscape
public import Spanning.SixSum

@[expose] public section
namespace Spanning
open Classical
variable {n : Nat} {T D : Digraph n} {s : List (Fin n)} {X : Fin n → Prop}

/-- Split by whether a source vertex wins twice. In either case a tight
pair with at most four wins would already allow repair. -/
theorem exclude_six_cut (hn : 16 ≤ n) (h : Strong D 11) (opt : OptimalAt 6 T D)
    (deg : ∀ v, 6 ≤ indeg T v) (ns : s.Nodup) (hs : s.length < 6)
    (cut : Sep T s X) (left : ∃ v, v ∉ s ∧ X v)
    (right : ∀ L : List (Fin n), L.length < 6 → ∃ v, v ∉ s ∧ ¬ X v ∧ v ∉ L)
    (minimal : MinimalSide T s X) : False := by
  have wins := minimal.win opt.1.1 deg hs ns cut
  obtain ⟨F,nf,len,mem⟩ := large_heads (k := 6) h hs left right
  have cap (y) (hy : y ∈ F) (x) (xs : x ∉ s) (ax : X x) (yx : D y x) :
      (winsIn T s X x).length + (lossesIn T s X y).length ≤ 4 ∨
      (lossesIn T s X y).length = 0 := by
    obtain ⟨ys,ny,_⟩ := (mem y).mp hy
    have limit := cut_score opt.1 cut xs ax ys ny yx [] (by simp) (by simp)
    rw [List.length_nil] at limit
    apply Classical.byContradiction
    intro fail
    exact tight_repair opt deg ns hs cut wins nf len mem hy xs ax yx (by omega)
      (by omega) (minimal x xs ax)
  by_cases big : ∃ x, x ∉ s ∧ X x ∧ 2 ≤ (winsIn T s X x).length
  · exact six_sum h opt.1.1 hs wins big nf len mem cap
  have tri (x) (xs : x ∉ s) (ax : X x) : (winsIn T s X x).length = 1 := by
    obtain ⟨a,ha⟩ := wins x xs ax
    have pos := List.length_pos_of_mem (win_mem.mpr ha)
    have low : ¬ 2 ≤ (winsIn T s X x).length := fun e => big ⟨x,xs,ax,e⟩
    omega
  apply six_escape hn h opt.1 hs cut left tri nf len mem
  intro y hy
  obtain ⟨_,_,x,xs,ax,yx⟩ := (mem y).mp hy
  have := cap y hy x xs ax yx
  rw [tri x xs ax] at this
  omega

theorem optimal_six (hn : 16 ≤ n) (d : Semicomplete D)
    (h : Strong D 11) (opt : OptimalAt 6 T D) : Strong T 6 := by
  have deg := minimum_semidegree (k := 6) (by decide) (by omega) d h opt.1
  apply strong_of_exclusion (by omega) (by omega) h opt deg
  intro U H r A str best low nd sz _ sep live large
  obtain ⟨q,B,nq,sq,c,l,r',minimal⟩ := minimal_side nd sz sep live large
  exact exclude_six_cut hn str best low nq sq c l r' minimal

theorem bangJensenJordan_six (hn : 13 ≤ n) (d : Semicomplete D) (h : Strong D 11) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T 6 := by
  by_cases small : n ≤ 15
  · exact three_orders (k := 6) (by decide) hn small d h
  obtain ⟨T,opt⟩ := exists_optimal_at 6 d
  exact ⟨T,opt.1.1,opt.1.2.1,optimal_six (by omega) d h opt⟩

end Spanning
