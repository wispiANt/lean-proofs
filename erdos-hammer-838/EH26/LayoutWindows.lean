module

public import EH26.LayoutChains

/-! Longest weighted predecessor chains place feasible real intervals. -/

@[expose] public section
noncomputable section
namespace EH26.Slack.Construction
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open R (rat)
open scoped Classical

variable {xs ys : List Point} {r : Point → Point → Prop}

theorem sappend {X : Type} (l : List X) (x : X) (w : X → R) :
    sumR (l ++ [x]) w = sumR l w + w x := by
  induction l with
  | nil => simp only [List.nil_append,scons,snil]; grind
  | cons a l ih => rw [List.cons_append,scons,scons,ih]; grind

theorem peak {X : Type} (l : List X) (f : X → R) (ne : l ≠ []) :
    ∃ x ∈ l, ∀ y ∈ l, f y ≤ f x := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    by_cases e : t = []
    · subst t
      exact ⟨a,by simp,by intros; grind⟩
    obtain ⟨x,hx,g⟩ := ih e
    by_cases le : f a ≤ f x
    · refine ⟨x,by simp [hx],?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|u
      · exact le
      exact g _ u
    · refine ⟨a,List.mem_cons_self,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|u
      · grind
      have := g y u
      grind

theorem place (o : ChainOrder xs r) (w : Point → R) (pos : ∀ x ∈ xs, 0 < w x)
    (ok : ∀ ys : List Point, ys ⊆ xs → ys.Pairwise r → sumR ys w ≤ 1) :
    ∃ W : Windows xs r, ∀ x, W.h x = W.l x + w x := by
  let pred := fun x => (ChainOrder.all xs r).filter
    (fun ys => decide (∀ y ∈ ys, r y x))
  have mem (x) (zs : List Point) :
      zs ∈ pred x ↔ (zs.Sublist xs ∧ zs.Pairwise r) ∧ ∀ y ∈ zs, r y x := by
    simp only [pred,List.mem_filter,ChainOrder.listed,decide_eq_true_eq]
  have ex (x : Point) : ∃ ys ∈ pred x, ∀ zs ∈ pred x, sumR zs w ≤ sumR ys w := by
    apply peak _ (fun ys => sumR ys w)
    exact List.ne_nil_of_mem ((mem x []).mpr ⟨⟨List.nil_sublist _,by simp⟩,by simp⟩)
  let best := fun x => (ex x).choose
  have spec (x) : ((best x).Sublist xs ∧ (best x).Pairwise r) ∧ ∀ y ∈ best x, r y x :=
    (mem x _).mp (ex x).choose_spec.1
  have bound (x) (ys) (h : ys ∈ pred x) : sumR ys w ≤ sumR (best x) w :=
    (ex x).choose_spec.2 ys h
  have extra (x) (hx : x ∈ xs) :
      (best x ++ [x]).Sublist xs ∧ (best x ++ [x]).Pairwise r := by
    obtain ⟨⟨sub,ord⟩,lt⟩ := spec x
    have chain : (best x ++ [x]).Pairwise r := List.pairwise_append.mpr
      ⟨ord,by simp,fun y hy z hz => by rw [List.mem_singleton.mp hz]; exact lt y hy⟩
    refine ⟨o.sublist ?_ chain,chain⟩
    intro y hy
    rcases List.mem_append.mp hy with m|m
    · exact sub.subset m
    rwa [List.mem_singleton.mp m]
  refine ⟨⟨fun x => sumR (best x) w,fun x => sumR (best x) w + w x,?_,?_,?_,?_,?_⟩,
    fun _ => rfl⟩
  · intro x hx
    have := pos x hx
    grind
  · intro x _
    apply snn
    intro y hy
    have := pos y ((spec x).1.1.subset hy)
    grind
  · intro x hx
    rw [← sappend]
    exact ok _ (extra _ hx).1.subset (extra _ hx).2
  · intro x hx y hy xy
    have sub := (extra x hx).1.subset
    rw [← sappend]
    apply bound
    refine (mem _ _).mpr ⟨extra _ hx,?_⟩
    intro z hz
    rcases List.mem_append.mp hz with m|m
    · exact o.trans z (sub hz) x hx y hy ((spec x).2 z m) xy
    rwa [List.mem_singleton.mp m]
  · intro x _ y _ e
    have a := bound y (best x) ((mem _ _).mpr ⟨(spec x).1,fun z hz =>
      (e z ((spec x).1.1.subset hz)).mp ((spec x).2 z hz)⟩)
    have b := bound x (best y) ((mem _ _).mpr ⟨(spec y).1,fun z hz =>
      (e z ((spec y).1.1.subset hz)).mpr ((spec y).2 z hz)⟩)
    grind

theorem end_bound (W : Windows xs r) (w : Point → R)
    (width : ∀ x ∈ xs, W.h x = W.l x + w x)
    (s : ys ⊆ xs) (o : ys.Pairwise r) (z : R) (u : z ≤ 1)
    (l : ∀ x ∈ ys, z ≤ W.l x) :
    z + sumR ys w ≤ 1 ∧ (z + sumR ys w = 1 → Tiles W.l W.h ys z 1) := by
  induction ys generalizing z with
  | nil => rw [snil,Tiles]; grind
  | cons x ys ih =>
    have hx := s (a:=x) List.mem_cons_self
    have sy : ys ⊆ xs := fun _ h => s (List.mem_cons_of_mem _ h)
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp o
    obtain ⟨a,b⟩ := ih sy tail _ (W.upper x hx)
      (fun y hy => W.apart _ hx _ (sy hy) (first _ hy))
    have := width x hx
    have := l x List.mem_cons_self
    rw [scons,Tiles]
    exact ⟨by grind,fun _ => ⟨by grind,b (by grind)⟩⟩

end EH26.Slack.Construction
