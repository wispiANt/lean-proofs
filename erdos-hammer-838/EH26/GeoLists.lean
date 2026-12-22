module

public import EH26.GeoCount

@[expose] public section
namespace EH26.Geo
open Erdos838.Geometry EH25.Geo.Cutting

variable {α β : Type} {xs ys : List α}

theorem mem_subsets : ys ∈ subsets xs ↔ ys.Sublist xs := by
  induction xs generalizing ys with
  | nil => simp [subsets]
  | cons x xs ih =>
    simp only [subsets,List.mem_append,List.mem_map,List.sublist_cons_iff,ih]
    grind

theorem map_nd {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    (h : xs.Nodup) : (xs.map f).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  exact h.imp (fun {x y} ne eq => ne (hinj x y eq))

theorem subsets_nd (h : xs.Nodup) : (subsets xs).Nodup := by
  induction xs with
  | nil => simp [subsets]
  | cons x xs ih =>
    obtain ⟨nx,hx⟩ := List.nodup_cons.mp h
    simp only [subsets,List.nodup_append]
    refine ⟨ih hx,map_nd (fun _ _ e => (List.cons.inj e).2) (ih hx),?_⟩
    intro a ha b hb eq
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hb
    subst a
    exact nx ((mem_subsets.mp ha).subset List.mem_cons_self)

/-- Covering a duplicate-free family, with arbitrary repetitions in the cover. -/
theorem cover (nd : xs.Nodup) (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,nd⟩ := List.nodup_cons.mp nd
    have m := sub (a:=x) List.mem_cons_self
    have w := ih (ys:=ys.erase x) nd (by
      intro y hy
      have ne : y ≠ x := fun e => hx (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hy)))
    rw [List.length_erase_of_mem m] at w
    have := List.length_pos_of_mem m
    simp only [List.length_cons]
    omega

/-- List of all combinations of two choices. -/
def pairs {γ : Type} (f : α → β → γ) (as : List α) (bs : List β) :=
  as.flatMap (fun a => bs.map (f a))

theorem length_pairs {γ : Type} (f : α → β → γ) (as : List α) (bs : List β) :
    (pairs f as bs).length = as.length * bs.length := by
  induction as with
  | nil => simp [pairs]
  | cons a as ih =>
    unfold pairs at *
    simp [ih,Nat.succ_mul,Nat.add_comm]

theorem mem_pairs {γ : Type} (f : α → β → γ) {as : List α} {bs : List β} {a b}
    (ha : a ∈ as) (hb : b ∈ bs) : f a b ∈ pairs f as bs :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

variable {ps qs : List Point} {d : Dir}

theorem Ordered.nd (h : Ordered ps) : ps.Nodup :=
  List.Pairwise.imp (fun {_ _} lt eq => (Rat.ne_of_lt lt) (congrArg Point.x eq)) h

theorem Valid.sub (h : Valid ps) (s : qs.Sublist ps) : Valid qs :=
  ⟨List.Pairwise.sublist s h.order,fun a ha b hb c hc =>
    h.general a (s.subset ha) b (s.subset hb) c (s.subset hc)⟩

theorem hom_sub (h : Homogeneous ps d) (s : qs ⊆ ps) : Homogeneous qs d :=
  fun a ha b hb c hc => h a (s ha) b (s hb) c (s hc)

theorem mem_chains : qs ∈ chains ps d ↔ qs.Sublist ps ∧ qs ≠ [] ∧ Homogeneous qs d := by
  simp [chains,mem_subsets]

theorem chains_nd (h : Ordered ps) (d : Dir) : (chains ps d).Nodup :=
  List.Pairwise.sublist List.filter_sublist (subsets_nd h.nd)

theorem count_mono (h : Ordered ps) (s : qs.Sublist ps) (d : Dir) :
    count qs d ≤ count ps d := by
  apply cover (chains_nd (List.Pairwise.sublist s h) d)
  intro l hl
  obtain ⟨u,t⟩ := mem_chains.mp hl
  exact mem_chains.mpr ⟨u.trans s,t⟩

theorem cost_mono (h : Ordered ps) (s : qs.Sublist ps) : cost qs ≤ cost ps :=
  Nat.mul_le_mul (count_mono h s _) (count_mono h s _)

theorem count_lower (h : Ordered ps) (d : Dir) : ps.length ≤ count ps d := by
  have nd := map_nd (f:=fun x => [x]) (by simp) h.nd
  rw [← List.length_map (f:=fun x => [x])]
  apply cover nd
  intro l hl
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
  exact mem_chains.mpr ⟨List.singleton_sublist.mpr hx,by simp,by simp [Homogeneous]⟩

theorem cost_lower (h : Ordered ps) : ps.length^2 ≤ cost ps := by
  rw [Nat.pow_two]
  exact Nat.mul_le_mul (count_lower h _) (count_lower h _)

theorem count_single (p : Point) (d : Dir) : count [p] d = 1 := by
  have s : Homogeneous [p] d := by simp [Homogeneous]
  simp [count,chains,subsets,s]

end EH26.Geo
