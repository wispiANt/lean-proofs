module

public import EH26.AltFinite
public import EH26.Profiles

/-! Eligible chains in the two directions. Chain lists are reversed, so the
last vertex of the chain is the head of the list. -/

@[expose] public section
namespace EH26.Splice
open Erdos838.Geometry EH25.Geo.Cutting EH26.Geo EH26.Alt

def EndAt (d : Dir) (u : Point) (t : Rat) (l : List Point) :=
  ∃ tail, l = u :: tail ∧ ∀ a ∈ tail, val d a u ≤ t

open Classical in
noncomputable def ends (xs : List Point) (d : Dir) (u : Point) (t : Rat) :=
  ((chains xs d).map List.reverse).filter (fun l => decide (EndAt d u t l))

noncomputable def heights (xs : List Point) (d : Dir) : Ranks :=
  fun u t => (ends xs d u t).length.log2

variable {xs : List Point} {d : Dir} {u v : Point} {t : Rat} {l : List Point}
theorem end_mem (vld : Valid xs) :
    l ∈ ends xs d u t ↔ l.Sublist xs.reverse ∧ l ≠ [] ∧ Homogeneous l d ∧ EndAt d u t l := by
  classical
  have a : Complete xs d (chains xs d) := ⟨chains_nd vld.order _,fun _ => mem_chains⟩
  unfold ends
  rw [List.mem_filter,decide_eq_true_eq,a.reverse.mem]
  grind

theorem end_nd (v : Valid xs) (d : Dir) (p : Point) (t : Rat) :
    (ends xs d p t).Nodup := by
  have a : Complete xs d (chains xs d) := ⟨chains_nd v.order _,fun _ => mem_chains⟩
  exact a.reverse.nd.filter _

theorem heights_mono (h : Valid xs) (d : Dir) : Mono (heights xs d) := by
  intro p s t le
  apply log_mono
  apply cover (end_nd h _ _ _)
  intro l hl
  obtain ⟨a,b,c,w,e,r⟩ := (end_mem h).mp hl
  exact (end_mem h).mpr ⟨a,b,c,w,e,fun x hx => Rat.le_trans (r _ hx) le⟩

theorem heights_le (h : Valid xs) (p : 0 < xs.length) (d : Dir) :
    Bounded (heights xs d) (cost xs).log2 := by
  intro u t
  apply log_mono
  have l : (ends xs d u t).length ≤ Geo.count xs d := by
    unfold ends Geo.count
    exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq (List.length_map ..))
  have a := count_lower h.order .cup
  have b := count_lower h.order .cap
  unfold cost
  cases d
  · exact Nat.le_trans l (Nat.le_mul_of_pos_right _ (by omega))
  · exact Nat.le_trans l (Nat.le_mul_of_pos_left _ (by omega))

theorem both_images (h : Valid xs) (uv : u.x < v.x) (mv : v ∈ xs)
    (w : l ∈ ends xs d u (val d u v)) :
    v::l ∈ ends xs d v (val d u v) ∧ v::l.tail ∈ ends xs d v (val d u v) := by
  obtain ⟨sub,_,hom,z,rfl,e⟩ := (end_mem h).mp w
  have dec : Decreasing xs.reverse := List.pairwise_reverse.mpr h.order
  have dec' := dec.sub sub
  have s : (v::u::z).Sublist xs.reverse := by
    apply prepend_sub dec sub (by simpa using mv)
    intro a ha
    rcases List.mem_cons.mp ha with rfl|hz
    · exact uv
    have := dec'.before a hz
    grind
  have b (a) (ha : a ∈ z) : val d a u < val d u v := by
    have au := dec'.before a ha
    have hm (p) (hp : p ∈ u::z) : p ∈ xs := by simpa using sub.subset hp
    have ne := h.general a (hm a (by simp [ha])) u (hm u (by simp)) v mv au uv
    have k := e a ha
    cases d <;> simp only [val] at * <;> grind
  have H := extend_hom (dec.sub s) hom (by intro a l hl; exact b a (by simp [hl]))
  have c (a) (ha : a ∈ z) : val d a v ≤ val d u v :=
    Rat.le_of_lt (between (dec'.before a ha) uv (b a ha)).2
  refine ⟨(end_mem h).mpr ⟨s,by simp,H,u::z,rfl,?_⟩,
    (end_mem h).mpr ⟨?_,by simp,?_,z,rfl,c⟩⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|hh
    · exact Rat.le_refl
    exact c a hh
  · exact (List.Sublist.cons_cons v (List.Sublist.cons u (List.Sublist.refl z))).trans s
  · exact hom_sub H (by intro a ha; simp at ha ⊢; grind)

theorem double_ends (h : Valid xs) (uv : u.x < v.x) (mv : v ∈ xs) (d : Dir) :
    (ends xs d u (val d u v)).length*2 ≤ (ends xs d v (val d u v)).length := by
  let L := ends xs d u (val d u v)
  let A := L.map (fun l => v::l)
  let B := L.map (fun l => v::l.tail)
  have re (l) (hl : l ∈ L) : l = u::l.tail := by
    obtain ⟨_,_,_,z,rfl,_⟩ := (end_mem h).mp hl
    rfl
  have nd : (A++B).Nodup := by
    refine List.nodup_append.mpr ⟨map_nd (fun x y e => (List.cons.inj e).2)
      (end_nd h _ _ _),?_,?_⟩
    · have aux (l : List (List Point)) (nd : l.Nodup) (sub : l ⊆ L) :
          (l.map (fun y => v::y.tail)).Nodup := by
        induction l with
        | nil => simp
        | cons a l ih =>
          obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
          rw [List.map_cons,List.nodup_cons]
          refine ⟨?_,ih nd (fun x hx => sub (by simp [hx]))⟩
          intro w
          obtain ⟨x,hx,e⟩ := List.mem_map.mp w
          have t := re a (sub (by simp))
          have s := re x (sub (by simp [hx]))
          have eq := (List.cons.inj e).2
          exact no ((show x = a from s.trans ((congrArg (u :: ·) eq).trans t.symm)) ▸ hx)
      exact aux L (end_nd h _ _ _) (fun _ hx => hx)
    · intro a ha b hb eq
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
      have nd := Decreasing.nd (Decreasing.sub (List.pairwise_reverse.mpr h.order) ((end_mem h).mp hr).1)
      have mem : u ∈ r.tail := (List.cons.inj eq).2 ▸
        (show u ∈ l by rw [re l hl]; simp)
      obtain ⟨_,_,_,z,rfl,_⟩ := (end_mem h).mp hr
      exact (List.nodup_cons.mp nd).1 mem
  have sub : A++B ⊆ ends xs d v (val d u v) := by
    intro a ha
    rcases List.mem_append.mp ha with hx|hx
    · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx
      exact (both_images h uv mv hl).1
    · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx
      exact (both_images h uv mv hl).2
  simpa [A,B,L,Nat.mul_two] using cover nd sub

theorem rise (h : Valid xs) (mu : u ∈ xs) (mv : v ∈ xs) (uv : u.x < v.x) (d : Dir) :
    heights xs d u (val d u v) < heights xs d v (val d u v) := by
  have e : [u] ∈ ends xs d u (val d u v) := by
    apply (end_mem h).mpr
    refine ⟨List.singleton_sublist.mpr (by simpa using mu),by simp,?_,[],rfl,by simp⟩
    intro a ha b hb c hc ab bc
    simp only [List.mem_singleton] at ha hb hc
    grind
  have p := List.length_pos_of_mem e
  have w := double_ends h uv mv d
  have b := Nat.le_trans (Nat.mul_le_mul_right 2 (Nat.log2_self_le (Nat.ne_of_gt p))) w
  rw [← Nat.pow_succ] at b
  exact log_large b

end EH26.Splice
