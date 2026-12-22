module

public import EH26.BandSum

/-! A discrete form, with polynomial slack. Group incoming
extensions by the bit length at their target. -/

@[expose] public section
namespace EH26.Band
open Erdos838.Geometry EH25.Geo.Cutting Geo Geo.Thin Splice Alt

variable {xs ys : List Point} {v : Point} {D : Nat}

noncomputable def source (xs : List Point) (d : Dir) (v u : Point) :=
  ends xs d u (val d u v)

noncomputable def height (xs : List Point) (d : Dir) (v u : Point) :=
  heights xs d v (val d u v)

noncomputable def gain (xs : List Point) (d : Dir) (v u : Point) :=
  height xs d v u - heights xs d u (val d u v)

noncomputable def gap (xs : List Point) (u v : Point) :=
  min (gain xs .cup v u) (gain xs .cap v u)

private theorem disjoint (h : Valid xs) (nd : ys.Nodup) (d : Dir) :
    (ys.flatMap (source xs d v)).Nodup := by
  induction ys with
  | nil => simp
  | cons u ys ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨end_nd h _ _ _,ih tail,?_⟩
    rintro _ ha _ hb rfl
    obtain ⟨w,hw,eq⟩ := List.mem_flatMap.mp hb
    obtain ⟨_,_,_,_,e,_⟩ := (end_mem h).mp ha
    obtain ⟨_,_,_,_,f,_⟩ := (end_mem h).mp eq
    exact no ((List.cons.inj (f.symm.trans e)).1 ▸ hw)

private theorem flatLength (ys : List Point) (f : Point → List (List Point)) :
    sum ys (fun y => (f y).length) = (ys.flatMap f).length := by
  induction ys with
  | nil => rfl
  | cons y ys ih => rw [cons,ih,List.flatMap_cons,List.length_append]

theorem bin (h : Valid xs) (nd : ys.Nodup) (mv : v ∈ xs) (d : Dir) (i : Nat)
    (prior : ∀ u ∈ ys, u.x < v.x) (level : ∀ u ∈ ys, height xs d v u = i) :
    sum ys (fun u => (source xs d v u).length) ≤ 2^(i+1) := by
  by_cases ne : ys = []
  · simp [ne,sum]
  obtain ⟨w,hw,mx⟩ := Geo.maximum ys (fun u => val d u v) ne
  let z := (ys.flatMap (source xs d v)).map (v :: ·)
  have nn : z.Nodup := map_nd (fun _ _ e => (List.cons.inj e).2) (disjoint h nd d)
  have sub : z ⊆ ends xs d v (val d w v) := by
    intro l hl
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
    obtain ⟨u,hu,mem⟩ := List.mem_flatMap.mp ha
    obtain ⟨t,n,g,r,e,b⟩ := (end_mem h).mp (both_images h (prior u hu) mv mem).1
    exact (end_mem h).mpr ⟨t,n,g,r,e,fun x hx => Rat.le_trans (b x hx) (mx u hu)⟩
  have le := cover nn sub
  rw [flatLength,← level w hw]
  unfold z at le
  rw [List.length_map] at le
  exact Nat.le_trans le (Nat.le_of_lt Nat.lt_log2_self)

theorem source_pos (h : Valid xs) {u : Point} (hu : u ∈ xs) (d : Dir) :
    0 < (source xs d v u).length := by
  have e : [u] ∈ source xs d v u := by
    apply (end_mem h).mpr
    refine ⟨List.singleton_sublist.mpr (by simpa using hu),by simp,?_,[],rfl,by simp⟩
    intro a ha b hb c hc ab bc
    simp only [List.mem_singleton] at ha hb hc
    grind
  exact List.length_pos_of_mem e

theorem oneMass (h : Valid xs) (sub : ys.Sublist xs) (mv : v ∈ xs) (d : Dir)
    (prior : ∀ u ∈ ys, u.x < v.x) (D : Nat) (bd : (cost xs).log2 ≤ D) :
    sum ys (fun u => 2^(D - gain xs d v u)) ≤ (D+1)*2^(D+1) := by
  apply bucket ys (height xs d v) _ (D+1) _
  · intro u _
    exact Nat.lt_succ_of_le (Nat.le_trans (heights_le h (List.length_pos_of_mem mv) d _ _) bd)
  intro i hi
  let zs := fiber ys (height xs d v) i
  have sz : zs.Sublist ys := List.filter_sublist
  have lv (u) (hu : u ∈ zs) : height xs d v u = i := eq_of_beq (List.mem_filter.mp hu).2
  have b := bin h (h.order.nd.sublist (sz.trans sub)) mv d i
    (fun u hu => prior _ (sz.subset hu)) lv
  have a : sum zs (fun u => 2^(D - gain xs d v u)) ≤
      sum zs (fun u => 2^(D-i) * (source xs d v u).length) := by
    apply sum_le
    intro u hu
    have pos := source_pos (v:=v) h (sub.subset (sz.subset hu)) d
    have c := Nat.mul_le_mul_left (2^(D-i)) (Nat.log2_self_le (Nat.ne_of_gt pos))
    rw [← Nat.pow_add] at c
    apply Nat.le_trans _ c
    apply Nat.pow_le_pow_right (by decide)
    rw [gain,lv u hu]
    change D-(i-(source xs d v u).length.log2) ≤ _
    omega
  rw [sum_mul] at a
  apply Nat.le_trans a
  have t := Nat.mul_le_mul_left (2^(D-i)) b
  rwa [← Nat.pow_add,show D-i+(i+1) = D+1 by omega] at t

theorem mass (h : Valid xs) (sub : ys.Sublist xs) (mv : v ∈ xs)
    (prior : ∀ u ∈ ys, u.x < v.x) (D : Nat) (bd : (cost xs).log2 ≤ D) :
    sum ys (fun u => 2^(D - gap xs u v)) ≤ 4*(D+1)*2^D := by
  have a := oneMass h sub mv .cup prior D bd
  have b := oneMass h sub mv .cap prior D bd
  have w := Nat.add_le_add a b
  rw [← plus,Nat.pow_succ] at w
  apply Nat.le_trans _ (Nat.le_trans w (show _ ≤ 4*(D+1)*2^D by grind))
  apply sum_le
  intro u _
  unfold gap
  rcases Nat.le_total (gain xs .cup v u) (gain xs .cap v u) with l|r
  · rw [Nat.min_eq_left l]; exact Nat.le_add_right ..
  · rw [Nat.min_eq_right r]; exact Nat.le_add_left ..

end EH26.Band
