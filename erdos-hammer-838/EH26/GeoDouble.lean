module

public import EH26.GeoLists

/-!
Join arbitrary finite configurations by a translation. Every slope across
the join is steeper than either internal slope, so a crossing cup ends
with a single point on the right and a crossing cap starts with a single
point on the left.
-/

@[expose] public section
namespace EH26.Geo
open Erdos838.Geometry EH25.Geo.Cutting

variable {xs ys : List Point}

structure Split (xs ys : List Point) : Prop where
  sep : ∀ a ∈ xs, ∀ b ∈ ys, a.x < b.x
  left : ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ ys, slope a b < slope b c
  right : ∀ a ∈ xs, ∀ b ∈ ys, ∀ c ∈ ys, slope b c < slope a b

theorem Split.valid (s : Split xs ys) (l : Valid xs) (r : Valid ys) :
    Valid (xs ++ ys) := by
  refine ⟨List.pairwise_append.mpr ⟨l.order,r.order,s.sep⟩,?_⟩
  intro a ha b hb c hc ab bc
  rcases List.mem_append.mp hb with hb|hb
  · have ax := (List.mem_append.mp ha).resolve_right (fun h =>
      (Rat.not_le.mpr ab) (Rat.le_of_lt (s.sep b hb a h)))
    rcases List.mem_append.mp hc with h|h
    · exact l.general a ax b hb c h ab bc
    · exact Rat.ne_of_lt (s.left a ax b hb c h)
  · have cy := (List.mem_append.mp hc).resolve_left (fun h =>
      (Rat.not_le.mpr bc) (Rat.le_of_lt (s.sep c h b hb)))
    rcases List.mem_append.mp ha with h|h
    · exact Rat.ne_of_gt (s.right a h b hb c cy)
    · exact r.general a h b hb c cy ab bc

def move (u v : Rat) (p : Point) : Point := ⟨p.x + u,p.y + v⟩

theorem moved (u v : Rat) (p q : Point) :
    slope (move u v p) (move u v q) = slope p q := by
  simp only [slope,move]
  congr 1 <;> grind

theorem Valid.move (h : Valid xs) (u v : Rat) : Valid (xs.map (Geo.move u v)) := by
  constructor
  · unfold Ordered
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun {_ _} e => by simp only [Geo.move]; grind) h.order
  · intro a ha b hb c hc ab bc
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    rw [moved,moved]
    simp only [Geo.move] at ab bc
    exact h.general p hp q hq r hr (by grind) (by grind)

theorem count_move (h : Valid xs) (u v : Rat) (d : Dir) :
    count (xs.map (move u v)) d ≤ count xs d := by
  unfold count
  rw [← List.length_map (f:=List.map (move u v)) (as:=chains xs d)]
  apply cover (chains_nd (h.move u v).order d)
  intro l hl
  obtain ⟨sub,ne,hom⟩ := mem_chains.mp hl
  obtain ⟨ys,s,rfl⟩ := List.sublist_map_iff.mp sub
  refine List.mem_map.mpr ⟨ys,mem_chains.mpr ⟨s,by intro e; simp [e] at ne,?_⟩,rfl⟩
  intro a ha b hb c hc ab bc
  have z := hom _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb)
    _ (List.mem_map_of_mem hc) (by simp only [move]; grind) (by simp only [move]; grind)
  rwa [moved,moved] at z

theorem finite_bound {α : Type} (l : List α) (f : α → Rat) :
    ∃ M : Rat, ∀ a ∈ l, f a < M := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x l ih =>
    obtain ⟨M,h⟩ := ih
    refine ⟨(if f x < M then M else f x) + 1,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h'
    · grind
    · have := h a h'
      grind

theorem finite_bound₂ (xs ys : List Point) (f : Point → Point → Rat) :
    ∃ M : Rat, ∀ a ∈ xs, ∀ b ∈ ys, f a b < M := by
  obtain ⟨M,h⟩ := finite_bound (pairs f xs ys) id
  exact ⟨M,fun _ ha _ hb => h _ (mem_pairs f ha hb)⟩

private theorem ratTrans {a b c : Rat} (u : a < b) (v : b < c) : a < c := by grind

theorem steep (xs ys : List Point) : ∃ u v, Split xs (ys.map (move u v)) := by
  obtain ⟨u,hu⟩ := finite_bound₂ xs ys (fun a b => a.x - b.x)
  obtain ⟨m,hm⟩ := finite_bound₂ (xs ++ ys) (xs ++ ys) slope
  obtain ⟨v,hv⟩ := finite_bound₂ xs ys (fun a b => m * (b.x + u - a.x) + a.y - b.y)
  have sep : ∀ a ∈ xs, ∀ b ∈ ys, a.x < (move u v b).x := by
    intro a ha b hb
    have := hu a ha b hb
    simp only [move]
    grind
  have large : ∀ a ∈ xs, ∀ b ∈ ys, m < slope a (move u v b) := by
    intro a ha b hb
    have := sep a ha b hb
    apply (Rat.lt_div_iff (show 0 < (move u v b).x - a.x by grind)).mpr
    have := hv a ha b hb
    simp only [move]
    grind
  refine ⟨u,v,?_,?_,?_⟩
  · intro a ha b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    exact sep a ha p hp
  · intro a ha b hb c hc
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
    exact ratTrans (hm a (List.mem_append_left _ ha) b (List.mem_append_left _ hb))
      (large b hb p hp)
  · intro a ha b hb c hc
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
    rw [moved]
    exact ratTrans (hm p (List.mem_append_right _ hp) q (List.mem_append_right _ hq))
      (large a ha p hp)

/-- Two points suffice for the obstruction since the chain test ranges
over every increasing triple. -/
private theorem one_or_two (h : Ordered xs) (ne : xs ≠ []) :
    (∃ p, xs = [p]) ∨ ∃ a ∈ xs, ∃ b ∈ xs, a.x < b.x := by
  match xs with
  | [] => contradiction
  | [p] => exact .inl ⟨p,rfl⟩
  | a::b::t =>
    exact .inr ⟨a,by simp,b,by simp,(List.pairwise_cons.mp h).1 b List.mem_cons_self⟩

theorem Split.upper (s : Split xs ys) (l : Valid xs) (r : Valid ys) :
    count (xs ++ ys) .cup ≤ count xs .cup + count ys .cup + count xs .cup * ys.length ∧
    count (xs ++ ys) .cap ≤ count xs .cap + count ys .cap + xs.length * count ys .cap := by
  have aux (d : Dir) (cross : List (List Point))
      (ok : ∀ u v, u ∈ chains xs d → v ∈ chains ys d →
        Homogeneous (u ++ v) d → u ++ v ∈ cross) :
      count (xs ++ ys) d ≤ count xs d + count ys d + cross.length := by
    unfold count
    rw [← List.length_append,← List.length_append]
    apply cover (chains_nd (s.valid l r).order _)
    intro w hw
    obtain ⟨sub,ne,t⟩ := mem_chains.mp hw
    obtain ⟨u,v,rfl,su,sv⟩ := List.sublist_append_iff.mp sub
    by_cases eu : u = []
    · subst u
      simp only [List.nil_append] at ne t ⊢
      exact List.mem_append_left _ (List.mem_append_right _ (mem_chains.mpr ⟨sv,ne,t⟩))
    by_cases ev : v = []
    · subst v
      simp only [List.append_nil] at ne t ⊢
      exact List.mem_append_left _ (List.mem_append_left _ (mem_chains.mpr ⟨su,ne,t⟩))
    exact List.mem_append_right _ (ok u v
      (mem_chains.mpr ⟨su,eu,hom_sub t (List.sublist_append_left _ _).subset⟩)
      (mem_chains.mpr ⟨sv,ev,hom_sub t (List.sublist_append_right _ _).subset⟩) t)
  constructor
  · let f := fun (u : List Point) (b : Point) => u ++ [b]
    rw [show count xs .cup * ys.length = (pairs f (chains xs .cup) ys).length from
      (length_pairs _ _ _).symm]
    apply aux
    intro u v hu hv t
    obtain ⟨su,eu,_⟩ := mem_chains.mp hu
    obtain ⟨sv,ev,_⟩ := mem_chains.mp hv
    rcases one_or_two (List.Pairwise.sublist sv r.order) ev with ⟨p,rfl⟩|⟨b,hb,c,hc,bc⟩
    · exact mem_pairs f hu (List.singleton_sublist.mp sv)
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ eu
    have ab := s.sep a (su.subset ha) b (sv.subset hb)
    have turn := t _ (List.mem_append_left _ ha) _ (List.mem_append_right _ hb)
      _ (List.mem_append_right _ hc) ab bc
    exact False.elim ((Rat.not_le.mpr turn) (Rat.le_of_lt
      (s.right _ (su.subset ha) _ (sv.subset hb) _ (sv.subset hc))))
  · let f := fun (a : Point) (v : List Point) => [a] ++ v
    rw [show xs.length * count ys .cap = (pairs f xs (chains ys .cap)).length from
      (length_pairs _ _ _).symm]
    apply aux
    intro u v hu hv t
    obtain ⟨su,eu,_⟩ := mem_chains.mp hu
    obtain ⟨sv,ev,_⟩ := mem_chains.mp hv
    rcases one_or_two (List.Pairwise.sublist su l.order) eu with ⟨p,rfl⟩|⟨a,ha,b,hb,ab⟩
    · exact mem_pairs f (List.singleton_sublist.mp su) hv
    obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ ev
    have bc := s.sep b (su.subset hb) c (sv.subset hc)
    have turn := t _ (List.mem_append_left _ ha) _ (List.mem_append_left _ hb)
      _ (List.mem_append_right _ hc) ab bc
    exact False.elim ((Rat.not_le.mpr turn) (Rat.le_of_lt
      (s.left _ (su.subset ha) _ (su.subset hb) _ (sv.subset hc))))

theorem join (l : Valid xs) (r : Valid ys) :
    ∃ zs, Valid zs ∧ zs.length = xs.length + ys.length ∧
      count zs .cup ≤ count xs .cup + count ys .cup + count xs .cup * ys.length ∧
      count zs .cap ≤ count xs .cap + count ys .cap + xs.length * count ys .cap := by
  obtain ⟨u,v,s⟩ := steep xs ys
  obtain ⟨a,b⟩ := s.upper l (r.move u v)
  rw [List.length_map] at a
  refine ⟨_,s.valid l (r.move u v),by simp,?_,?_⟩
  · have := count_move r u v .cup
    omega
  · have t := count_move r u v .cap
    have := Nat.mul_le_mul_left xs.length t
    omega

theorem double (h : Valid xs) :
    ∃ zs, Valid zs ∧ zs.length = xs.length * 2 ∧
      cost zs ≤ cost xs * (xs.length + 2)^2 := by
  obtain ⟨zs,hz,e,a,b⟩ := join h h
  refine ⟨zs,hz,by omega,?_⟩
  have p : count zs .cup ≤ count xs .cup * (xs.length + 2) := by
    rw [Nat.mul_add,Nat.mul_two]; omega
  have q : count zs .cap ≤ count xs .cap * (xs.length + 2) := by
    rw [Nat.mul_add,Nat.mul_two,Nat.mul_comm (count xs .cap) xs.length]; omega
  have t := Nat.mul_le_mul p q
  rw [Nat.mul_mul_mul_comm] at t
  rw [cost,cost,Nat.pow_two]
  exact t

end EH26.Geo
