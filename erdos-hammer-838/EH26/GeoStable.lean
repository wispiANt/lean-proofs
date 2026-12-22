module

public import EH26.GeoCauchy

/-! Every sufficiently late sample realizes the same finite order type. -/

@[expose] public section
namespace EH26.Geo.RealPlane
open Erdos838.Geometry Erdos838.Extraction.Plane

variable {xs ys : List Pt} {a b c : Pt} {n : Nat}

theorem Ordered.compare (o : Ordered xs) (ha : a ∈ xs) (hb : b ∈ xs) (ne : a ≠ b) :
    Left a b ∨ Left b a := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨f,g⟩ := List.pairwise_cons.mp o
    rcases List.mem_cons.mp ha with rfl|u <;> rcases List.mem_cons.mp hb with rfl|v
    · contradiction
    · exact .inl (f b v)
    · exact .inr (f a u)
    · exact ih g u v

private theorem pair_event (o : Ordered xs) (ha : a ∈ xs) (hb : b ∈ xs) :
    Eventually fun i => Left a b ↔ (sample i a).x < (sample i b).x := by
  have e : Eventually fun i => Left a b → (sample i a).x < (sample i b).x := by
    by_cases h : Left a b
    · exact (Pos.strict h).mono fun i t _ => by grind
    · exact ⟨0,fun _ _ t => False.elim (h t)⟩
  by_cases h : Left a b
  · exact e.mono fun _ t => ⟨t,fun _ => h⟩
  by_cases same : a = b
  · subst b
    exact ⟨0,fun _ _ => by grind⟩
  have rev := (o.compare ha hb same).resolve_left h
  exact (Pos.strict rev).mono fun i t => by grind

private theorem triple_event (v : Valid xs) (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∈ xs) :
    Eventually fun i => ∀ d, Sign d a b c ↔
      0 < signed d (sample i a) (sample i b) (sample i c) := by
  have fwd (d : Dir) : Eventually fun i =>
      Sign d a b c → 0 < signed d (sample i a) (sample i b) (sample i c) := by
    by_cases h : Sign d a b c
    · exact (Pos.strict h).mono fun _ t _ => t
    · exact ⟨0,fun _ _ t => False.elim (h t)⟩
  have f := (fwd .cup).and (fwd .cap)
  by_cases reps : a = b ∨ b = c ∨ a = c
  · refine f.mono ?_
    intro i hi d
    constructor
    · cases d
      · exact hi.1
      · exact hi.2
    · intro h
      rcases reps with rfl|rfl|rfl <;> cases d <;> simp only [signed,det] at h <;> grind
  have g := v.general _ ha _ hb _ hc (by grind) (by grind) (by grind)
  refine f.mono ?_
  intro i hi d
  cases d <;> simp only [signed] at hi ⊢ <;> grind

theorem stable (v : Valid xs) : Eventually (Stable xs) := by
  have two : Eventually fun n => ∀ a ∈ xs, ∀ b ∈ xs,
      Left a b ↔ (sample n a).x < (sample n b).x :=
    finite xs fun _ ha => finite xs fun _ hb => pair_event v.order ha hb
  have three : Eventually fun n => ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, ∀ d,
      Sign d a b c ↔ 0 < signed d (sample n a) (sample n b) (sample n c) :=
    finite xs fun _ ha => finite xs fun _ hb => finite xs fun _ hc => triple_event v ha hb hc
  exact (two.and three).mono fun _ t => ⟨t.1,t.2⟩

theorem Valid.sub (h : Valid xs) (s : ys.Sublist xs) : Valid ys :=
  ⟨List.Pairwise.sublist s h.order,fun a ha b hb c hc =>
    h.general a (s.subset ha) b (s.subset hb) c (s.subset hc)⟩

theorem Stable.sub (h : Stable xs n) (s : ys.Sublist xs) : Stable ys n :=
  ⟨fun a ha b hb => h.order a (s.subset ha) b (s.subset hb),fun a ha b hb c hc =>
    h.sign a (s.subset ha) b (s.subset hb) c (s.subset hc)⟩

theorem Stable.injective (s : Stable xs n) (v : Valid xs) (ha : a ∈ xs) (hb : b ∈ xs)
    (e : sample n a = sample n b) : a = b := by
  apply Classical.byContradiction
  intro ne
  rcases v.order.compare ha hb ne with ab|ba
  · have := (s.order _ ha _ hb).mp ab
    rw [e] at this
    grind
  · have := (s.order _ hb _ ha).mp ba
    rw [e] at this
    grind

theorem Stable.valid (s : Stable xs n) (v : Valid xs) : Geo.Valid (xs.map (sample n)) := by
  constructor
  · unfold Geo.Ordered
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun ha hb => (s.order _ ha _ hb).mp) v.order
  · intro p hp q hq r hr pq qr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    obtain ⟨d,t⟩ : ∃ d, Sign d a b c := by
      rcases v.general _ ha _ hb _ hc (by grind) (by grind) (by grind) with u|u
      · exact ⟨.cup,u⟩
      · exact ⟨.cap,u⟩
    have u := (turn_iff pq qr d).mpr ((s.sign _ ha _ hb _ hc d).mp t)
    cases d <;> unfold Turns at u <;> grind

end EH26.Geo.RealPlane
