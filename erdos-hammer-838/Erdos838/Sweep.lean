module

public import Std

/-! Finite soundness of the answered sweep for finite histories.
The interface starts *after* transfer of bounded tests to the actual valued
field. The types of vectors can, for example, encode signs of every rational
linear combination. No field elimination or saturation is asserted here. -/

@[expose] public section
namespace Erdos838.Sweep

variable {H S W : Type}

/-- One history entry whose test implies every other test of this shape.
The strongest entry is chosen before the candidate witness. -/
private theorem strongest (test : H → W → Prop)
    (total : ∀ a b, (∀ w, test a w → test b w) ∨ (∀ w, test b w → test a w))
    (l : List H) (ne : l ≠ []) :
    ∃ a ∈ l, ∀ w, test a w → ∀ b ∈ l, test b w := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases e : l = []
    · subst l
      exact ⟨a, by simp, by simp⟩
    obtain ⟨b, hb, best⟩ := ih e
    rcases total a b with h | h
    · refine ⟨a, by simp, fun w hw c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hw
      exact best w (h w hw) c hc
    · refine ⟨b, List.mem_cons_of_mem _ hb, fun w hw c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h w hw
      exact best w hw c hc

/-- Compress the history simultaneously over all shapes. A list of indices
may repeat an entry, so no equality decision procedure on H is needed. -/
theorem representatives (test : S → H → W → Prop)
    (total : ∀ s a b, (∀ w, test s a w → test s b w) ∨
                       (∀ w, test s b w → test s a w))
    (l : List H) (shapes : List S) :
    ∃ r : List H, r ⊆ l ∧ r.length ≤ shapes.length ∧
      ∀ w, (∀ s ∈ shapes, ∀ a ∈ r, test s a w) →
        ∀ s ∈ shapes, ∀ a ∈ l, test s a w := by
  by_cases e : l = []
  · subst l
    exact ⟨[], by simp⟩
  induction shapes with
  | nil => exact ⟨[], by simp⟩
  | cons s t ih =>
    obtain ⟨r, sub, len, cover⟩ := ih
    obtain ⟨a, ha, best⟩ := strongest (test s) (total s) l e
    refine ⟨a :: r, ?_, by simpa using len, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      exact sub hb
    intro w pass u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact best w (pass _ (by simp) a (by simp))
    exact cover w (fun v hv b hb =>
      pass v (List.mem_cons_of_mem _ hv) b (List.mem_cons_of_mem _ hb)) u hu

variable {Z B C Y G M T : Type}

/-- A completed visit, indexed in traversal order. -/
structure Visit (Z B : Type) where
  i : Nat
  z : Z
  b : B

/-- A genuine alternating game. The history is in reverse order. -/
inductive Wins (legal : Nat → B → Prop) (goal : List (Visit Z B) → Prop) :
    Nat → List (Visit Z B) → Prop where
  | done {h} : goal h → Wins legal goal 0 h
  | play {h n} (z : Z) : (∀ b, legal h.length b →
      Wins legal goal n (⟨h.length, z, b⟩ :: h)) → Wins legal goal (n+1) h

def pivot (w : Nat → C) (i : Nat) (c : C) : Nat → C :=
  fun j => if j = i then c else w j

/-- Parameters of a fixed finite instance. The older data are fixed in
these functions. G is the actual value group, M the template group.
A witness consists of a single move and a frame for each answer. -/
structure Data (Z B C Y G M T S : Type) where
  n : Nat
  legal : Nat → B → Prop
  goal : List (Visit Z B) → Prop
  allowed : Nat → C → Prop
  answer : Nat → C → B
  extend : Nat → B → C
  cell : Nat → Y → Prop
  valid : Nat → C → Z → Y → Prop
  signs : (Nat → C) → Prop
  older : List G
  q : Y → List G
  u : Nat → C → Z → Y → List G
  sig : List G → T
  model : List M → T
  lower : (Nat → C) → List M
  common : (Nat → C) → List M
  col : (Nat → C) → Nat → List M
  optionQ : (Nat → C) → Nat → C → List M
  optionCol : (Nat → C) → Nat → C → List M
  shapes : List S
  test : (Nat → C) → Y → S → Visit Z B → (Z × (B → Y)) → Prop

namespace Data
variable (d : Data Z B C Y G M T S)

def actual (w : Nat → C) (y : Y) (h : List (Visit Z B)) : List G :=
  h.flatMap fun a => d.u a.i (w a.i) a.z y

def predicted (w : Nat → C) (h : List (Visit Z B)) : List M :=
  h.flatMap fun a => d.col w a.i

def Match (h : List (Visit Z B)) (w : Nat → C) (y : Y) : Prop :=
  d.sig (d.older ++ (d.actual w y h ++ d.q y)) =
  d.model (d.lower w ++ (d.predicted w h ++ d.common w))

def Ordered : List (Visit Z B) → Prop
  | [] => True
  | a :: h => a.i = h.length ∧ Ordered h

structure Ready (h : List (Visit Z B)) (w : Nat → C) (y : Y) : Prop where
  allowed : ∀ i, i < d.n → d.allowed i (w i)
  ordered : Ordered h
  records : ∀ a ∈ h, a.i < h.length ∧ d.answer a.i (w a.i) = a.b
  valid : ∀ a ∈ h, d.valid a.i (w a.i) a.z y
  cell : d.cell h.length y
  signs : d.signs w
  matchesType : d.Match h w y

/-- Actual options projected from the joint lift. The comparison uses
the OLD earlier values. Neither the incoming q nor unused options occur. -/
def Options (h : List (Visit Z B)) (w : Nat → C) (y : Y)
    (p : Z × (B → Y)) : Prop :=
  ∀ b, d.legal h.length b →
    let c := d.extend h.length b
    d.cell (h.length+1) (p.2 b) ∧ d.valid h.length c p.1 (p.2 b) ∧
    d.sig (d.older ++ (d.u h.length c p.1 (p.2 b) ++
      (d.actual w y h ++ d.q (p.2 b)))) =
    d.model (d.lower w ++ (d.optionCol w h.length c ++ (d.predicted w h ++ d.optionQ w h.length c)))

/-- Interface after bounded transfer. The vector order is older data,
new column, earlier columns, new common data on both sides. -/
structure Certificate : Prop where
  extensions : ∀ i, i < d.n → ∀ b, d.legal i b →
    d.allowed i (d.extend i b) ∧ d.answer i (d.extend i b) = b
  start : ∃ w y, d.Ready [] w y
  total : ∀ w y s a b, (∀ p, d.test w y s a p → d.test w y s b p) ∨
    (∀ p, d.test w y s b p → d.test w y s a p)
  bounded : ∀ h w y, h.length < d.n → d.Ready h w y →
    ∀ r : List (Visit Z B), r ⊆ h → r.length ≤ d.shapes.length →
      ∃ p, d.Options h w y p ∧ ∀ s ∈ d.shapes, ∀ a ∈ r, d.test w y s a p
  stable : ∀ h w y p, d.Ready h w y → d.Options h w y p →
    ∀ a ∈ h, (∀ s ∈ d.shapes, d.test w y s a p) →
      ∀ b, d.legal h.length b →
        d.valid a.i (w a.i) a.z (p.2 b) ∧
        d.u a.i (w a.i) a.z (p.2 b) = d.u a.i (w a.i) a.z y
  comparison : ∀ h w y, d.Ready h w y → h.length < d.n →
    ∀ c, d.allowed h.length c →
      let v := pivot w h.length c
      d.signs v ∧
      d.model (d.lower w ++ (d.optionCol w h.length c ++
        (d.predicted w h ++ d.optionQ w h.length c))) =
      d.model (d.lower v ++ (d.col v h.length ++
        (d.predicted v h ++ d.common v)))
  terminal : ∀ h w y, d.Ready h w y → h.length = d.n → d.goal h

theorem advance (cert : d.Certificate) {h w y} (ready : d.Ready h w y)
    (lt : h.length < d.n) :
    ∃ z, ∀ b, d.legal h.length b →
      ∃ y', d.Ready (⟨h.length, z, b⟩ :: h)
        (pivot w h.length (d.extend h.length b)) y' := by
  obtain ⟨r, sub, len, cover⟩ := representatives (d.test w y) (cert.total w y) h d.shapes
  obtain ⟨p, opts, pass⟩ := cert.bounded h w y lt ready r sub len
  refine ⟨p.1, fun b hb => ⟨p.2 b, ?_⟩⟩
  let c := d.extend h.length b
  let v := pivot w h.length c
  have now : v h.length = c := by simp [v, pivot]
  have unchanged : ∀ a ∈ h, v a.i = w a.i := by
    intro a ha
    exact if_neg (Nat.ne_of_lt (ready.records a ha).1)
  obtain ⟨allow, ans⟩ := cert.extensions _ lt b hb
  obtain ⟨cell, valid, optType⟩ := opts b hb
  obtain ⟨signs, cmp⟩ := cert.comparison h w y ready lt c allow
  have prev := fun a ha => cert.stable h w y p ready opts a ha
    (fun s hs => cover p pass s hs a ha) b hb
  have same : d.actual v (p.2 b) h = d.actual w y h := by
    unfold actual
    unfold List.flatMap
    apply congrArg List.flatten
    apply List.map_congr_left
    intro a ha
    rw [unchanged a ha]
    exact (prev a ha).2
  change d.Ready _ v _
  refine ⟨?_, ⟨rfl, ready.ordered⟩, ?_, ?_, cell, signs, ?_⟩
  · intro i hi
    by_cases e : i = h.length
    · subst i
      rw [now]
      exact allow
    rw [show v i = w i from if_neg e]
    exact ready.allowed i hi
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · simp only [List.length_cons, Nat.lt_succ_self, now, true_and]
      exact ans
    rw [unchanged a ha]
    exact ⟨Nat.lt_succ_of_lt (ready.records a ha).1, (ready.records a ha).2⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [now]
      exact valid
    rw [unchanged a ha]
    exact (prev a ha).1
  · change d.sig (d.older ++ ((d.u h.length (v h.length) p.1 (p.2 b) ++
      d.actual v (p.2 b) h) ++ d.q (p.2 b))) =
      d.model (d.lower v ++ ((d.col v h.length ++ d.predicted v h) ++ d.common v))
    rw [now, same, List.append_assoc, List.append_assoc (d.col v h.length)]
    exact optType.trans cmp

theorem sound (cert : d.Certificate) : Wins d.legal d.goal d.n [] := by
  suffices ∀ k h w y, d.Ready h w y → h.length + k = d.n →
      Wins d.legal d.goal k h by
    obtain ⟨w, y, ready⟩ := cert.start
    exact this _ [] w y ready (Nat.zero_add _)
  intro k
  induction k with
  | zero =>
    intro h w y ready len
    exact .done (cert.terminal h w y ready len)
  | succ k ih =>
    intro h w y ready len
    obtain ⟨z, step⟩ := d.advance cert ready (by omega)
    refine .play z fun b hb => ?_
    obtain ⟨y', next⟩ := step b hb
    exact ih _ _ y' next (by simp only [List.length_cons]; omega)

end Data
end Erdos838.Sweep

namespace Erdos838.Sweep.Cuts

variable {A I : Type}

def Inside (s t : A → Prop) (x : A) := t x ∧ ¬s x

end Erdos838.Sweep.Cuts
