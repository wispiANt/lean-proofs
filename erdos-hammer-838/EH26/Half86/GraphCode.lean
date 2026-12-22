module

public import EH26.Half86.GraphTree

/-! The type code of a tree of decisions is legal, canonical and flat, and a
charge W j ≤ ρ j costs at most ρ times the length of the words. -/

@[expose] public section
namespace Half
open EH25.Opt Erdos838.Core EH26.Flat82

/-- A leaf: its number of ones before each time, and its mass. -/
structure Lf where
  c : Nat → Nat
  p : Rat

/-- Prefix counts of a word of length L with a ones, extended constantly. -/
structure Path (L a : Nat) (c : Nat → Nat) : Prop where
  zero : c 0 = 0
  up : ∀ t, c t ≤ c (t+1)
  one : ∀ t, c (t+1) ≤ c t + 1
  tot : ∀ t, L ≤ t → c t = a

namespace Path
variable {L a : Nat} {c : Nat → Nat} (h : Path L a c)
include h
theorem mono {t u : Nat} (q : t ≤ u) : c t ≤ c u := by
  induction q with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (h.up _)
theorem rate {t u : Nat} (q : t ≤ u) : c u ≤ c t + (u - t) := by
  induction q with
  | refl => omega
  | @step u q ih =>
    have := h.one u; have : t ≤ u := q
    show c (u+1) ≤ c t + (u+1-t)
    omega
theorem top (t : Nat) : c t ≤ a := by
  rcases Nat.le_total L t with q|q
  · exact Nat.le_of_eq (h.tot t q)
  · have := h.mono q; rwa [h.tot L (Nat.le_refl _)] at this
theorem le_time (t : Nat) : c t ≤ t := by
  have := h.rate (Nat.zero_le t); rw [h.zero] at this; omega
theorem total_le : a ≤ L := by have := h.le_time L; rwa [h.tot L (Nat.le_refl _)] at this
/-- Zeros before time t ≤ L. -/
theorem zeros {t : Nat} (q : t ≤ L) : t - c t ≤ L - a := by
  have := h.rate q; rw [h.tot L (Nat.le_refl _)] at this
  have := h.le_time t; have := h.total_le
  omega
end Path

namespace Tr
variable {α : Type}

def leaves : Tr α → List α
  | leaf a => [a]
  | node _ _ l r => l.leaves ++ r.leaves

theorem get_mem : ∀ (T : Tr α) (x : Nat), T.get x ∈ T.leaves
  | leaf _, _ => List.mem_singleton.mpr rfl
  | node _ _ l r, x => by
    simp only [get, leaves, List.mem_append]
    split
    · exact .inl (get_mem l x)
    · exact .inr (get_mem r _)

/-- Stages lie in [1,b], decrease weakly downwards, and every node has a gap
of at least its stage at its test time, which is at most L. -/
def Wf (cn : α → Nat → Nat) (L : Nat) : Nat → Tr α → Prop
  | _, leaf _ => True
  | b, node s t l r => 1 ≤ s ∧ s ≤ b ∧ t ≤ L ∧ l.Wf cn L s ∧ r.Wf cn L s ∧
      ∀ x ∈ l.leaves, ∀ y ∈ r.leaves, cn x t + s ≤ cn y t

variable {cn : α → Nat → Nat} {L : Nat}

theorem Wf.weaken : ∀ {T : Tr α} {b b' : Nat}, T.Wf cn L b → b ≤ b' → T.Wf cn L b'
  | leaf _, _, _, _, _ => trivial
  | node _ _ _ _, _, _, ⟨a,b,c⟩, h => ⟨a, Nat.le_trans b h, c⟩

theorem Wf.sep_gap : ∀ {T : Tr α} {b : Nat}, T.Wf cn L b → ∀ {x y : Nat}, x < y → y < T.size →
    cn (T.get x) (T.sep x y).2.1 + (T.sep x y).1 ≤ cn (T.get y) (T.sep x y).2.1 ∧
      1 ≤ (T.sep x y).1 ∧ (T.sep x y).1 ≤ b ∧ (T.sep x y).2.1 ≤ L
  | leaf _, _, _, x, y, xy, hy => by simp only [size] at hy; omega
  | node s t l r, b, ⟨s1,sb,tl,wl,wr,gap⟩, x, y, xy, hy => by
    simp only [size] at hy
    simp only [sep, get]
    by_cases h : y < l.size
    · obtain ⟨q1,q2,q3,q4⟩ := Wf.sep_gap wl xy h
      rw [if_pos h, if_pos (by omega), if_pos h]
      exact ⟨q1,q2,Nat.le_trans q3 sb,q4⟩
    · by_cases h' : l.size ≤ x
      · obtain ⟨q1,q2,q3,q4⟩ := Wf.sep_gap wr (x:=x-l.size) (y:=y-l.size) (by omega) (by omega)
        rw [if_neg h, if_pos h', if_neg (by omega), if_neg h]
        exact ⟨q1,q2,Nat.le_trans q3 sb,q4⟩
      · rw [if_neg h, if_neg h', if_pos (by omega), if_neg h]
        exact ⟨gap _ (get_mem l x) _ (get_mem r _),s1,sb,tl⟩

abbrev coarse : Nat → Nat → Nat := fun s _ => s
abbrev finer (m : Nat) : Nat → Nat → Nat := fun s h => s*m+h

theorem Wf.mono : ∀ {T : Tr α} {b : Nat}, T.Wf cn L b → T.Mono coarse
  | leaf _, _, _ => trivial
  | node s t l r, _, ⟨_,_,_,wl,wr,_⟩ => by
    refine ⟨?_,?_,wl.mono,wr.mono⟩
    · cases l with
      | leaf => exact Nat.zero_le _
      | node => exact wl.2.1
    · cases r with
      | leaf => exact Nat.zero_le _
      | node => exact wr.2.1

theorem Wf.strict (m : Nat) : ∀ {T : Tr α} {b : Nat}, T.Wf cn L b → T.Strict (finer m)
  | leaf _, _, _ => trivial
  | node s t l r, _, ⟨_,_,_,wl,wr,_⟩ => by
    refine ⟨?_,?_,wl.strict m,wr.strict m⟩
    · cases l with
      | leaf => show 0 < s*m+(_+1); omega
      | node s' _ _ _ =>
        have := Nat.mul_le_mul_right m wl.2.1
        show s'*m+(_+1) < s*m+(max _ _+1)
        simp only [ht]; omega
    · cases r with
      | leaf => show 0 < s*m+(_+1); omega
      | node s' _ _ _ =>
        have := Nat.mul_le_mul_right m wr.2.1
        show s'*m+(_+1) < s*m+(max _ _+1)
        simp only [ht]; omega

theorem Wf.cut_range : ∀ {T : Tr α} {b : Nat}, T.Wf cn L b → ∀ i < T.size - 1,
    1 ≤ T.cuts coarse i ∧ T.cuts coarse i ≤ b
  | leaf _, _, _, i, hi => by simp [size] at hi
  | node s t l r, b, ⟨s1,sb,_,wl,wr,_⟩, i, hi => by
    simp only [size] at hi
    simp only [cuts]
    split
    · have := Wf.cut_range wl i (by omega); omega
    · split
      · exact ⟨s1,sb⟩
      · have := l.size_pos
        have := Wf.cut_range wr (i-l.size) (by omega); omega

theorem fine_div {m : Nat} : ∀ {T : Tr α}, T.ht < m → ∀ i,
    T.cuts (finer m) i / m = T.cuts coarse i
  | leaf _, _, _ => Nat.zero_div _
  | node s t l r, h, i => by
    simp only [ht] at h
    simp only [cuts]
    split
    · exact fine_div (by omega) i
    · split
      · show (s*m+(max l.ht r.ht+1))/m = s
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, Nat.add_zero]
      · exact fine_div (by omega) _

/-- Slopes increase with the test time, ties are broken by the height. -/
def turn (T : Tr α) (x y z : Nat) : Bool :=
  decide (x < y ∧ y < z ∧ z ≤ T.size - 1) &&
    decide ((T.sep x y).2.1 * (T.ht+1) + (T.sep x y).2.2 <
      (T.sep y z).2.1 * (T.ht+1) + (T.sep y z).2.2)

/-- The type code of a tree. -/
def code (T : Tr α) : Code := T.of coarse T.turn

theorem legal {T : Tr α} {b k B : Nat} (w : T.Wf cn L b) (hb : b < k) (hs : T.size - 1 < B) :
    T.code.Legal k B :=
  ⟨hs, fun i hi => by have := w.cut_range i hi; exact ⟨this.1, Nat.lt_of_le_of_lt this.2 hb⟩⟩

theorem canonical (T : Tr α) : T.code.Canonical := by
  refine ⟨fun i hi => cuts_out T i hi, fun x y z h => ?_⟩
  simp only [code, of, turn, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem code_edge {T : Tr α} {b : Nat} (w : T.Wf cn L b) {x y : Nat} (xy : x < y) (hy : y ≤ T.size - 1) :
    T.code.edge x y = (T.sep x y).1 :=
  edge_sep w.mono xy (by have := T.size_pos; omega)

theorem flat {T : Tr α} {b k : Nat} (w : T.Wf cn L b) (hb : b < k) (hs : T.size - 1 < cap k) (m : Nat)
    (hm : T.ht < m) : ∃ f P, Flat m T.code f P := by
  let v : Nat → Nat → Rat := fun t h => ((t*(T.ht+1)+h : Nat) : Rat)
  have st := w.strict m
  have p := T.size_pos
  have ed : ∀ x y, x < y → y ≤ T.size - 1 →
      (fine T.code (T.cuts (finer m))).edge x y = finer m (T.sep x y).1 (T.sep x y).2.2 :=
    fun x y xy hy => edge_sep (g:=finer m) (sg:=T.turn) st.mono xy (by omega)
  have lk : ∀ x y, x < y → y ≤ T.size - 1 →
      T.look (finer m) v ((fine T.code (T.cuts (finer m))).edge x y)
        ((fine T.code (T.cuts (finer m))).block ((fine T.code (T.cuts (finer m))).edge x y) x) =
      v (T.sep x y).2.1 (T.sep x y).2.2 := by
    intro x y xy hy
    rw [ed x y xy hy]
    exact look_sep (sg:=T.turn) v st xy (by omega)
  refine ⟨T.cuts (finer m), _, flat_of_slopes (by omega) (legal w hb hs) (T.look (finer m) v)
    (fun i _ => fine_div hm i) ?_ ?_ ?_⟩
  · intro x y xy hy
    rw [ed x y xy hy]
    exact first_sep (sg:=T.turn) st xy (by have : y ≤ T.size - 1 := hy; omega)
  · intro x y z xy yz hz
    have hz' : z ≤ T.size - 1 := hz
    rw [lk x y xy (by omega), lk y z yz hz']
    intro e
    have e := Rat.natCast_inj.mp e
    have h1 := ht_le (T:=T) (x:=x) (y:=y)
    have h2 := ht_le (T:=T) (x:=y) (y:=z)
    have r := congrArg (· % (T.ht+1)) e
    simp only [Nat.mul_add_mod_self_right] at r
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at r
    exact ht_ne xy yz (by omega) r
  · intro x y z xy yz hz
    have hz' : z ≤ T.size - 1 := hz
    rw [lk x y xy (by omega), lk y z yz hz']
    show T.turn x y z = _
    unfold turn
    rw [decide_eq_true (show x < y ∧ y < z ∧ z ≤ T.size - 1 from ⟨xy,yz,hz'⟩), Bool.true_and]
    exact decide_eq_decide.mpr Rat.natCast_lt_natCast.symm

theorem time_of_slope {C t u h h' : Nat} (a : h < C) (e : t*C+h ≤ u*C+h') (b : h' < C) : t ≤ u := by
  apply Classical.byContradiction
  intro n
  have := Nat.mul_le_mul_right C (show u+1 ≤ t by omega)
  rw [Nat.succ_mul] at this
  omega

/-- The cost of the type at charges W j ≤ ρ j. -/
theorem cost {T : Tr Lf} {A b k B : Nat} (w : T.Wf Lf.c L b) (path : ∀ x ∈ T.leaves, Path L A x.c)
    (hb : b < k) (hs : T.size - 1 < B) (W : Nat → Rat) (ρ : Rat) (hρ : 0 ≤ ρ)
    (hW : ∀ j < k, 1 ≤ j → W j ≤ ρ * j) : T.code.chains.cost W ≤ ρ * L := by
  have p := T.size_pos
  have pt := fun x => path _ (T.get_mem x)
  have AL : A ≤ L := (pt 0).total_le
  have g := fun {x y} (xy : x < y) (hy : y ≤ T.size - 1) => w.sep_gap (x:=x) (y:=y) xy (by omega)
  have c := cost_of_gaps (legal w hb hs) W ρ hρ hW A (L-A) (fun x t => (T.get x).c t)
    (fun x t => (L-A) - (t - (T.get x).c t)) (fun x y => (T.sep x y).2.1)
    (fun y hy x xy => by
      show (T.get x).c _ + T.code.edge x y ≤ _
      rw [code_edge w xy hy]; exact (g xy hy).1)
    (fun x _ t u h => (pt x).mono h)
    (fun x _ t => (pt x).top t)
    (fun y hy x xy => by
      show _ + T.code.edge x y ≤ _
      rw [code_edge w xy hy]
      have q := g xy hy
      have z := (pt x).zeros q.2.2.2
      have := (pt y).le_time (T.sep x y).2.1
      show (L-A) - ((T.sep x y).2.1 - (T.get x).c (T.sep x y).2.1) + _ ≤
        (L-A) - ((T.sep x y).2.1 - (T.get y).c (T.sep x y).2.1)
      omega)
    (fun x _ t u h => by
      have := (pt x).rate h
      show (L-A) - (t - (T.get x).c t) ≤ (L-A) - (u - (T.get x).c u)
      omega)
    (fun x _ t => Nat.sub_le _ _)
    (fun z hz y yz x xy s => by
      have s : T.turn x y z = true := s
      unfold turn at s
      simp only [Bool.and_eq_true, decide_eq_true_eq] at s
      exact time_of_slope (Nat.lt_succ_of_le ht_le) (Nat.le_of_lt s.2) (Nat.lt_succ_of_le ht_le))
    (fun z hz y yz x xy s => by
      have hz' : z ≤ T.size - 1 := hz
      have s : T.turn x y z = false := s
      unfold turn at s
      rw [decide_eq_true (show x < y ∧ y < z ∧ z ≤ T.size - 1 from ⟨xy,yz,hz'⟩), Bool.true_and] at s
      exact time_of_slope (Nat.lt_succ_of_le ht_le) (Nat.not_lt.mp (of_decide_eq_false s))
        (Nat.lt_succ_of_le ht_le))
  rw [← Rat.mul_add, ← Rat.natCast_add, show A + (L-A) = L by omega] at c
  exact c

end Tr
end Half
