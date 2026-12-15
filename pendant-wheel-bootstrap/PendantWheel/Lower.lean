module

public import PendantWheel.Projection

@[expose] public section

noncomputable section
open Function
namespace PendantWheel

/-! A triangle-free base prevents any vertex except the apex from acting as hub.
Discard the apex and one non-hub endpoint of the proposed edge. Two adjacent
rim vertices survive, making a triangle with the witnessing hub. -/
variable {V : Type} {G : SimpleGraph V}

private theorem mark (r : I → V) (inj : Injective r) (a : V) :
    ∃ k, ∀ i, i ≠ k → r i ≠ a := by
  by_cases h : ∃ k, r k = a
  · obtain ⟨k,rfl⟩ := h
    exact ⟨k, fun _ hi => inj.ne hi⟩
  · exact ⟨0,fun i _ e => h ⟨i,e⟩⟩

theorem apexOnly {p x y : V} {f} (w : Copy F G x y f)
    (free : ∀ a b c, a ≠ p → b ≠ p → c ≠ p →
      G.Adj a b → G.Adj a c → G.Adj b c → False) : f hub = p := by
  by_contra bad
  have ne : x ≠ y := (show (step F G).Adj x y from .inr ⟨_,w⟩).ne
  obtain ⟨z,hz,which⟩ : ∃ z, f hub ≠ z ∧ (z = x ∨ z = y) := by
    by_cases h : f hub = x
    · exact ⟨y, h ▸ ne, .inr rfl⟩
    · exact ⟨x,h,.inl rfl⟩
  have clean {a b : V} (ha : a ≠ z) (hb : b ≠ z) (e : Plus G x y a b) : G.Adj a b := by
    rcases e with e | ⟨e,d⟩ | ⟨e,d⟩
    · exact e
    · rcases which with rfl|rfl <;> contradiction
    · rcases which with rfl|rfl <;> contradiction
  have inj : Injective (f ∘ rim) := w.inj.comp (by intro i j e; simpa [rim] using e)
  obtain ⟨k,hk⟩ := mark _ inj p
  obtain ⟨l,hl⟩ := mark _ inj z
  have pair : ∀ k l : I, ∃ i j : I, i ≠ k ∧ j ≠ k ∧ i ≠ l ∧ j ≠ l ∧ j = i+1 := by
    decide
  obtain ⟨i,j,ik,jk,il,jl,ij⟩ := pair k l
  exact free _ _ _ bad (hk i ik) (hk j jk)
    (clean hz (hl i il) (w.edges (show F.Adj hub (rim i) from trivial)))
    (clean hz (hl j jl) (w.edges (show F.Adj hub (rim j) from trivial)))
    (clean (hl i il) (hl j jl) (w.edges (show F.Adj (rim i) (rim j) from Or.inl ij)))

variable {n : ℕ}
def path (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.val+1 = j.val ∨ j.val+1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro i; omega⟩

def fan (n : ℕ) : SimpleGraph (Fin (n+1)) where
  Adj i j := i ≠ j ∧ (i = Fin.last n ∨ j = Fin.last n ∨
    i.val+1 = j.val ∨ j.val+1 = i.val)
  symm := ⟨by rintro i j ⟨h,e⟩; exact ⟨h.symm,by tauto⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem fanU (n t : ℕ) : Universal (run F (fan n) t) (Fin.last n) := by
  have u : Universal (fan n) (Fin.last n) := fun i h => ⟨h,.inl rfl⟩
  exact u.mono (increasing F _ (Nat.zero_le t))

theorem pathBounds (t : ℕ) (i j : Fin n) (e : (run C (path n) t).Adj i j) :
    i.val % 2 ≠ j.val % 2 ∧ i.val ≤ j.val + 5^t ∧ j.val ≤ i.val + 5^t := by
  induction t generalizing i j with
  | zero =>
    change i.val+1 = j.val ∨ j.val+1 = i.val at e
    rw [pow_zero]; omega
  | succ t ih =>
    rw [pow_succ]
    rw [run] at e
    rcases e with old|⟨r,w⟩
    · have := ih _ _ old; omega
    obtain ⟨s,h,_⟩ := w.chain
    have h0 := ih _ _ (h.edge 0 1 rfl)
    have h1 := ih _ _ (h.edge 1 2 rfl)
    have h2 := ih _ _ (h.edge 2 3 rfl)
    have h3 := ih _ _ (h.edge 3 4 rfl)
    have h4 := ih _ _ (h.edge 4 5 rfl)
    rw [h.first] at h0
    rw [h.last] at h4
    omega

theorem fanRun (size : 7 ≤ n) (t : ℕ) :
    base (Fin.last n) (run F (fan n) t) = run C (path n) t := by
  induction t with
  | zero =>
    ext i j
    change (fan n).Adj ((Fin.last n).succAbove i) ((Fin.last n).succAbove j) ↔ (path n).Adj i j
    simp [fan,path]
    omega
  | succ t ih =>
    have q : Quiet (run F (fan n) t) := by
      intro x y f w _
      rw [apexOnly w]
      · exact fanU _ _
      intro a b c ha hb hc e d g
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq ha
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hb
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hc
      have parity (l m : Fin n) (adj : (base (Fin.last n) (run F (fan n) t)).Adj l m) :
          l.val % 2 ≠ m.val % 2 := by
        rw [ih] at adj
        exact (pathBounds t _ _ adj).1
      have h1 := parity i j e
      have h2 := parity i k d
      have h3 := parity j k g
      omega
    rw [run, project size (fanU n t) q, ih]; rfl

/-- Exact fronts at distances 1, 5, 25, … on the path. -/
theorem front (t : ℕ) (i j : Fin n) (span : j.val = i.val + 5^t) :
    (run C (path n) t).Adj i j := by
  induction t generalizing i j with
  | zero => exact Or.inl span.symm
  | succ t ih =>
    rw [pow_succ] at span
    have pos : 0 < 5^t := by positivity
    let r (k : I) : Fin n := ⟨i.val + 5^t * k.val, by
      have le := Nat.mul_le_mul_left (5^t) (show k.val ≤ 5 from Nat.le_of_lt_succ k.isLt)
      omega⟩
    have h : Chain (run C (path n) t) i j r := by
      constructor
      · intro k l eq
        have hh := congrArg Fin.val eq
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel hh))
      · apply Fin.ext; simp [r]
      · exact Fin.ext span.symm
      · intro k l kl
        apply ih
        simp only [r,← kl,Nat.mul_add,Nat.mul_one,Nat.add_assoc]
    exact Or.inr ⟨r,h.copy⟩

theorem lowerTime (size : 7 ≤ n) (t : ℕ) (room : 5^t < n) :
    t ≤ tau F (fan n) := by
  by_contra! early
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨5^t,room⟩
  have f := freeze F (fan n) ((tau_le F _).mp le_rfl) early.le
  have eq := congrArg (base (Fin.last n)) f
  rw [fanRun size,fanRun size] at eq
  have h := front t i j (by simp [i,j])
  rw [eq] at h
  have le := (pathBounds _ _ _ h).2.2
  simp only [i,j,zero_add] at le
  exact (Nat.pow_lt_pow_right (by decide : 1 < 5) early).not_ge le

theorem lower (size : 7 ≤ n) : Nat.log 5 (n-1) ≤ M F (n+1) :=
  (lowerTime size _ (Nat.lt_of_le_of_lt (Nat.pow_log_le_self 5 (by omega : n-1 ≠ 0))
    (by omega))).trans (le_M F _)

end PendantWheel
