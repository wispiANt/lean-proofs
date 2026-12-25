module

public import Shen.Structure.Staircase.Average
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace BrualdiShen.Staircase
open Finset
open scoped Classical

variable {R C : Type*} [Fintype R] [Fintype C]
  {A : R → C → ℤ} {L : C → C → C → Finset R}

def robust (A : R → C → ℤ) (γ : ℝ) (x y z : C) : Prop :=
  ∀ u v, IsSign u → IsSign v → γ * Fintype.card R ≤ (fiber A x y z u v).card

def sparse (A : R → C → ℤ) (γ : ℝ) : Prop :=
  avg (fun x => avg fun y => avg fun z => if robust A γ x y z then 1 else 0) ≤ γ

variable {γ : ℝ}

omit [Fintype C] in
theorem Rule.diagonal (h : Rule A L) (hs : ∀ i x, IsSign (A i x)) {x y z : C}
    (he : x = y ∨ x = z ∨ y = z) : (L x y z).card = 0 := by
  have aux (u v : ℤ) (hu : IsSign u) (hv : IsSign v)
      (e : ∀ i, A i x * A i y = u → A i x * A i z = v → False) :
      (L x y z).card = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine (h.minimal x y z u v hu hv).trans ?_
    suffices fiber A x y z u v = ∅ by simp [this]
    ext i
    simp [fiber]; exact e i
  rcases he with rfl | rfl | rfl
  · exact aux (-1) 1 (.inr rfl) (.inl rfl) (fun i a _ => by rw [sqSign (hs i x)] at a; omega)
  · exact aux 1 (-1) (.inl rfl) (.inr rfl) (fun i _ a => by rw [sqSign (hs i x)] at a; omega)
  exact aux 1 (-1) (.inl rfl) (.inr rfl) (fun i a b => by omega)

theorem Rule.mean_size [Nonempty C] (h : Rule A L) (sp : sparse A γ) (hp : 0 ≤ γ) :
    avg (fun x => avg fun y => avg fun z => ((L x y z).card : ℝ)) ≤
      2 * γ * Fintype.card R := by
  let r : ℝ := Fintype.card R
  have hr : 0 ≤ r := Nat.cast_nonneg _
  let g := fun x y z => if robust A γ x y z then (1:ℝ) else 0
  have step (x y z : C) : ((L x y z).card : ℝ) ≤ γ * r + r * g x y z := by
    by_cases e : robust A γ x y z
    · have hc : ((L x y z).card : ℝ) ≤ r := by dsimp [r]; exact_mod_cast card_le_univ (L x y z)
      simp only [g,e, ↓reduceIte,mul_one]
      exact hc.trans (le_add_of_nonneg_left (mul_nonneg hp hr))
    simp only [g,e, ↓reduceIte,mul_zero,add_zero]
    obtain ⟨u,v,hu,hv,eq⟩ := h.realizes x y z
    by_contra! hn
    apply e
    intro a b ha hb
    exact hn.le.trans (by exact_mod_cast h.minimal x y z a b ha hb)
  refine (avg_le (fun x => avg_le (fun y => avg_le (step x y)))).trans ?_
  simp only [avg_add,avg_mul,avg_const]
  change avg (fun x => avg fun y => avg fun z => g x y z) ≤ γ at sp
  change _ ≤ 2 * γ * r
  linarith only [mul_le_mul_of_nonneg_left sp hr]

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty C]

theorem Rule.draw_bound (h : Rule A L) (hs : ∀ i x, IsSign (A i x))
    (sp : sparse A γ) (hp : 0 ≤ γ) (x y z : I) :
    avg (fun p : I → C => ((L (p x) (p y) (p z)).card : ℝ)) ≤
      2 * γ * Fintype.card R := by
  by_cases e : x = y ∨ x = z ∨ y = z
  · have hz (p : I → C) : (L (p x) (p y) (p z)).card = 0 := by
      apply h.diagonal hs
      rcases e with rfl | rfl | rfl <;> simp
    simp only [hz,Nat.cast_zero,avg_const]
    exact mul_nonneg (mul_nonneg (by norm_num) hp) (Nat.cast_nonneg _)
  push Not at e
  rw [triple_avg (fun a b c => ((L a b c).card : ℝ)) e.1 e.2.1 e.2.2]
  exact h.mean_size sp hp

variable [DecidableEq R] [DecidableEq C]

/-- Expected total cost of all held-out positions, with no conditioning on
the sample or on the size of its deletion. -/
theorem Rule.total_avg (h : Rule A L) (hs : ∀ i x, IsSign (A i x))
    (sp : sparse A γ) (hp : 0 ≤ γ) (a : I) :
    ∑ x : I, avg (fun p : I → C => avg fun y =>
      (best A L ((univ.erase x).image p) y : ℝ)) ≤
      (Fintype.card I : ℝ) * ((Fintype.card I : ℝ)^3 * (2 * γ * Fintype.card R))
      + 4 * Fintype.card R := by
  let f := fun (p : I → C) x => (best A L ((univ.erase x).image p) (p x) : ℝ)
  let t := fun (p : I → C) x y z => ((L (p x) (p y) (p z)).card : ℝ)
  let q : ℝ := Fintype.card I
  have step (p : I → C) : ∑ x, f p x ≤
      q * (∑ x, ∑ y, ∑ z, t p x y z) + 4 * Fintype.card R := by
    dsimp [f,t,q]
    exact_mod_cast h.sample_best hs p a
  have ht : avg (fun p => ∑ x, ∑ y, ∑ z, t p x y z) ≤
      q^3 * (2 * γ * Fintype.card R) := by
    simp only [avg_sum]
    calc
      _ ≤ ∑ _x : I, ∑ _y : I, ∑ _z : I, 2 * γ * Fintype.card R :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ =>
          h.draw_bound hs sp hp x y z
      _ = _ := by simp [q]; ring
  have he (x : I) := heldout_avg (fun S y => (best A L S y : ℝ)) x
  simp only [← he]
  rw [← avg_sum]
  refine (avg_le step).trans ?_
  rw [avg_add,avg_mul,avg_const]
  exact add_le_add (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)) le_rfl

def error (q : ℕ) (γ : ℝ) := 4 / (q : ℝ) + 2 * (q : ℝ)^3 * γ

theorem Rule.dictionary (h : Rule A L) (hs : ∀ i x, IsSign (A i x))
    (sp : sparse A γ) (hp : 0 ≤ γ) {q : ℕ} (hq : 2 ≤ q) :
    ∃ S : Finset C, S.Nonempty ∧ S.card < q ∧
      (∑ y, (best A L S y : ℝ)) ≤ error q γ * Fintype.card R * Fintype.card C := by
  let a : Fin q := ⟨0,by omega⟩
  let F := fun (x : Fin q) (p : Fin q → C) =>
    avg fun y => (best A L ((univ.erase x).image p) y : ℝ)
  have hh : ∑ x, avg (F x) ≤ ∑ _x : Fin q, error q γ * Fintype.card R := by
    refine (h.total_avg hs sp hp a).trans ?_
    simp only [Fintype.card_fin,sum_const,card_univ,nsmul_eq_mul,error]
    have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    apply le_of_eq
    field_simp
    ring
  let : Nonempty (Fin q) := ⟨a⟩
  obtain ⟨x,_,hx⟩ := exists_le_of_sum_le univ_nonempty hh
  obtain ⟨p,hp'⟩ := avg_extract hx
  refine ⟨(univ.erase x).image p, ?_, ?_, ?_⟩
  · apply Nonempty.image
    rw [← card_pos, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
    omega
  · refine lt_of_le_of_lt card_image_le ?_
    rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
    omega
  exact (div_le_iff₀ (by exact_mod_cast (Fintype.card_pos (α := C)) :
    (0 : ℝ) < Fintype.card C)).mp hp'

variable {m n : ℕ} {B : Board m n}

/-- One-sided quantitative approximation, with all ordered triples counted
including repetitions. No assumption that q³γ is small is needed. -/
theorem approximate (hs : ∀ i x, IsSign (B i x)) (hn : 0 < n)
    (sp : sparse B γ) (hp : 0 ≤ γ) {q : ℕ} (hq : 2 ≤ q) :
    ∃ T : Board m n, (∀ i x, IsSign (T i x)) ∧ (SignedStaircase T ∨ Exceptional T) ∧
      (edits B T : ℝ) ≤ error q γ * m * n := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨L,hL⟩ := exists_rule B
  obtain ⟨S,hS,_,hb⟩ := hL.dictionary hs sp hp hq
  simp only [Fintype.card_fin] at hb
  by_cases cheap : ∑ x, best B L S x < m * n
  · obtain ⟨T,ht,hc,he⟩ := hL.cheap_copy hs hS cheap
    exact ⟨T,ht,hc,le_trans (by exact_mod_cast he) hb⟩
  let T : Board m n := fun _ _ => 1
  have ht : SignedStaircase T := by
    exact ⟨fun _ => 1,fun _ => 1,fun _ => .inl rfl,fun _ => .inl rfl,
      fun _ _ => .inl (fun _ h => h)⟩
  have he : edits B T ≤ m * n := by
    unfold edits
    exact (card_le_univ _).trans (by simp)
  exact ⟨T,fun _ _ => .inl rfl,.inl ht,le_trans (by exact_mod_cast he.trans (le_of_not_gt cheap)) hb⟩

end BrualdiShen.Staircase
