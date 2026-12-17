module
public import Sagan.Base

public section
namespace Sagan

private theorem sum_cmp {x y : List ℕ} (hx : Positive x) (hy : Positive y)
    (h : Below x y) : x = y ∨ x.sum < y.sum := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact .inl rfl
    | cons b y =>
      have hb := hy b (by simp)
      right
      simp only [List.sum_nil, List.sum_cons]
      omega
  | cons a x ih =>
    have ha := hx a (by simp)
    have hab := h 0
    cases y with
    | nil => simp at hab; omega
    | cons b y =>
      simp at hab
      have ht := ih (y := y) (fun i hi => hx i (by simp [hi])) (fun i hi => hy i (by simp [hi]))
        (fun i => by simpa using h (i+1))
      simp only [List.sum_cons]
      rcases ht with rfl | ht
      · by_cases e : a = b
        · exact .inl (by rw [e])
        · right; omega
      · right; omega

theorem cover (c x y : List ℕ) (hx : Member c x) (hy : Member c y) (h : Below x y)
    (hs : y.sum = x.sum + 1) : Covers c x y := by
  refine ⟨hx, hy, h, ?_, ?_⟩
  · rintro rfl
    omega
  · intro z hz h₁ h₂
    rcases sum_cmp hx.1 hz.1 h₁ with e | h₁
    · exact .inl e.symm
    rcases sum_cmp hz.1 hy.1 h₂ with e | h₂
    · exact .inr e
    omega

private noncomputable def route {c : List ℕ} {m : ℕ}
    (hu : ∀ n, n < m → Up c n) (hd : ∀ n, m ≤ n → Down c n)
    (n : ℕ) : level c n ↪ level c m :=
  if h : n < m then
    Function.Embedding.trans ⟨(hu n h).choose, (hu n h).choose_spec.1⟩
      (route hu hd (n+1))
  else if e : n = m then
    e ▸ Function.Embedding.refl _
  else
    match n with
    | 0 => by omega
    | k+1 =>
      Function.Embedding.trans ⟨(hd k (by omega)).choose, (hd k (by omega)).choose_spec.1⟩
        (route hu hd k)
termination_by m - n + (n - m)
decreasing_by all_goals omega

theorem concatenate (c : List ℕ) (m : ℕ) (hu : ∀ n, n < m → Up c n)
    (hd : ∀ n, m ≤ n → Down c n) : Modal c := by
  classical
  let label := fun x : List ℕ =>
    if h : Member c x then (route hu hd x.sum ⟨x, h, rfl⟩).val else []
  have lab (n : ℕ) (x : level c n) : label x.val = (route hu hd n x).val := by
    rcases x with ⟨x,h,rfl⟩
    simp [label, h]
  refine ⟨m, label, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy he hs
    let a : level c y.sum := ⟨x, hx, hs⟩
    let b : level c y.sum := ⟨y, hy, rfl⟩
    have hab : route hu hd _ a = route hu hd _ b :=
      Subtype.ext ((lab _ a).symm.trans (he.trans (lab _ b)))
    exact congrArg Subtype.val ((route hu hd _).injective hab)
  · intro x hx
    let a : level c x.sum := ⟨x, hx, rfl⟩
    let b := route hu hd _ a
    refine ⟨b.val, b.property.1, (lab _ b).trans ?_, b.property.2⟩
    rw [route, dite_eq_right (lt_irrefl m), dite_eq_left rfl]
    exact (lab _ a).symm
  · intro x hx h
    let a : level c x.sum := ⟨x, hx, rfl⟩
    let b := (hu x.sum h).choose a
    refine ⟨b.val, ?_, b.property.2, (hu x.sum h).choose_spec.2 a⟩
    apply (lab _ b).trans
    apply Eq.trans _ (lab _ a).symm
    conv => rhs; rw [route, dite_eq_left h]
    rfl
  · intro y hy h
    obtain ⟨k, hk⟩ : ∃ k, y.sum = k+1 := ⟨y.sum-1, by omega⟩
    have hm : m ≤ k := by omega
    let b : level c (k+1) := ⟨y, hy, hk⟩
    let a := (hd k hm).choose b
    refine ⟨a.val, ?_, by rw [a.property.2, hk], (hd k hm).choose_spec.2 b⟩
    apply (lab _ a).trans
    apply Eq.trans _ (lab _ b).symm
    conv => rhs; rw [route, dite_eq_right (by omega), dite_eq_right (by omega)]
    rfl

end Sagan
