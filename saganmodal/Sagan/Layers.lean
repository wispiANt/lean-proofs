module
public import Sagan.Flow
public import Sagan.Center
public section
namespace Sagan

theorem bsnoc (c : List ℕ) (h : ℕ) (n : ℤ) :
    b (c ++ [h]) n = b c n + a (c ++ [h]) n := ksnoc c h n one

theorem early (c : List ℕ) (n : ℤ) (hn : 0 ≤ n)
    (h : (c.sum : ℤ) + c.length ≤ 2*n+1) : b c (n+1) ≤ b c n := by
  induction c using List.reverseRecOn with
  | nil =>
    simp only [b, K, point, one]
    split_ifs <;> first | omega | simp
  | append_singleton c k ih =>
    rw [bsnoc, bsnoc]
    apply add_le_add _ ((center _ _).2 h)
    simp only [List.length_append, List.sum_append, List.length_singleton, List.sum_singleton,
      Nat.cast_add] at h
    exact ih (by omega)

theorem balance (c : List ℕ) (k : ℕ) (n : ℤ) (hn : 0 ≤ n) :
    max 0 (b (c ++ [k]) n - b (c ++ [k]) (n+1)) =
    max 0 (a (c ++ [k]) n - (a (c ++ [k]) (n+1) - max 0 (b c n - b c (n+1)))) := by
  rw [bsnoc, bsnoc]
  by_cases h : b c (n+1) ≤ b c n
  · rw [max_eq_right (sub_nonneg.mpr h)]
    congr 1
    ring
  have d : 2*n+1 < (c.sum : ℤ) + c.length := lt_of_not_ge (fun q => h (early c n hn q))
  have u := (center (c ++ [k]) n).1 (by
    simp only [List.length_append, List.sum_append, Nat.cast_add]; omega)
  rw [max_eq_left (show b c n - b c (n+1) ≤ 0 by linarith),
    max_eq_left (by linarith), max_eq_left (by linarith)]

theorem layers (c : List ℕ) (hc : Positive c) (n : ℤ) (hn : 0 ≤ n)
    (f g : Test) (hf : UnitTest f) (hg : UnitTest g)
    (e : ∀ x y : List ℕ, Below x y → y.sum = x.sum + 1 → f x ≤ g y) :
    ∃ r : ℚ, 0 ≤ r ∧ r ≤ 1 ∧ r * a c n = max 0 (b c n - b c (n+1)) ∧
      K c n f - K c (n+1) g ≤ r * P c n f := by
  induction c using List.reverseRecOn with
  | nil =>
    refine ⟨1, zero_le_one, le_rfl, ?_⟩
    simp only [a, b, K, P, point, one, ite_eq_right (show n+1 ≠ 0 by omega)]
    split <;> simp
  | append_singleton c k ih =>
    have hk := hc k (by simp)
    obtain _|k := k
    · omega
    obtain ⟨r,hr,hr',dr,kr⟩ := ih (fun i hi => hc i (by simp [hi]))
    have z := internal c k n f g hf hg (fun x y _ => e x y) r hr hr' (uniform c)
    have nr := resNonneg c k n one (fun _ => ⟨zero_le_one, le_rfl⟩) r hr'
    have ny := resNonneg c k n g hg r hr'
    obtain ⟨s,hs,hs',ds,ks⟩ := scaleFlow (an _ _) nr (pb _ _ hf).1 (pb _ _ hf).2 ny z
    refine ⟨s,hs,hs',?_,?_⟩
    · rw [balance _ _ _ hn, ← dr]
      exact ds
    · have p : P c n f ≤ P c n (slice g 0) := by
        apply pmono
        intro x _ _
        apply e
        · intro i
          by_cases hi : i < x.length
          · rw [List.getElem?_append_left hi]
          · rw [List.getElem?_eq_none (by omega)]
            exact Nat.zero_le _
        · simp
      rw [ksnoc, ksnoc]
      linarith only [kr, ks, mul_le_mul_of_nonneg_left p hr]

theorem flow (c : List ℕ) (hc : Positive c) (n : ℕ) (f g : Test)
    (hf : UnitTest f) (hg : UnitTest g)
    (e : ∀ x y : List ℕ, Below x y → y.sum = x.sum + 1 → f x ≤ g y) :
    K c n f - K c ((n : ℤ)+1) g ≤ max 0 (b c n - b c ((n : ℤ)+1)) := by
  obtain ⟨r,hr,_,dr,kr⟩ := layers c hc n (by omega) f g hf hg e
  rw [← dr]
  exact kr.trans (mul_le_mul_of_nonneg_left (pb _ _ hf).2 hr)
end Sagan
