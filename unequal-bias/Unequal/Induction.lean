module

public import Unequal.Cover
public import Unequal.Excess
public import Mathlib.Tactic

@[expose] public section

/-! The induction on the ground set. Adapted in outline from Many.Reduction (Apache-2.0). -/

open Finset
namespace Unequal
open EF EF.Weighted
variable {r n t : ℕ}

theorem sparse_max {F : Family n} (he : ∅ ∈ F) {c : ℝ} (hc : 0 < c) :
    ∃ k, (∃ X ∈ F, Thin c X ∧ X.card = k) ∧ ∀ X ∈ F, Thin c X → X.card ≤ k := by
  classical
  have h0 : Thin c (∅ : PointSet n) := fun h hp _ => by
    have : (0:ℝ) < h := by exact_mod_cast hp
    simpa using mul_pos hc this
  obtain ⟨X,hX,hm⟩ := exists_max_image (F.filter fun X => Thin c X) card
    ⟨∅,mem_filter.mpr ⟨he,h0⟩⟩
  obtain ⟨h1,h2⟩ := mem_filter.mp hX
  exact ⟨_,⟨X,h1,h2,rfl⟩,fun Y hY t => hm Y (mem_filter.mpr ⟨hY,t⟩)⟩

/-- Unused budget can be filled, so a family that no model beats dominates all smaller balls. -/
theorem Dom.balls {w : Fin r → ℝ} (hw : ∀ i, 0 < w i) (hr : 0 < r) (hn : t ≤ n)
    {G : Fin r → Family n} (hb : Dom w n t G) (b : Fin r → ℕ) (hs : ∑ i, b i ≤ n-t) :
    ∏ i, EF.S (w i) n (b i) ≤ total w G := by
  let j : Fin r := ⟨0,hr⟩
  let B := fun i => b i + if i = j then n-t-∑ i, b i else 0
  have sB : ∑ i, B i = n-t := by
    unfold B
    rw [sum_add_distrib, sum_ite_eq']
    simp only [mem_univ, ite_true]
    omega
  have h := hb (n,B) (mem_data.mpr ⟨hn,le_rfl,sB⟩)
  refine le_trans ?_ h
  unfold nval
  simp only [Nat.sub_self, pow_zero, one_mul]
  refine prod_le_prod₀ (fun i _ => (S_pos (hw i) _ _).le) fun i _ => ?_
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by unfold B; omega))
    fun _ _ _ => by have := hw i; positivity

theorem goal (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n) (q : Fin r → ℝ) (h0 : ∀ i, 0 < q i)
    (h1 : ∀ i, q i < 1) (hs : 5/2 ≤ ∑ i, q i) : Goal (fun i => q i/(1-q i)) n t := by
  let w := fun i => q i/(1-q i)
  have qp (i) : 0 < 1-q i := sub_pos.mpr (h1 i)
  have hw (i) : 0 < w i := div_pos (h0 i) (qp i)
  obtain ⟨x,x0,x1,ex,root⟩ := section_root hr q h0 h1 hs
  obtain ⟨tot,rows⟩ := section_estimates hr q h0 h1 hs x0 x1 ex
  let A := fun i => x*q i/(1-(1-x)*q i)
  change ∑ i, A i < 27/100 at tot
  change ∀ i, 0 < A i ∧ A i < 28/125 ∧ ∃ a, Row (∑ i, A i) (A i) (q i) a at rows
  have hA (i) : A i = x*w i*(1-A i) := by
    have d : 0 < 1-(1-x)*q i := by nlinarith [h0 i, h1 i]
    have := qp i
    have e : 1-A i = (1-q i)/(1-(1-x)*q i) := by
      unfold A; rw [eq_div_iff d.ne', sub_mul, div_mul_cancel₀ _ d.ne']; ring
    rw [e]
    unfold A w
    field_simp
  change Goal w n t
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : t ≤ n
    · apply from_shifted hw hr ht hn
      intro G hu ne hd hs' hb
      rcases section_ratio hw (by omega) h (ih h) hu ne hd hb with done | ⟨z,z1,hz,hp⟩
      · exact done
      have zx : z ≤ x := by
        apply root z z1
        have P : 0 < ∏ i, (1-q i) := prod_pos fun i _ => qp i
        have m := mul_le_mul_of_nonneg_right hz P.le
        rw [mul_assoc, ← prod_mul_distrib, ← prod_mul_distrib,
          prod_congr rfl (fun i _ => show (1+w i)*(1-q i) = 1 by
            unfold w; rw [add_mul, div_mul_cancel₀ _ (qp i).ne']; ring), prod_const_one, mul_one,
          prod_congr rfl (fun i _ => show (1+z*w i)*(1-q i) = 1-(1-z)*q i by
            unfold w; rw [add_mul, mul_assoc, div_mul_cancel₀ _ (qp i).ne']; ring)] at m
        exact m
      have hf (i) : deg (w i) (G i) (Fin.last n) ≤ A i*weight (w i) (G i) := by
        have an := nonneg (hw i) (absent (G i))
        rw [deg_last, section_weight]
        have h2 := (hp i).trans (mul_le_mul_of_nonneg_right zx an)
        have A1 : 0 ≤ 1-A i := by linarith [(rows i).2.1]
        have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (hw i).le A1)
        have h4 := congrArg (·*weight (w i) (absent (G i))) (hA i)
        linarith
      have emp (i) : ∅ ∈ G i := by
        obtain ⟨X,hx⟩ := ne i
        exact hd i X hx _ (empty_subset _)
      let H := fun i => min (A i/(27/50)) (3/10)
      have H0 (i) : 0 < H i := lt_min (div_pos (rows i).1 (by norm_num)) (by norm_num)
      choose K wit cap using fun i => sparse_max (emp i) (H0 i)
      choose a row using fun i => (rows i).2.2
      have dom := hb.balls hw (by omega) hn
      have star : 1 < ∏ i, weight (w i) (G i) := by
        refine lt_of_lt_of_le ?_ (hb _ (star_mem hn))
        rw [nval_star]
        have : ∏ _i : Fin r, (1:ℝ) < ∏ i, (1+w i)^(n+1-t) := prod_lt_prod₀ (fun _ _ => one_pos)
          (fun i _ => one_le_pow₀ (by linarith [hw i]))
          ⟨⟨0,by omega⟩,mem_univ _,one_lt_pow₀ (by linarith [hw ⟨0,by omega⟩]) (by omega)⟩
        simpa using this
      have eq := budget_exhausted (u := n+1-t) hw x1 (fun i => (rows i).1)
        (fun i => (rows i).2.1) hA tot (h := H) (fun _ => rfl) hs' hd ne hf hu wit cap dom star
      have st : State G K a w A H q x (Fin.last n) :=
        { two := by omega
          last := Fin.le_last
          right := hs'
          down := hd
          ne := ne
          union := by rw [eq]; exact hu
          wit := wit
          w0 := hw
          wq := fun _ => rfl
          x1 := x1
          A0 := fun i => (rows i).1
          A1 := fun i => (rows i).2.1
          eA := hA
          sum := tot
          eh := fun _ => rfl
          row := row
          freq := hf
          dom := dom K eq.le }
      exact ⟨0,by omega,univ,by simp,K,by omega,st.cover⟩
    rw [show t = n+1 by omega]
    intro G hu ne hd _
    refine ⟨0,by simp,univ,by simp,fun _ => 0,by simp,?_⟩
    intro i B hB
    choose X hx using ne
    have hh := hu (Function.update X i B) (fun j => by
      by_cases he : j = i
      · subst j; simpa
      simpa [he] using hx j)
    have le : B ⊆ univ.biUnion (Function.update X i B) :=
      fun x h => mem_biUnion.mpr ⟨i,mem_univ _,by simpa⟩
    exact mem_ball.mpr ((card_le_card inter_subset_left).trans
      ((card_le_card le).trans (hh.trans (by omega))))

end Unequal
