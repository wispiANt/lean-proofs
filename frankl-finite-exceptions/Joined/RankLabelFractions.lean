module

public import Joined.MovedSliceTV
public import Joined.Window.Ranks

@[expose] public section

open Finset Window
open scoped Pointwise

namespace WindowRanks

private theorem tagged_rank_card_eq {a : Parameters} (b : Split a) (j : ℤ) (x y : Fin a.n)
    (hxy : x.val < b.m ↔ y.val < b.m) :
    ((b.rank j).filter (fun X => x ∈ X)).card =
      ((b.rank j).filter (fun X => y ∈ X)).card := by
  classical
  let σ := Equiv.swap x y
  have hσ : σ ∈ Last.sides a.n b.m := by
    intro z
    simp only [σ,Equiv.swap_apply_def]
    split
    · subst z; exact hxy.symm
    · split
      · subst z; exact hxy
      · rfl
  have hrank (X : Row a.n) (hX : X ∈ b.rank j) : σ • X ∈ b.rank j := by
    obtain ⟨hd,hj⟩ := mem_filter.mp hX
    refine mem_filter.mpr ⟨mem_slice.mpr ((Last.card_smul' σ X).trans (mem_slice.mp hd)),?_⟩
    change (((σ • X) ∩ Last.inside a.n b.m).card : ℤ) - b.K = j
    rw [Last.smul_inter_inside hσ,Last.card_smul']
    exact hj
  refine card_bij' (fun X _ => σ • X) (fun X _ => σ • X) ?_ ?_ ?_ ?_
  · intro X hX
    obtain ⟨hX,hx⟩ := mem_filter.mp hX
    refine mem_filter.mpr ⟨hrank X hX, ?_⟩
    have h : σ x ∈ σ • X := Last.mem_smul'.mpr hx
    rw [show σ x = y from Equiv.swap_apply_left x y] at h
    exact h
  · intro X hX
    obtain ⟨hX,hy⟩ := mem_filter.mp hX
    refine mem_filter.mpr ⟨hrank X hX, ?_⟩
    have h : σ y ∈ σ • X := Last.mem_smul'.mpr hy
    rw [show σ y = x from Equiv.swap_apply_right x y] at h
    exact h
  · intro X _
    change σ • (σ • X) = X
    rw [← mul_smul]
    simp [σ]
  · intro X _
    change σ • (σ • X) = X
    rw [← mul_smul]
    simp [σ]

private theorem tagged_rank_card_on_part {a : Parameters} (b : Split a) (j : ℤ)
    (G : Row a.n) (d : ℕ) (x : Fin a.n)
    (hpart : ∀ y ∈ G, y.val < b.m ↔ x.val < b.m)
    (hSize : ∀ X ∈ b.rank j, (X ∩ G).card = d) :
    G.card * ((b.rank j).filter (fun X => x ∈ X)).card = d * (b.rank j).card := by
  classical
  let S := b.rank j
  have hrow (X : Row a.n) (hX : X ∈ S) :
      (G.bipartiteAbove (fun (Z : Row a.n) y => y ∈ Z) X).card = d := by
    have he : G.bipartiteAbove (fun (Z : Row a.n) y => y ∈ Z) X = X ∩ G := by
      ext y
      simp [Finset.bipartiteAbove, and_comm]
    exact (congrArg Finset.card he).trans (hSize X hX)
  have hlabel (y : Fin a.n) (hy : y ∈ G) :
      (S.bipartiteBelow (fun (Z : Row a.n) x => x ∈ Z) y).card =
        (S.filter (fun X => x ∈ X)).card := tagged_rank_card_eq b j y x (hpart y hy)
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := S) (t := G) (fun (X : Row a.n) y => y ∈ X)
  rw [sum_congr rfl hrow, sum_congr rfl hlabel, sum_const, sum_const] at h
  simpa [Nat.mul_comm] using h.symm

/-- Uniform rank rows hit each inside label with the inside sampling
fraction. The counting identity includes an empty rank. -/
theorem inside_rank_label_fraction {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (k l : ℕ) (hd : k+l = a.d) (x : Fin a.n) (hx : x.val < b.m) :
    b.m * ((b.rank ((k : ℤ) - b.K)).filter (fun X => x ∈ X)).card =
      k * (b.rank ((k : ℤ) - b.K)).card := by
  have h := tagged_rank_card_on_part b ((k : ℤ) - b.K) (initialSegment a.n b.m) k x
    (fun y hy => iff_of_true (mem_initialSegment.mp hy) hx) (fun X hX => by
      have ho := (mem_filter.mp hX).2
      change (((X ∩ initialSegment a.n b.m).card : ℤ) - b.K) = (k : ℤ) - b.K at ho
      omega)
  simpa only [card_initialSegment hm] using h

/-- Uniform rank rows hit each outside label with the outside sampling
fraction. -/
theorem outside_rank_label_fraction {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (k l : ℕ) (hd : k+l = a.d) (x : Fin a.n) (hx : b.m ≤ x.val) :
    b.N * ((b.rank ((k : ℤ) - b.K)).filter (fun X => x ∈ X)).card =
      l * (b.rank ((k : ℤ) - b.K)).card := by
  let I := initialSegment a.n b.m
  have h := tagged_rank_card_on_part b ((k : ℤ) - b.K) Iᶜ l x
    (fun y hy => iff_of_false (fun h => mem_compl.mp hy (mem_initialSegment.mpr h)) (not_lt.mpr hx))
    (fun X hX => by
      obtain ⟨hXd,hXk⟩ := mem_filter.mp hX
      have hcard := mem_slice.mp hXd
      have hpart := card_sdiff_add_card_inter X I
      have he : X ∩ Iᶜ = X \ I := by ext z; simp
      rw [he]
      change (((X ∩ I).card : ℤ) - b.K) = (k : ℤ) - b.K at hXk
      omega)
  simpa only [I, card_compl, Fintype.card_fin, card_initialSegment hm, Split.N] using h

/-- Quantitative shift comparison at any fixed feasible two-part size.
The discrepancy is paid only by the probability of hitting a moved label. -/
theorem rank_density_move_error {a : Parameters} (m K b k l : ℕ)
    (hcut : m+b ≤ a.n) (hm : 0 < m+b) (hN : m < a.n) (hd : k+l = a.d)
    (D : Family a.n)
    (hne : (((⟨m,K⟩ : Split a).rank ((k : ℤ)-K)).filter fun X =>
      Disjoint X (initialSegment a.n (m+b) \ initialSegment a.n m)).Nonempty) :
    |(⟨m,K⟩ : Split a).p D ((k : ℤ)-K) - (⟨m+b,K⟩ : Split a).p D ((k : ℤ)-K)| ≤
      (b : ℝ) * ((l : ℝ) / (a.n-m : ℕ) + (k : ℝ) / (m+b)) := by
  let p : Split a := ⟨m,K⟩
  let q : Split a := ⟨m+b,K⟩
  let j : ℤ := (k : ℤ)-K
  let B := initialSegment a.n (m+b) \ initialSegment a.n m
  have hCommon := ranks_agree_avoiding_moved (a := a) m K b j
  have hcomp := density_error_of_common_avoidance (p.rank j) (q.rank j) B hCommon hne (· ∈ D)
  have hB : B.card = b := by
    have hsub : initialSegment a.n m ⊆ initialSegment a.n (m+b) :=
      fun x hx => mem_initialSegment.mpr ((mem_initialSegment.mp hx).trans_le (Nat.le_add_right _ _))
    unfold B
    rw [card_sdiff_of_subset hsub, card_initialSegment hcut, card_initialSegment (show m ≤ a.n by omega)]
    omega
  have hpj : (0 : ℝ) < (p.rank j).card := by
    have hnp : (p.rank j).Nonempty := hne.mono (filter_subset _ _)
    exact_mod_cast hnp.card_pos
  have hqj : (0 : ℝ) < (q.rank j).card := by
    have hn := hne
    rw [hCommon] at hn
    exact_mod_cast (hn.mono (filter_subset _ _)).card_pos
  have hN' : (0 : ℝ) < p.N := by change (0 : ℝ) < ((a.n-m : ℕ) : ℝ); exact_mod_cast Nat.sub_pos_of_lt hN
  have hm' : (0 : ℝ) < q.m := by exact_mod_cast hm
  have hcount₁ (x : Fin a.n) (hx : x ∈ B) :
      (((p.rank j).filter (fun X => x ∈ X)).card : ℝ) = (l : ℝ) / p.N * (p.rank j).card := by
    have hh := outside_rank_label_fraction p (by dsimp [p]; omega) k l hd x
      (by simpa [p,mem_initialSegment] using (mem_sdiff.mp hx).2)
    change p.N * ((p.rank j).filter (fun X => x ∈ X)).card = l * (p.rank j).card at hh
    have hh' : (p.N : ℝ) * ((p.rank j).filter (fun X => x ∈ X)).card = l * (p.rank j).card := by
      exact_mod_cast hh
    apply mul_left_cancel₀ hN'.ne'
    rw [← mul_assoc]
    have hcancel : (p.N : ℝ) * ((l : ℝ) / p.N) = l := by field_simp
    rwa [hcancel]
  have hcount₂ (x : Fin a.n) (hx : x ∈ B) :
      (((q.rank j).filter (fun X => x ∈ X)).card : ℝ) = (k : ℝ) / q.m * (q.rank j).card := by
    have hh := inside_rank_label_fraction q hcut k l hd x (mem_initialSegment.mp (mem_sdiff.mp hx).1)
    change q.m * ((q.rank j).filter (fun X => x ∈ X)).card = k * (q.rank j).card at hh
    have hh' : (q.m : ℝ) * ((q.rank j).filter (fun X => x ∈ X)).card = k * (q.rank j).card := by
      exact_mod_cast hh
    apply mul_left_cancel₀ hm'.ne'
    rw [← mul_assoc]
    have hcancel : (q.m : ℝ) * ((k : ℝ) / q.m) = k := by field_simp
    rwa [hcancel]
  rw [sum_congr rfl hcount₁, sum_congr rfl hcount₂, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, hB, ← mul_assoc, ← mul_assoc,
    mul_div_cancel_right₀ _ hpj.ne', mul_div_cancel_right₀ _ hqj.ne', ← mul_add] at hcomp
  simpa [Split.p, density, filter_mem_eq_inter, p, q, j, Split.N] using hcomp

end WindowRanks
