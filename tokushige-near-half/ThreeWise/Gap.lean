module

public import ThreeWise.Budget

@[expose] public section

open Finset
namespace ThreeWise
variable {n u a b c m r : ℕ} {E F G : Family n} {p : Fin n}

structure Peak (E : Family n) (d a : ℕ) : Prop where
  cap : Cap E d a
  attained : ∃ X ∈ E, X.card = a ∧ Sparse d X

theorem peak_exists (he : ∅ ∈ E) (d : ℕ) : ∃ a, Peak E d a := by
  classical
  have h0 : Sparse d (∅ : Finset (Fin n)) := by
    intro h hp _
    simpa using hp
  obtain ⟨X,hx,hm⟩ := exists_max_image (E.filter (Sparse d)) Finset.card
    ⟨∅,mem_filter.mpr ⟨he,h0⟩⟩
  exact ⟨X.card,fun Y hy hs => hm Y (mem_filter.mpr ⟨hy,hs⟩),
    X,(mem_filter.mp hx).1,rfl,(mem_filter.mp hx).2⟩

theorem Peak.mono (h : Peak E 4 a) (h' : Peak E 3 b) : a ≤ b := by
  obtain ⟨X,hx,rfl,hs⟩ := h.attained
  exact h'.cap X hx (fun i hi hn => by have := hs i hi hn; omega)

theorem Peak.small {d : ℕ} (h : Peak E d a) (he : Right E) (hl : Rare E p)
    (hd : d ≤ 4) : Small E p d a := by
  obtain ⟨X,hx,rfl,hs⟩ := h.attained
  exact ⟨he,hl,h.cap,hd,sparse_rank (Nat.zero_lt_of_lt p.isLt) hs⟩

theorem peak_sum (he : Peak E 3 a) (hf : Peak F 3 b) (hg : Peak G 3 c)
    (hc : Prefix u E F G) : a+b+c ≤ u := by
  obtain ⟨X,hx,rfl,sx⟩ := he.attained
  obtain ⟨Y,hy,rfl,sy⟩ := hf.attained
  obtain ⟨Z,hz,rfl,sz⟩ := hg.attained
  obtain ⟨h,hn,ht⟩ := hc X hx Y hy Z hz
  by_cases hp : 0 < h
  · have := sx h hp hn
    have := sy h hp hn
    have := sz h hp hn
    have := card_sdiff_add_card_inter X (suffix n h)
    have := card_sdiff_add_card_inter Y (suffix n h)
    have := card_sdiff_add_card_inter Z (suffix n h)
    omega
  have hh := card_eq_zero.mp ((card_suffix hn).trans (by omega : h = 0))
  rw [hh] at ht
  simp only [sdiff_empty] at ht
  omega

private theorem improved (hf : Peak F 3 b) (hg : Peak G 3 c)
    (hc : Prefix (a+b+c) E F G) (ha : a ≤ 3) : Cap E 2 a := by
  obtain ⟨Y,hy,rfl,sy⟩ := hf.attained
  obtain ⟨Z,hz,rfl,sz⟩ := hg.attained
  intro X hx sx
  obtain ⟨h,hn,ht⟩ := hc X hx Y hy Z hz
  by_cases hp : 0 < h
  · have := sx h hp hn
    have := sy h hp hn
    have := sz h hp hn
    have := card_sdiff_add_card_inter X (suffix n h)
    have := card_sdiff_add_card_inter Y (suffix n h)
    have := card_sdiff_add_card_inter Z (suffix n h)
    omega
  have hh := card_eq_zero.mp ((card_suffix hn).trans (by omega : h = 0))
  rw [hh] at ht
  simp only [sdiff_empty] at ht
  omega

private theorem step_factor (hm : 0 < m) (hn : m < n) : z n (m+1) ≤ 2*z n m := by
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  apply le_of_mul_le_mul_right _ (by linarith : 0 < (m:ℝ))
  linarith only [z_step (by omega) hn,mul_nonneg (z_nonneg n m) (sub_nonneg.mpr h1)]

private theorem complete_three (hu : u < n)
    (he : Small E p 3 a) (hf : Small F p 3 b) (hg : Small G p 3 c)
    (hmax : ∀ i, i ≤ p) (hp : M n u ≤ E.card*F.card*G.card) : u ≤ a+b+c := by
  by_contra! hs
  let m := min a (min b c)
  have hm : 0 < m := budget_pos hu hs he (Or.inl rfl) hf hg hmax hp
  have ht := prod_le (z_nonneg _ _) (relative_nn _ _) (relative_nn _ _) (relative_nn _ _)
    (budget hu hs (m := m) rfl hp) (he.bound hmax (m := m) (by unfold m; omega))
    (hf.bound hmax (m := m) (by unfold m; omega)) (hg.bound hmax (by unfold m; omega))
  have hnn := (relative_nn _ _).trans (he.bound hmax (m := m) (by unfold m; omega))
  have hq := step_factor hm (show m < n by unfold m; omega)
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hnn) (sq_nonneg (W 3 (z n m)))
  exact (scalar33 _).not_ge (ht.trans hh)

private theorem tight (hu : u < n) (hs : r+b+c = u)
    (he : Small E p 4 a) (hf : Small F p 3 b) (hg : Small G p 3 c)
    (h2 : b ≤ 3 → Cap F 2 b) (h3 : c ≤ 3 → Cap G 2 c)
    (hmax : ∀ i, i ≤ p) (hp : M n u ≤ E.card*F.card*G.card) : r ≤ a := by
  by_contra! hr
  have hsum : a+b+c < u := by omega
  let m := min a (min b c)
  have hm : 0 < m := budget_pos hu hsum he (Or.inr rfl) hf hg hmax hp
  have ha : m ≤ a := by unfold m; omega
  have hb : m ≤ b := by unfold m; omega
  have hc : m ≤ c := by unfold m; omega
  have hn : m < n := by omega
  have hA := he.bound hmax ha
  have hnn := (relative_nn _ _).trans hA
  have hq := step_factor hm hn
  have h (Q : ℝ) (f : relative F b ≤ Q) (g : relative G c ≤ Q) :=
    prod_le (z_nonneg _ _) (relative_nn _ _) (relative_nn _ _) (relative_nn _ _)
      (budget hu hsum (m := m) rfl hp) hA f g
  by_cases hm4 : 4 ≤ m
  · have h4 : (4:ℝ) ≤ m := by exact_mod_cast hm4
    have hq' : z n (m+1) ≤ 5/4*z n m := by
      apply le_of_mul_le_mul_right _ (by linarith : 0 < (m:ℝ))
      linarith only [z_step (by omega) hn,mul_nonneg (z_nonneg n m) (sub_nonneg.mpr h4)]
    have hh := h _ (hf.bound hmax hb) (hg.bound hmax hc)
    exact (scalar43 _).not_ge (hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hq' hnn) (sq_nonneg _)))
  have bound {D : Family n} {i : ℕ} (hi : m ≤ i) (hd : Small D p 3 i)
      (ht : i ≤ 3 → Cap D 2 i) :
      relative D i ≤ max (W 2 (z n m)) (W 3 (z n (m+1))) := by
    by_cases hle : i ≤ 3
    · have hh : Small D p 2 i := ⟨hd.right,hd.rare,ht hle,by decide,by have := hd.rank; omega⟩
      exact (hh.bound hmax hi).trans (le_max_left _ _)
    exact (hd.bound hmax (by omega)).trans (le_max_right _ _)
  have hh := h _ (bound hb hf h2) (bound hc hg h3)
  rcases le_total (W 2 (z n m)) (W 3 (z n (m+1))) with heq|heq
  · rw [max_eq_right heq] at hh
    exact (scalar_shift (z_nonneg _ _) hq (z_lt hn)).not_ge hh
  rw [max_eq_left heq] at hh
  exact (scalar42 _).not_ge (hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hq hnn) (sq_nonneg _)))


private theorem close_gap (hu : u < n) (hc : Cross u E F G)
    (he : Right E) (hf : Right F) (hg : Right G)
    (le : Rare E p) (lf : Rare F p) (lg : Rare G p)
    (hmax : ∀ i, i ≤ p) (hp : M n u ≤ E.card*F.card*G.card)
    (pe : Peak E 3 a) (pf : Peak F 3 b) (pg : Peak G 3 c)
    (qe : Peak E 4 r) : a = r := by
  have hE := pe.small he le (by decide)
  have hF := pf.small hf lf (by decide)
  have hG := pg.small hg lg (by decide)
  have eq := le_antisymm (peak_sum pe pf pg (prefix_of_right he hf hg hc))
    (complete_three hu hE hF hG hmax hp)
  have eq' : b+c+a = u := by omega
  have eq'' : c+a+b = u := by omega
  refine le_antisymm (tight hu eq (qe.small he le (by decide)) hF hG ?_ ?_ hmax hp)
    (qe.mono pe)
  · exact improved pg pe (prefix_of_right hf hg he (eq'.symm ▸ hc.rotate))
  · exact improved pe pf (prefix_of_right hg he hf (eq''.symm ▸ hc.rotate.rotate))

/-- Sections 3–5, without assuming the existence, budget, or size of witnesses. -/
theorem rare_case (hu : u < n) (hc : Cross u E F G)
    (he : Right E) (hf : Right F) (hg : Right G)
    (e0 : ∅ ∈ E) (f0 : ∅ ∈ F) (g0 : ∅ ∈ G)
    (le : Rare E p) (lf : Rare F p) (lg : Rare G p)
    (hmax : ∀ i, i ≤ p) (hp : M n u ≤ E.card*F.card*G.card) :
    E.card*F.card*G.card = M n u ∧ Canonical u E F G ∧
    ∃ x y z, x+y+z = u ∧ E = ball univ x ∧ F = ball univ y ∧ G = ball univ z := by
  obtain ⟨a,pe⟩ := peak_exists e0 3
  obtain ⟨b,pf⟩ := peak_exists f0 3
  obtain ⟨c,pg⟩ := peak_exists g0 3
  obtain ⟨i,qe⟩ := peak_exists e0 4
  obtain ⟨j,qf⟩ := peak_exists f0 4
  obtain ⟨k,qg⟩ := peak_exists g0 4
  have ea := close_gap hu hc he hf hg le lf lg hmax hp pe pf pg qe
  have eb := close_gap hu hc.rotate hf hg he lf lg le hmax
    (by simpa [mul_comm,mul_left_comm,mul_assoc] using hp) pf pg pe qf
  have ec := close_gap hu hc.rotate.rotate hg he hf lg le lf hmax
    (by simpa [mul_comm,mul_left_comm,mul_assoc] using hp) pg pe pf qg
  have hs := le_antisymm (peak_sum pe pf pg (prefix_of_right he hf hg hc))
    (complete_three hu (pe.small he le (by decide)) (pf.small hf lf (by decide))
      (pg.small hg lg (by decide)) hmax hp)
  obtain ⟨X,hx,ex,sx⟩ := qe.attained
  obtain ⟨Y,hy,ey,sy⟩ := qf.attained
  obtain ⟨Z,hz,ez,sz⟩ := qg.attained
  have hsum : X.card+Y.card+Z.card = u := by omega
  obtain ⟨e,c,v⟩ := light_sparse_case hu he hf hg (light_of_degree he hmax le)
    (light_of_degree hf hmax lf) (light_of_degree hg hmax lg) hc hx hy hz sx sy sz hsum hp
  exact ⟨e,c,_,_,_,hsum,v⟩

end ThreeWise
