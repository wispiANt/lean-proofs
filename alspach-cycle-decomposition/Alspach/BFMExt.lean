module

public import Alspach.BFMGamma

@[expose] public section

/-!
# BFM, part 3: inserting two columns (BFM Lemma 1)

For `α = m + 3` the columns `m + 1, m + 2` are "new" and `0..m` are "old". Given colours `oA, oB`
on the old part and a wrap colouring `W : ZMod k → Bool` (the colour of the reduced graph's wrap
edge in row `j`), `extA, extB` colour the new columns by BFM's rule (proof of Lemma 1):
`{(m+1, j), (m+1, j+1)}` and `{(m+2, j), (m+2, j+1)}` get `!W (j + 1)`,
`{(m, j), (m+1, j)}` gets `W j`, `{(m+1, j), (m+2, j)}` gets `W (j + 1)`,
`{(m+2, j), (0, j + c)}` gets `W j`.
`extHD` turns this into an `HD` once the old part has two edges of each colour at every vertex
and is connected in each colour (`hold`); both colours of `W` must occur (property P).

* `lemma1`: an `HD` of `Γ(m+1, k, c)` gives one of `Γ(m+3, k, c)` (old part = reduced graph).
* `exceptionHD`: `Γ(3, k, ±1)` (the circulant `⟨{1, 3}⟩_{3k}`), whose reduced graph is a double
  cycle; this case is missing from BFM's list of non-simple reductions and is done here directly.
-/

namespace Alspach
namespace BFM

theorem bnot_eq_of_ne {x b : Bool} (h : x ≠ b) : (!x) = b := by
  cases x <;> cases b <;> simp_all

section Ext

variable {m k : ℕ} [NeZero k] (c : ZMod k)

def vL (m : ℕ) (j : ZMod k) : Vx (m + 3) k := (⟨m, by omega⟩, j)
def vP (m : ℕ) (j : ZMod k) : Vx (m + 3) k := (⟨m + 1, by omega⟩, j)
def vQ (m : ℕ) (j : ZMod k) : Vx (m + 3) k := (⟨m + 2, by omega⟩, j)
def v0 (m : ℕ) (j : ZMod k) : Vx (m + 3) k := (⟨0, by omega⟩, j)

def extA (oA : Vx (m + 3) k → Bool) (W : ZMod k → Bool) (v : Vx (m + 3) k) : Bool :=
  if v.1.val < m + 1 then oA v else !W (v.2 + 1)

def extB (oB : Vx (m + 3) k → Bool) (W : ZMod k → Bool) (v : Vx (m + 3) k) : Bool :=
  if v.1.val < m then oB v else if v.1.val = m + 1 then W (v.2 + 1) else W v.2

variable {c}

theorem B_vL (j : ZMod k) : B c (vL m j) = vP m j := B_lt' c m (by omega) (by omega) j
theorem B_vP (j : ZMod k) : B c (vP m j) = vQ m j := B_lt' c (m + 1) (by omega) (by omega) j
theorem B_vQ (j : ZMod k) : B c (vQ m j) = v0 m (j + c) :=
  B_last' c (m + 2) (by omega) (by omega) j
theorem Bi_vP (j : ZMod k) : Bi c (vP m j) = vL m j := Bi_succ c m (by omega) j
theorem Bi_vQ (j : ZMod k) : Bi c (vQ m j) = vP m j := Bi_succ c (m + 1) (by omega) j
theorem Bi_v0 (j : ZMod k) : Bi c (v0 m j) = vQ m (j - c) := by
  unfold v0
  rw [Bi_zero' (α := m + 3) c (by omega)]
  exact vx_ext _ _ (by omega) rfl

variable (oA oB : Vx (m + 3) k → Bool) (W : ZMod k → Bool)

theorem extA_old (v : Vx (m + 3) k) (hv : v.1.val < m + 1) : extA oA W v = oA v := by
  unfold extA; rw [if_pos hv]
theorem extA_vP (j : ZMod k) : extA oA W (vP m j) = !W (j + 1) := by simp [extA, vP]
theorem extA_vQ (j : ZMod k) : extA oA W (vQ m j) = !W (j + 1) := by simp [extA, vQ]
theorem extB_vL (j : ZMod k) : extB oB W (vL m j) = W j := by simp [extB, vL]
theorem extB_vP (j : ZMod k) : extB oB W (vP m j) = W (j + 1) := by simp [extB, vP]
theorem extB_vQ (j : ZMod k) : extB oB W (vQ m j) = W j := by simp [extB, vQ]

theorem ext_LP {b : Bool} {j : ZMod k} (h : W j = b) :
    Reach c (extA oA W) (extB oB W) b (vL m j) (vP m j) := by
  have := reach_B (c := c) (cA := extA oA W) (vL m j)
    (show extB oB W (vL m j) = b by rw [extB_vL]; exact h)
  rwa [B_vL] at this

theorem ext_PQ {b : Bool} {j : ZMod k} (h : W (j + 1) = b) :
    Reach c (extA oA W) (extB oB W) b (vP m j) (vQ m j) := by
  have := reach_B (c := c) (cA := extA oA W) (vP m j)
    (show extB oB W (vP m j) = b by rw [extB_vP]; exact h)
  rwa [B_vP] at this

theorem ext_Q0 {b : Bool} {j : ZMod k} (h : W j = b) :
    Reach c (extA oA W) (extB oB W) b (vQ m j) (v0 m (j + c)) := by
  have := reach_B (c := c) (cA := extA oA W) (vQ m j)
    (show extB oB W (vQ m j) = b by rw [extB_vQ]; exact h)
  rwa [B_vQ] at this

theorem ext_PP {b : Bool} {j : ZMod k} (h : W (j + 1) ≠ b) :
    Reach c (extA oA W) (extB oB W) b (vP m j) (vP m (j + 1)) :=
  reach_A (c := c) (cB := extB oB W) (vP m j)
    (show extA oA W (vP m j) = b by rw [extA_vP]; exact bnot_eq_of_ne h)

theorem ext_QQ {b : Bool} {j : ZMod k} (h : W (j + 1) ≠ b) :
    Reach c (extA oA W) (extB oB W) b (vQ m j) (vQ m (j + 1)) :=
  reach_A (c := c) (cB := extB oB W) (vQ m j)
    (show extA oA W (vQ m j) = b by rw [extA_vQ]; exact bnot_eq_of_ne h)

/-- Within a row band, `(m+1, j)` and `(m+2, j)` are joined in each colour (zig-zag of BFM's
replacement path). -/
theorem ext_PQ_all {b : Bool} (hW : ∃ j0, W j0 = b) (j : ZMod k) :
    Reach c (extA oA W) (extB oB W) b (vP m j) (vQ m j) := by
  have key : ∀ t : ℕ, ∀ j : ZMod k, W (j + ((t + 1 : ℕ) : ZMod k)) = b →
      Reach c (extA oA W) (extB oB W) b (vP m j) (vQ m j) := by
    intro t
    induction t with
    | zero =>
      intro j h
      exact ext_PQ oA oB W (by simpa using h)
    | succ t ih =>
      intro j h
      by_cases h1 : W (j + 1) = b
      · exact ext_PQ oA oB W h1
      · have h2 := ih (j + 1) (by rw [← h]; congr 1; push_cast; ring)
        exact ((ext_PP oA oB W h1).trans h2).trans (ext_QQ oA oB W h1).symm'
  obtain ⟨j0, h0⟩ := hW
  apply key (j0 - j - 1).val j
  rw [← h0]
  congr 1
  simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  ring

theorem ext_P_old {b : Bool} (hW : ∃ j0, W j0 = b) (j : ZMod k) :
    ∃ u : Vx (m + 3) k, u.1.val < m + 1 ∧
      Reach c (extA oA W) (extB oB W) b (vP m j) u := by
  have key : ∀ t : ℕ, ∀ j : ZMod k, W (j - (t : ZMod k)) = b →
      ∃ u : Vx (m + 3) k, u.1.val < m + 1 ∧
        Reach c (extA oA W) (extB oB W) b (vP m j) u := by
    intro t
    induction t with
    | zero =>
      intro j h
      exact ⟨vL m j, by simp [vL], (ext_LP oA oB W (by simpa using h)).symm'⟩
    | succ t ih =>
      intro j h
      by_cases h1 : W j = b
      · exact ⟨vL m j, by simp [vL], (ext_LP oA oB W h1).symm'⟩
      · obtain ⟨u, hu, hr⟩ := ih (j - 1) (by rw [← h]; congr 1; push_cast; ring)
        refine ⟨u, hu, Relation.ReflTransGen.trans ?_ hr⟩
        have h2 := ext_PP (c := c) oA oB W (j := j - 1) (b := b) (by rw [sub_add_cancel]; exact h1)
        rw [sub_add_cancel] at h2
        exact h2.symm'
  obtain ⟨j0, h0⟩ := hW
  apply key (j - j0).val j
  rw [← h0]
  congr 1
  simp only [ZMod.natCast_zmod_val]
  ring

theorem ext_new_old {b : Bool} (hW : ∃ j0, W j0 = b) (v : Vx (m + 3) k)
    (hv : m + 1 ≤ v.1.val) :
    ∃ u : Vx (m + 3) k, u.1.val < m + 1 ∧ Reach c (extA oA W) (extB oB W) b v u := by
  obtain ⟨⟨a, ha⟩, j⟩ := v
  have hv' : m + 1 ≤ a := hv
  rcases (show a = m + 1 ∨ a = m + 2 by omega) with rfl | rfl
  · exact ext_P_old oA oB W hW j
  · obtain ⟨u, hu, hr⟩ := ext_P_old oA oB W hW j
    exact ⟨u, hu, (ext_PQ_all oA oB W hW j).symm'.trans hr⟩

/-- BFM's replacement path: the old wrap edge `{(m, j), (0, j + c)}` of colour `W j` becomes a
path of that colour through the new columns. -/
theorem ext_link {b : Bool} (hW : ∃ j0, W j0 = b) {j : ZMod k} (h : W j = b) :
    Reach c (extA oA W) (extB oB W) b (vL m j) (v0 m (j + c)) :=
  ((ext_LP oA oB W h).trans (ext_PQ_all oA oB W hW j)).trans (ext_Q0 oA oB W h)

/-- The extended colouring is a Hamilton decomposition with property P, given degrees and
connectivity on the old part. -/
def extHD (hW : ∀ b, ∃ j, W j = b)
    (hdeg : ∀ v : Vx (m + 3) k, v.1.val < m + 1 →
      [extA oA W v, extA oA W (Ai v), extB oB W v, extB oB W (Bi c v)].count true = 2)
    (hold : ∀ b, ∀ u v : Vx (m + 3) k, u.1.val < m + 1 → v.1.val < m + 1 →
      Reach c (extA oA W) (extB oB W) b u v) : HD (m + 3) k c where
  cA := extA oA W
  cB := extB oB W
  deg := by
    intro v
    by_cases hv : v.1.val < m + 1
    · exact hdeg v hv
    · obtain ⟨⟨a, ha⟩, j⟩ := v
      have hv' : ¬ a < m + 1 := hv
      rcases (show a = m + 1 ∨ a = m + 2 by omega) with rfl | rfl
      · show [extA oA W (vP m j), extA oA W (Ai (vP m j)), extB oB W (vP m j),
          extB oB W (Bi c (vP m j))].count true = 2
        rw [Bi_vP, extB_vL, extB_vP, extA_vP]
        show [!W (j + 1), extA oA W (vP m (j - 1)), W (j + 1), W j].count true = 2
        rw [extA_vP, sub_add_cancel]
        cases W (j + 1) <;> cases W j <;> decide
      · show [extA oA W (vQ m j), extA oA W (Ai (vQ m j)), extB oB W (vQ m j),
          extB oB W (Bi c (vQ m j))].count true = 2
        rw [Bi_vQ, extB_vP, extB_vQ, extA_vQ]
        show [!W (j + 1), extA oA W (vQ m (j - 1)), W j, W (j + 1)].count true = 2
        rw [extA_vQ, sub_add_cancel]
        cases W (j + 1) <;> cases W j <;> decide
  conn := by
    intro b u v
    have hW' := hW b
    have hu : ∃ u', u'.1.val < m + 1 ∧ Reach c (extA oA W) (extB oB W) b u u' := by
      by_cases h : u.1.val < m + 1
      · exact ⟨u, h, Relation.ReflTransGen.refl⟩
      · exact ext_new_old oA oB W hW' u (by omega)
    have hv : ∃ v', v'.1.val < m + 1 ∧ Reach c (extA oA W) (extB oB W) b v v' := by
      by_cases h : v.1.val < m + 1
      · exact ⟨v, h, Relation.ReflTransGen.refl⟩
      · exact ext_new_old oA oB W hW' v (by omega)
    obtain ⟨u', hu1, hu2⟩ := hu
    obtain ⟨v', hv1, hv2⟩ := hv
    exact (hu2.trans (hold b u' v' hu1 hv1)).trans hv2.symm'
  wrap := by
    intro b
    obtain ⟨j, hj⟩ := hW b
    exact ⟨vQ m j, by simp [vQ], by rw [extB_vQ]; exact hj⟩

end Ext

section Lemma1

variable {m k : ℕ} [NeZero k] {c : ZMod k}

def proj (v : Vx (m + 3) k) : Vx (m + 1) k := (⟨min v.1.val m, by omega⟩, v.2)
def incl (y : Vx (m + 1) k) : Vx (m + 3) k := (⟨y.1.val, by have := y.1.isLt; omega⟩, y.2)

theorem incl_mk (a : ℕ) (ha : a < m + 1) (j : ZMod k) :
    incl ((⟨a, ha⟩ : Fin (m + 1)), j) = ((⟨a, by omega⟩ : Fin (m + 3)), j) := rfl

theorem incl_lt (y : Vx (m + 1) k) : (incl y).1.val < m + 1 := y.1.isLt

theorem proj_incl (y : Vx (m + 1) k) : proj (incl y) = y := by
  obtain ⟨⟨a, ha⟩, j⟩ := y
  exact vx_ext _ _ (by show min a m = a; omega) rfl

theorem incl_proj (v : Vx (m + 3) k) (hv : v.1.val < m + 1) : incl (proj v) = v := by
  obtain ⟨⟨a, ha⟩, j⟩ := v
  have hv' : a < m + 1 := hv
  exact vx_ext _ _ (by show min a m = a; omega) rfl

/-- Lemma 1's colouring: the reduced decomposition on the old part, its wrap colours as `W`. -/
def l1A (H : HD (m + 1) k c) (v : Vx (m + 3) k) : Bool := H.cA (proj v)
def l1B (H : HD (m + 1) k c) (v : Vx (m + 3) k) : Bool := H.cB (proj v)
def l1W (H : HD (m + 1) k c) (j : ZMod k) : Bool := H.cB (⟨m, by omega⟩, j)

variable (H : HD (m + 1) k c)

theorem l1_hW : ∀ b, ∃ j, l1W H j = b := by
  intro b
  obtain ⟨⟨⟨a, ha⟩, j⟩, h1, h2⟩ := H.wrap b
  refine ⟨j, ?_⟩
  have h1' : a + 1 = m + 1 := h1
  unfold l1W
  rw [← h2]
  congr 1
  exact vx_ext _ _ (by omega) rfl

theorem l1_E1 (v : Vx (m + 3) k) (hv : v.1.val < m + 1) :
    extA (l1A H) (l1W H) v = H.cA (proj v) := by
  rw [extA_old _ _ v hv]; rfl

theorem l1_E2 (v : Vx (m + 3) k) (hv : v.1.val < m + 1) :
    extA (l1A H) (l1W H) (Ai v) = H.cA (Ai (proj v)) := by
  rw [extA_old _ _ (Ai v) hv]; rfl

theorem l1_E3 (v : Vx (m + 3) k) (hv : v.1.val < m + 1) :
    extB (l1B H) (l1W H) v = H.cB (proj v) := by
  obtain ⟨⟨a, ha⟩, j⟩ := v
  have hv' : a < m + 1 := hv
  by_cases h : a < m
  · show (if a < m then _ else _) = _
    rw [if_pos h]; rfl
  · show (if a < m then _ else if a = m + 1 then _ else _) = _
    rw [if_neg h, if_neg (show ¬ a = m + 1 by omega)]
    unfold l1W
    congr 1
    exact vx_ext _ _ (by show m = min a m; omega) rfl

theorem l1_E4 (v : Vx (m + 3) k) (hv : v.1.val < m + 1) :
    extB (l1B H) (l1W H) (Bi c v) = H.cB (Bi c (proj v)) := by
  obtain ⟨⟨a, ha⟩, j⟩ := v
  have hv' : a < m + 1 := hv
  rcases a with _ | a
  · have e1 : proj ((⟨0, ha⟩ : Fin (m + 3)), j) = ((⟨0, by omega⟩ : Fin (m + 1)), j) :=
      vx_ext _ _ (by show min 0 m = 0; omega) rfl
    rw [e1, Bi_zero' c ha, Bi_zero' (α := m + 1) c (by omega)]
    show (if m + 3 - 1 < m then _ else if m + 3 - 1 = m + 1 then _ else _) = _
    rw [if_neg (show ¬ (m + 3 - 1 < m) by omega), if_neg (show ¬ (m + 3 - 1 = m + 1) by omega)]
    unfold l1W
    congr 1
    all_goals exact vx_ext _ _ (by omega) rfl
  · rw [Bi_succ c a ha]
    have e1 : proj ((⟨a + 1, ha⟩ : Fin (m + 3)), j) = ((⟨a + 1, by omega⟩ : Fin (m + 1)), j) :=
      vx_ext _ _ (by show min (a + 1) m = a + 1; omega) rfl
    rw [e1, Bi_succ (α := m + 1) c a (by omega)]
    show (if a < m then _ else _) = _
    rw [if_pos (show a < m by omega)]
    unfold l1B
    congr 1
    exact vx_ext _ _ (by show min a m = a; omega) rfl

theorem l1_deg (v : Vx (m + 3) k) (hv : v.1.val < m + 1) :
    [extA (l1A H) (l1W H) v, extA (l1A H) (l1W H) (Ai v), extB (l1B H) (l1W H) v,
      extB (l1B H) (l1W H) (Bi c v)].count true = 2 := by
  rw [l1_E1 H v hv, l1_E2 H v hv, l1_E3 H v hv, l1_E4 H v hv]
  exact H.deg (proj v)

theorem l1_liftB (b : Bool) (y : Vx (m + 1) k) (h : H.cB y = b) :
    Reach c (extA (l1A H) (l1W H)) (extB (l1B H) (l1W H)) b (incl y) (incl (B c y)) := by
  obtain ⟨⟨a, ha⟩, j⟩ := y
  by_cases h' : a + 1 < m + 1
  · rw [B_lt' c a ha h', incl_mk, incl_mk]
    have hB := reach_B (c := c) (cA := extA (l1A H) (l1W H))
      (((⟨a, by omega⟩ : Fin (m + 3))), j)
      (show extB (l1B H) (l1W H) ((⟨a, by omega⟩ : Fin (m + 3)), j) = b by
        rw [← incl_mk a ha j, l1_E3 H _ (incl_lt _), proj_incl]; exact h)
    rwa [B_lt' (α := m + 3) c a (by omega) (by omega)] at hB
  · have ham : a = m := by omega
    subst ham
    rw [B_last' c _ ha (by omega), incl_mk, incl_mk]
    have hw : l1W H j = b := by
      rw [← h]; unfold l1W; rfl
    exact ext_link (l1A H) (l1B H) (l1W H) ⟨j, hw⟩ hw

theorem l1_lift (b : Bool) {y y' : Vx (m + 1) k} (h : Step c H.cA H.cB b y y') :
    Reach c (extA (l1A H) (l1W H)) (extB (l1B H) (l1W H)) b (incl y) (incl y') := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Relation.ReflTransGen.single (Or.inl ⟨rfl, by
      rw [l1_E1 H _ (incl_lt _), proj_incl]; exact h⟩)
  · exact Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, by
      rw [l1_E1 H _ (incl_lt _), proj_incl]; exact h⟩))
  · exact l1_liftB H b y h
  · exact (l1_liftB H b y' h).symm'

theorem l1_hold (b : Bool) (u v : Vx (m + 3) k) (hu : u.1.val < m + 1) (hv : v.1.val < m + 1) :
    Reach c (extA (l1A H) (l1W H)) (extB (l1B H) (l1W H)) b u v := by
  have key : ∀ y, Reach c H.cA H.cB b (proj u) y →
      Reach c (extA (l1A H) (l1W H)) (extB (l1B H) (l1W H)) b (incl (proj u)) (incl y) := by
    intro y hy
    induction hy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact ih.trans (l1_lift H b hs)
  have h2 := key _ (H.conn b (proj u) (proj v))
  rwa [incl_proj u hu, incl_proj v hv] at h2

/-- **BFM Lemma 1.** A Hamilton decomposition of `Γ(m+1, k, c)` with property P gives one of
`Γ(m+3, k, c)` with property P. -/
def lemma1 : HD (m + 3) k c :=
  extHD (l1A H) (l1B H) (l1W H) (l1_hW H) (l1_deg H) (l1_hold H)

end Lemma1

section Exception

variable {k : ℕ} [NeZero k] {c : ZMod k}

/-- The row of the double edge of the reduced multigraph `Γ(1, k, ±1)`. -/
def exJ (c : ZMod k) : ZMod k := if c = 1 then 0 else c
def exA (c : ZMod k) (v : Vx (0 + 3) k) : Bool := decide (v.2 ≠ exJ c)
def exB (_ : Vx (0 + 3) k) : Bool := false
def exW (j : ZMod k) : Bool := decide (j = 0)

theorem exA_mk (c j : ZMod k) : exA c (v0 0 j) = decide (j ≠ exJ c) := rfl
theorem exW_def (j : ZMod k) : exW j = decide (j = 0) := rfl

theorem count_pq (p q : Prop) [Decidable p] [Decidable q] (h : ¬ (p ∧ q)) :
    [decide (¬ p), decide (¬ q), decide p, decide q].count true = 2 := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all

theorem count_qp (p q : Prop) [Decidable p] [Decidable q] (h : ¬ (p ∧ q)) :
    [decide (¬ q), decide (¬ p), decide p, decide q].count true = 2 := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all

theorem ex_hW (hk : 3 ≤ k) : ∀ b, ∃ j : ZMod k, exW j = b := by
  intro b
  cases b
  · exact ⟨1, by simp [exW, one_ne_zero' (k := k) (by omega)]⟩
  · exact ⟨0, by simp [exW]⟩

theorem ex_deg (hk : 3 ≤ k) (hc : c = 1 ∨ c = -1) (v : Vx (0 + 3) k) (hv : v.1.val < 0 + 1) :
    [extA (exA c) exW v, extA (exA c) exW (Ai v), extB exB exW v,
      extB exB exW (Bi c v)].count true = 2 := by
  obtain ⟨⟨a, ha⟩, j⟩ := v
  have ha0 : a = 0 := by have : a < 0 + 1 := hv; omega
  subst ha0
  have h1 := one_ne_zero' (k := k) (by omega)
  show [extA (exA c) exW (v0 0 j), extA (exA c) exW (Ai (v0 0 j)), extB exB exW (vL 0 j),
    extB exB exW (Bi c (v0 0 j))].count true = 2
  rw [extA_old (exA c) exW (v0 0 j) (by simp [v0]),
    extA_old (exA c) exW (Ai (v0 0 j)) (by simp [v0]), extB_vL, Bi_v0, extB_vQ]
  show [exA c (v0 0 j), exA c (v0 0 (j - 1)), exW j, exW (j - c)].count true = 2
  rw [exA_mk, exA_mk, exW_def, exW_def]
  rcases hc with rfl | rfl
  · have hj : exJ (1 : ZMod k) = 0 := by simp [exJ]
    rw [hj]
    exact count_pq (j = 0) (j - 1 = 0) (fun ⟨p, q⟩ => h1 (by linear_combination p - q))
  · have hj : exJ (-1 : ZMod k) = -1 := by
      unfold exJ
      rw [if_neg]
      intro h
      exact two_ne_zero' hk (by linear_combination -h)
    rw [hj]
    have e1 : decide (j - 1 ≠ -1) = decide (¬ j = 0) := by
      apply decide_eq_decide.2
      constructor
      · intro h h'; exact h (by linear_combination h')
      · intro h h'; exact h (by linear_combination h')
    have e2 : decide (j - -1 = 0) = decide (j = -1) := by
      apply decide_eq_decide.2
      constructor
      · intro h; linear_combination h
      · intro h; linear_combination h
    rw [e1, e2]
    exact count_qp (j = 0) (j = -1) (fun ⟨p, q⟩ => h1 (by linear_combination q - p))

theorem ex_step (hk : 3 ≤ k) (hc : c = 1 ∨ c = -1) (b : Bool) (j : ZMod k) :
    Reach c (extA (exA c) exW) (extB exB exW) b (v0 0 j) (v0 0 (j + 1)) := by
  have hW := ex_hW hk b
  have hold : (v0 (k := k) 0 j).1.val < 0 + 1 := by simp [v0]
  by_cases hA : exA c (v0 0 j) = b
  · exact Relation.ReflTransGen.single (Or.inl ⟨rfl, by rw [extA_old _ _ _ hold]; exact hA⟩)
  · have h1 := one_ne_zero' (k := k) (by omega)
    have hlink : ∀ j' : ZMod k, exW j' = b →
        Reach c (extA (exA c) exW) (extB exB exW) b (v0 0 j') (v0 0 (j' + c)) :=
      fun j' h => ext_link (exA c) exB exW hW h
    rw [exA_mk] at hA
    rcases hc with rfl | rfl
    · have hj : exJ (1 : ZMod k) = 0 := by simp [exJ]
      rw [hj] at hA
      cases b
      · have hj0 : j ≠ 0 := by simpa using hA
        exact hlink j (by simp [exW, hj0])
      · have hj0 : j = 0 := by simpa using hA
        subst hj0
        exact hlink 0 (by simp [exW])
    · have hj : exJ (-1 : ZMod k) = -1 := by
        unfold exJ
        rw [if_neg]
        intro h
        exact two_ne_zero' hk (by linear_combination -h)
      rw [hj] at hA
      cases b
      · have hj0 : j ≠ -1 := by simpa using hA
        have hj1 : j + 1 ≠ 0 := fun h => hj0 (by linear_combination h)
        have := hlink (j + 1) (by simp [exW, hj1])
        rw [show j + 1 + -1 = j by ring] at this
        exact this.symm'
      · have hj0 : j = -1 := by simpa using hA
        subst hj0
        have := hlink 0 (by simp [exW])
        rw [show (0 : ZMod k) + -1 = -1 by ring] at this
        rw [show (-1 : ZMod k) + 1 = 0 by ring]
        exact this.symm'

theorem ex_hold (hk : 3 ≤ k) (hc : c = 1 ∨ c = -1) (b : Bool) (u v : Vx (0 + 3) k)
    (hu : u.1.val < 0 + 1) (hv : v.1.val < 0 + 1) :
    Reach c (extA (exA c) exW) (extB exB exW) b u v := by
  have chain : ∀ t : ℕ, Reach c (extA (exA c) exW) (extB exB exW) b (v0 0 0)
      (v0 0 ((t : ℕ) : ZMod k)) := by
    intro t
    induction t with
    | zero => simpa using (Relation.ReflTransGen.refl :
        Reach c (extA (exA c) exW) (extB exB exW) b (v0 0 0) (v0 0 0))
    | succ t ih =>
      have := ih.trans (ex_step hk hc b ((t : ℕ) : ZMod k))
      rwa [show ((t : ℕ) : ZMod k) + 1 = ((t + 1 : ℕ) : ZMod k) by push_cast; ring] at this
  have hvx : ∀ w : Vx (0 + 3) k, w.1.val < 0 + 1 → w = v0 0 ((w.2.val : ℕ) : ZMod k) := by
    intro w hw
    obtain ⟨⟨a, ha⟩, j⟩ := w
    have : a < 0 + 1 := hw
    exact vx_ext _ _ (by omega) (ZMod.natCast_zmod_val j).symm
  rw [hvx u hu, hvx v hv]
  exact (chain _).symm'.trans (chain _)

/-- `Γ(3, k, ±1)`, i.e. `⟨{1, 3}⟩_{3k}`: a Hamilton decomposition with property P. -/
def exceptionHD (hk : 3 ≤ k) (hc : c = 1 ∨ c = -1) : HD (0 + 3) k c :=
  extHD (exA c) exB exW (ex_hW hk) (ex_deg hk hc) (ex_hold hk hc)

end Exception

end BFM
end Alspach
