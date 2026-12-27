module

public import LST.Basic

@[expose] public section

open Finset
namespace LST
noncomputable section
variable {n : ℕ} {A B : Family n} {p : ℝ}

/-- A is the absent section and B the present section. -/
def Extends (A B : Family n) : Prop :=
  ∀ a ∈ B, ∀ i : Fin n, i ∉ a → insert i a ∈ A

def Saturated (A B : Family n) : Prop :=
  ∀ b ∈ A, ∀ i ∈ b, b.erase i ∈ B

def wt (p : ℝ) (a : Point n) := p^a.card * (1-p)^(n-a.card)

def charge (p : ℝ) (a : Point n) :=
  (n - a.card : ℕ) * (p^(a.card+1) * (1-p)^(n-(a.card+1)) / (a.card+1 : ℝ))

abbrev Edge (n : ℕ) := Σ _a : Point n, Fin n

def incidence (B : Family n) : Finset (Edge n) :=
  (univ.sigma (fun a : Point n => a)).filter fun e => e.1.erase e.2 ∈ B

def fee (p : ℝ) (e : Edge n) := wt p e.1 / e.1.card

theorem charge_sum (B : Family n) (p : ℝ) :
    ∑ a ∈ B, charge p a = ∑ e ∈ incidence B, fee p e := by
  let f : Edge n → ℝ := fun e =>
    p^(e.1.card+1) * (1-p)^(n-(e.1.card+1)) / (e.1.card+1 : ℝ)
  have eq : ∑ a ∈ B, charge p a = ∑ e ∈ B.sigma (fun a => aᶜ), f e := by
    rw [sum_sigma]
    refine sum_congr rfl fun a _ => ?_
    simp [f, charge, sum_const, nsmul_eq_mul, card_compl]
  rw [eq]
  refine sum_bij' (fun e _ => ⟨insert e.2 e.1,e.2⟩)
    (fun e _ => ⟨e.1.erase e.2,e.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a,i⟩ h
    simp at h
    simp [incidence, erase_insert h.2, h.1]
  · rintro ⟨b,i⟩ h
    simp [incidence] at h
    simp [h.2]
  · rintro ⟨a,i⟩ h
    simp at h
    simp [erase_insert h.2]
  · rintro ⟨b,i⟩ h
    simp [incidence] at h
    simp [insert_erase h.1]
  · rintro ⟨a,i⟩ h
    simp at h
    simp [f, fee, wt, card_insert_of_notMem h.2]

theorem fee_sum (A : Family n) (p : ℝ) (ha : ∅ ∉ A) :
    ∑ e ∈ A.sigma (fun a => a), fee p e = μ p A := by
  rw [sum_sigma]
  refine sum_congr rfl fun a h => ?_
  have hne : a ≠ ∅ := fun e => ha (e ▸ h)
  have hpos : (a.card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hne)
  simp only [fee, wt, sum_const, nsmul_eq_mul]
  field_simp

theorem edge_bound (hp : 0 < p) (hq : p < 1) (h : Extends A B) (ha : ∅ ∉ A) :
    ∑ a ∈ B, charge p a ≤ μ p A ∧
    (∑ a ∈ B, charge p a = μ p A ↔ Saturated A B) := by
  have hq' : 0 < 1-p := by linarith
  have sub : incidence B ⊆ A.sigma (fun a => a) := by
    rintro ⟨b,i⟩ he
    simp [incidence] at he
    have e := h _ he.2 i (notMem_erase i b)
    simpa [he.1] using e
  have pos (e : Edge n) (he : e ∈ A.sigma (fun a => a)) : 0 < fee p e := by
    have hh := card_pos.mpr (show e.1.Nonempty from ⟨e.2,(mem_sigma.mp he).2⟩)
    unfold fee wt
    positivity
  rw [charge_sum, ← fee_sum A p ha]
  refine ⟨sum_le_sum_of_subset_of_nonneg sub (fun e he _ => (pos e he).le), ?_, ?_⟩
  · intro eq b hb i hi
    by_contra hn
    have he : (⟨b,i⟩ : Edge n) ∈ A.sigma (fun a => a) := by simp [hb,hi]
    exact (sum_lt_sum_of_subset sub he (by simp [incidence, hn]) (pos _ he)
      (fun e he _ => (pos e he).le)).ne eq
  · intro hs
    apply sum_subset sub
    rintro ⟨a,i⟩ he hn
    simp at he
    exact (hn (by simp [incidence,he.2,hs a he.1 i he.2])).elim

/-- Exchange connectivity follows by reducing the number of unwanted labels. -/
theorem Saturated.up (hs : Saturated A B) (he : Extends A B) (hb : Increasing B)
    {a b : Point n} (ha : a ∈ B) (hle : a.card ≤ b.card) : b ∈ B := by
  suffices ∀ d : ℕ, ∀ c ∈ B, c.card ≤ b.card → (c \ b).card ≤ d → b ∈ B from
    this _ a ha hle le_rfl
  intro d
  induction d with
  | zero =>
    intro c hc _ hd
    exact hb c hc b (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
  | succ d ih =>
    intro c hc hcb hd
    by_cases sub : c ⊆ b
    · exact hb c hc b sub
    obtain ⟨i,hi,hib⟩ := not_subset.mp sub
    have hns : ¬ b ⊆ c := fun h => sub (eq_of_subset_of_card_le h hcb).symm.subset
    obtain ⟨j,hj,hjc⟩ := not_subset.mp hns
    have hi' : i ∈ insert j c := mem_insert_of_mem hi
    apply ih _ (hs _ (he c hc j hjc) i hi')
    · rw [card_erase_of_mem hi', card_insert_of_notMem hjc]
      omega
    · have eq : (insert j c).erase i \ b = (c \ b).erase i := by
        ext x
        by_cases e : x = j
        · subst x; simp [hj]
        · simp [e, and_assoc]
      rw [eq, card_erase_of_mem (mem_sdiff.mpr ⟨hi,hib⟩)]
      omega

def threshold (n k : ℕ) : Family n := univ.filter fun a => k ≤ a.card

@[simp] theorem mem_threshold {k : ℕ} {a : Point n} :
    a ∈ threshold n k ↔ k ≤ a.card := by simp [threshold]

theorem rigid_sections (hs : Saturated A B) (he : Extends A B)
    (hb : Increasing B) (ha : ∅ ∉ A) :
    ∃ k : ℕ, B = threshold n k ∧ A = threshold n (k+1) := by
  have ex : ∃ k : ℕ, ∀ b : Point n, b ∈ B ↔ k ≤ b.card := by
    rcases B.eq_empty_or_nonempty with h | h
    · refine ⟨n+1, fun b => ?_⟩
      have : b.card ≤ n := by simpa using b.card_le_univ
      simp [h, this]
    · obtain ⟨a,h₁,h₂⟩ := exists_min_image B Finset.card h
      exact ⟨a.card, fun b => ⟨h₂ b, hs.up he hb h₁⟩⟩
  obtain ⟨k,hk⟩ := ex
  refine ⟨k, by ext; simp [hk], ?_⟩
  ext a
  rw [mem_threshold]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (show a ≠ ∅ from fun e => ha (e ▸ h))
    have hh := (hk _).mp (hs _ h i hi)
    rw [card_erase_of_mem hi] at hh
    have := card_pos.mpr (show a.Nonempty from ⟨i,hi⟩)
    omega
  · intro h
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < a.card by omega)
    have hb' : a.erase i ∈ B := (hk _).mpr (by rw [card_erase_of_mem hi]; omega)
    simpa [hi] using he _ hb' i (notMem_erase _ _)

def score (p : ℝ) (k : ℕ) (a : Point n) :=
  ((n:ℝ)+1-k)*p*wt p a - (k:ℝ)*(1-p)*charge p a

theorem charge_identity (p : ℝ) (a : Point n) :
    ((a.card:ℝ)+1)*(1-p)*charge p a = ((n:ℝ)-a.card)*p*wt p a := by
  have hc : a.card ≤ n := by simpa using a.card_le_univ
  unfold charge wt
  rw [Nat.cast_sub hc]
  rcases hc.eq_or_lt with e | e
  · rw [e, sub_self]
    ring
  rw [show n-a.card = n-(a.card+1)+1 by omega, pow_succ p, pow_succ (1-p)]
  field_simp

theorem score_eq (p : ℝ) (k : ℕ) (a : Point n) :
    score p k a = ((n:ℝ)+1)*p*wt p a*((a.card:ℝ)+1-k)/(a.card+1 : ℝ) := by
  rw [eq_div_iff (by positivity)]
  unfold score
  have := congrArg (fun x : ℝ => (k:ℝ)*x) (charge_identity p a)
  linarith only [this]

theorem score_max (hp : 0 < p) (hq : p < 1) (k : ℕ) (B : Family n) :
    ∑ a ∈ B, score p k a ≤ ∑ a ∈ threshold n k, score p k a := by
  have hq' : 0 < 1-p := by linarith
  have he (C : Family n) :
      ∑ a ∈ C, score p k a = ∑ a : Point n, if a ∈ C then score p k a else 0 := by
    rw [sum_ite_mem, univ_inter]
  rw [he B, he (threshold n k)]
  refine sum_le_sum fun a _ => ?_
  simp only [mem_threshold, score_eq]
  by_cases h : k ≤ a.card
  · rw [ite_eq_left h]
    have hl : (k:ℝ) ≤ a.card := by exact_mod_cast h
    have : 0 < (a.card:ℝ)+1-k := by linarith
    unfold wt
    split
    · exact le_rfl
    · positivity
  · rw [ite_eq_right h]
    have hl : (a.card:ℝ)+1 ≤ k := by exact_mod_cast (show a.card+1 ≤ k by omega)
    split
    · unfold wt
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hl)) (by positivity)
    · exact le_rfl

theorem threshold_edges (k : ℕ) :
    Extends (threshold n (k+1)) (threshold n k) ∧
    Saturated (threshold n (k+1)) (threshold n k) ∧ ∅ ∉ threshold n (k+1) := by
  simp only [Extends, Saturated, mem_threshold, card_empty]
  refine ⟨?_, ?_, by omega⟩
  · intro a ha i hi
    rw [card_insert_of_notMem hi]; omega
  · intro a ha i hi
    rw [card_erase_of_mem hi]; omega

/-- The supporting line through the thresholds k and k+1.
For 1 ≤ k ≤ n its slope is k(1-p)/((n+1-k)p). At k = n+1 the line is vertical for 0 < p < 1. -/
theorem jump (hp : 0 < p) (hq : p < 1) (he : Extends A B) (ha : ∅ ∉ A)
    (hb : Increasing B) (k : ℕ) (hk : 0 < k) :
    let L := fun (A B : Family n) =>
      ((n:ℝ)+1-k)*p*μ p B - (k:ℝ)*(1-p)*μ p A
    L A B ≤ L (threshold n (k+1)) (threshold n k) ∧
    (L A B = L (threshold n (k+1)) (threshold n k) →
      ∃ j, B = threshold n j ∧ A = threshold n (j+1)) := by
  have hc : 0 < (k:ℝ)*(1-p) := mul_pos (by positivity) (by linarith)
  obtain ⟨bound,sharp⟩ := edge_bound hp hq he ha
  obtain ⟨te,ts,ta⟩ := threshold_edges (n := n) k
  have eq := (edge_bound hp hq te ta).2.mpr ts
  have best := score_max hp hq k B
  simp only [score, sum_sub_distrib, ← mul_sum] at best
  rw [eq] at best
  change ((n:ℝ)+1-k)*p*μ p B - (k:ℝ)*(1-p)*(∑ a ∈ B, charge p a) ≤
    ((n:ℝ)+1-k)*p*μ p (threshold n k) - (k:ℝ)*(1-p)*μ p (threshold n (k+1)) at best
  dsimp only
  constructor
  · exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left bound hc.le) _) best
  · intro h
    apply rigid_sections _ he hb ha
    apply sharp.mp
    apply le_antisymm bound
    exact (mul_le_mul_iff_right₀ hc).mp (by linarith only [best,h])
end
end LST
