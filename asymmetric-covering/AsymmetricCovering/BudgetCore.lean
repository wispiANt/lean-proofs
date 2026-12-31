module
public import AsymmetricCovering.Padding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Uniform choice of parameters in Ye Lemma 14. Ordered pairs of marks
are charged, so the collision term is r²p². -/
@[expose] public section
namespace AsymmetricCovering.Labeling
open Filter
noncomputable section

def markRate (m : ℕ) : ℝ := 1 / ((m:ℝ)-1)^2

def reserveRate (m : ℕ) (β : ℝ) : ℝ := β / ((m:ℝ)-1+β)

def coreLoss (T m p α : ℝ) : ℝ :=
  T*p + (m*T)*p*α + (m*T)^2*p^2

def frozenLoss (T m p α ξ M : ℝ) : ℝ :=
  coreLoss T m p α + 2*ξ + (m*T)*(p+m*T+1)/M

theorem rates {m : ℕ} {β : ℝ} (hm : 2 ≤ m) (hb : 0 < β) (hu : β < 1) :
    0 < markRate m ∧ markRate m ≤ 4/(m:ℝ)^2 ∧
    0 < reserveRate m β ∧ reserveRate m β < 1 ∧
    β/m ≤ reserveRate m β ∧ reserveRate m β ≤ 1/m := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hd : 0 < (m:ℝ)-1 := by linarith
  have ha : 0 < (m:ℝ)-1+β := by linarith
  unfold markRate reserveRate
  refine ⟨by positivity,?_,by positivity,?_,?_,?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((m:ℝ)-2)]
  · rw [div_lt_one ha]; linarith
  · exact div_le_div_of_nonneg_left hb.le ha (by linarith)
  · rw [div_le_div_iff₀ ha hm0]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.le) hd.le]

theorem budget_core {T σ β : ℝ} (hT : 0 < T) (hs : 0 < σ) (hb : 0 < β) (hu : β < 1) :
    ∀ᶠ m : ℕ in atTop, 2 ≤ m ∧
      coreLoss T m (markRate m) (reserveRate m β) ≤ σ * reserveRate m β / 2 := by
  let B := 8*T+16*T^2
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2*B/(σ*β)))
  filter_upwards [eventually_ge_atTop 2,ht] with m hm h
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨hp,hp',ha,_,hl,ha'⟩ := rates hm hb hu
  refine ⟨hm,?_⟩
  calc
    _ ≤ coreLoss T m (4/(m:ℝ)^2) (1/m) := by unfold coreLoss; gcongr
    _ = B/(m:ℝ)^2 := by unfold coreLoss B; field_simp; ring
    _ ≤ σ * (β/m) / 2 := by
      have hh := (div_le_iff₀ (show 0 < σ*β by positivity)).mp h
      field_simp
      linarith
    _ ≤ _ := by gcongr

theorem budget_extension {T p α σ m : ℝ} (ha : 0 < α) (hu : α < 1)
    (hs : 0 < σ) (h : coreLoss T m p α ≤ σ*α/2) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ C : ℝ, ∀ᶠ M : ℕ in atTop,
      0 < M ∧ 0 < ⌊(1-α)*M⌋₊ ∧ frozenLoss T m p α ξ M + C/(m*M) ≤ σ*α := by
  refine ⟨σ*α/8,by positivity,fun C => ?_⟩
  let B := (m*T)*(p+m*T+1)+C/m
  have h1 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (1/(1-α)))
  have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (4*B/(σ*α)))
  filter_upwards [h1,h2,eventually_gt_atTop 0] with M hM hB hM'
  have hm' : (0:ℝ) < M := by positivity
  refine ⟨hM',Nat.floor_pos.mpr ?_,?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ (sub_pos.mpr hu)).mp hM
  · have hb : B/M ≤ σ*α/4 := by
      rw [div_le_iff₀ hm']
      have hh := (div_le_iff₀ (show 0 < σ*α by positivity)).mp hB
      linarith
    unfold B at hb
    rw [add_div,← div_mul_eq_div_div] at hb
    unfold frozenLoss
    linarith

theorem balance {m : ℕ} {β : ℝ} (hm : 2 ≤ m) (hb : 0 < β) :
    reserveRate m β = ((m:ℝ)-1) * (1-reserveRate m β) * markRate m * β := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  have ht : 0 < (m:ℝ)-1 := by linarith
  unfold reserveRate markRate
  field_simp
  ring

def contracted (m M : ℕ) (β : ℝ) := m * ⌊(1-reserveRate m β)*M⌋₊

def errorTerm (Q m M : ℕ) (β ξ : ℝ) :=
  frozenLoss ((Q:ℝ)-1) m (markRate m) (reserveRate m β) ξ M

theorem contract_bound (m M : ℕ) (β : ℝ) (hu : reserveRate m β < 1) :
    (contracted m M β:ℝ) ≤ (1-reserveRate m β)*↑(m*M : ℕ) := by
  have h := sub_pos.mpr hu
  unfold contracted
  push_cast
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (Nat.cast_nonneg _)

theorem choose_sizes {Q : ℕ} {β : ℝ} (hq : 1 < Q) (hb : 0 < β) (hu : β < 1)
    (P : ℕ → ℕ → ℝ → ℝ → Prop)
    (h : ∀ a : ℕ, ∃ m : ℕ, a ≤ m ∧ ∀ ξ : ℝ, 0 < ξ → ∃ C : ℝ,
      ∀ b : ℕ, ∃ M : ℕ, b ≤ M ∧ P m M ξ C) :
    ∃ (m M : ℕ) (ξ C : ℝ), 0 < m*M ∧ 0 < contracted m M β ∧ 0 < reserveRate m β ∧
      (contracted m M β:ℝ) ≤ (1-reserveRate m β)*↑(m*M : ℕ) ∧
      errorTerm Q m M β ξ + C/↑(m*M : ℕ) ≤ β/(Q-1:ℝ)*reserveRate m β ∧ P m M ξ C := by
  have hT : (0:ℝ) < Q-1 := sub_pos.mpr (by exact_mod_cast hq)
  have hs : 0 < β/(Q-1:ℝ) := by positivity
  obtain ⟨a,hA⟩ := eventually_atTop.1 (budget_core hT hs hb hu)
  obtain ⟨m,hm,h₁⟩ := h a
  obtain ⟨hm',hcore⟩ := hA m hm
  obtain ⟨_,_,ha,ha',_,_⟩ := rates hm' hb hu
  obtain ⟨ξ,hξ,h₂⟩ := budget_extension ha ha' hs hcore
  obtain ⟨C,h₃⟩ := h₁ ξ hξ
  obtain ⟨b,hB⟩ := eventually_atTop.1 (h₂ C)
  obtain ⟨M,hM,h₄⟩ := h₃ b
  obtain ⟨hM',hk,herr⟩ := hB M hM
  have hm0 : 0 < m := by omega
  exact ⟨m,M,ξ,C,Nat.mul_pos hm0 hM',Nat.mul_pos hm0 hk,ha,contract_bound m M β ha',
    by rw [Nat.cast_mul]; exact herr,h₄⟩

end
end AsymmetricCovering.Labeling
