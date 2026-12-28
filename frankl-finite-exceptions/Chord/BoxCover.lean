module

public import Chord.MeanBoxCover

@[expose] public section

/-! The same bisection for any kind of test. -/

open Set

namespace Chord.AnalyticKernel.MeanBox

noncomputable def filterG {τ : Type} (f : τ → Bool) (T : List τ) : (List τ → Bool) → Bool :=
  List.rec (fun k => k []) (fun t _ ih k => ite' (f t) (ih k) (ih fun l => k (t :: l))) T

noncomputable def coverG {τ : Type} (chk : Nat → Nat → Nat → Nat → Bounds → τ → Bool) (pos : Bool) (fuel : Nat) :
    Nat → Nat → Nat → Nat → List τ → Bool :=
  Nat.rec (fun _ _ _ _ _ => false) (fun _ ih a₀ a₁ m₀ m₁ T =>
    let split (F : List τ) : Bool := List.rec true (fun _ _ _ =>
      ite' (Nat.ble (Nat.mul (Nat.sub a₁ a₀) 16384) (Nat.mul (Nat.sub m₁ m₀) (max' 512 a₀)))
        (seq (Nat.div (Nat.add m₀ m₁) 2) fun c => ite' (ih a₀ a₁ m₀ c F) (ih a₀ a₁ c m₁ F) false)
        (seq (Nat.div (Nat.add a₀ a₁) 2) fun c => ite' (ih a₀ c m₀ m₁ F) (ih c a₁ m₀ m₁ F) false)) F
    ite' (Bool.rec true (Bool.rec false (Nat.ble (Nat.mul (Bool.rec m₁ (Nat.sub 16384 m₀) pos) a₁) 4194304)
        (Nat.ble a₁ 1024)) (Nat.ble a₀ 0))
      (bounds' pos a₀ a₁ m₀ m₁ fun B => filterG (chk a₀ a₁ m₀ m₁ B) T split) (split T)) fuel

variable {τ : Type}

theorem filterG_sound {f : τ → Bool} {T : List τ} : ∀ {k : List τ → Bool}, filterG f T k = true →
    ∃ l, k l = true ∧ ∀ t ∈ T, f t = true ∨ t ∈ l := by
  induction T with
  | nil => intro k h; exact ⟨[],h,by simp⟩
  | cons t T ih =>
    intro k h
    change ite' (f t) (filterG f T k) (filterG f T fun l => k (t :: l)) = true at h
    rw [ite'_eq] at h
    split_ifs at h with ht
    · obtain ⟨l,hl,hT⟩ := ih h
      exact ⟨l,hl,fun s hs => (List.mem_cons.mp hs).elim (fun e => .inl (e ▸ ht)) (hT s)⟩
    · obtain ⟨l,hl,hT⟩ := ih h
      exact ⟨_,hl,fun s hs => (List.mem_cons.mp hs).elim (fun e => .inr (e ▸ List.mem_cons_self))
        fun h => (hT s h).imp_right (List.mem_cons_of_mem _)⟩

/-- A box around (a,μ) inside the root box. -/
structure Around (top a₀ a₁ m₀ m₁ : ℕ) (a μ : ℝ) : Prop where
  left : (a₀ : ℝ)/1024 ≤ a
  right : a ≤ (a₁ : ℝ)/1024
  low : (m₀ : ℝ)/16384 ≤ μ
  high : μ ≤ (m₁ : ℝ)/16384
  le_top : m₁ ≤ top

theorem coverG_sound {chk : Nat → Nat → Nat → Nat → Bounds → τ → Bool} {pos : Bool} {top : ℕ} (htop : top ≤ 16384)
    {a μ : ℝ} (ha : 0 < a) {t : τ} {G : Prop}
    (hG : ∀ {a₀ a₁ m₀ m₁ : ℕ} {B : Bounds}, Around top a₀ a₁ m₀ m₁ a μ →
      Encloses B a (ratio a (tilt pos μ*a)) (moment a (tilt pos μ*a)) (excess a (tilt pos μ*a)) (grow a (tilt pos μ*a)) →
      chk a₀ a₁ m₀ m₁ B t = true → G) (fuel : ℕ) :
    ∀ {a₀ a₁ m₀ m₁ : ℕ} {T : List τ}, coverG chk pos fuel a₀ a₁ m₀ m₁ T = true → a₁ ≤ 16384 →
      Around top a₀ a₁ m₀ m₁ a μ → t ∈ T → G := by
  induction fuel with
  | zero => intro _ _ _ _ _ h; exact absurd h (by simp [coverG])
  | succ n ih =>
    intro a₀ a₁ m₀ m₁ T h hA ⟨b₀,b₁,d₀,d₁,hm⟩ ht
    let split (F : List τ) : Bool := List.rec true (fun _ _ _ =>
      ite' (Nat.ble (Nat.mul (Nat.sub a₁ a₀) 16384) (Nat.mul (Nat.sub m₁ m₀) (max' 512 a₀)))
        (seq (Nat.div (Nat.add m₀ m₁) 2) fun c =>
          ite' (coverG chk pos n a₀ a₁ m₀ c F) (coverG chk pos n a₀ a₁ c m₁ F) false)
        (seq (Nat.div (Nat.add a₀ a₁) 2) fun c =>
          ite' (coverG chk pos n a₀ c m₀ m₁ F) (coverG chk pos n c a₁ m₀ m₁ F) false)) F
    have hsplit {F : List τ} (hF : split F = true) (htF : t ∈ F) : G := by
      cases F with
      | nil => cases htF
      | cons s F =>
        change ite' _ _ _ = true at hF
        have two {p q : Bool} (h : ite' p q false = true) : p = true ∧ q = true := by
          cases p <;> cases q <;> simp_all [ite']
        rw [ite'_eq] at hF
        split_ifs at hF
        · rw [seq_eq] at hF
          obtain ⟨h₁,h₂⟩ := two hF
          have hc : (m₀+m₁)/2 ≤ top := by
            have h : (m₀ : ℝ) ≤ m₁ := by
              have := d₀.trans d₁; rwa [div_le_div_iff_of_pos_right (by norm_num)] at this
            have : m₀ ≤ m₁ := by exact_mod_cast h
            omega
          rcases le_total μ (((m₀+m₁)/2 : ℕ)/16384 : ℝ) with h | h
          · exact ih h₁ hA ⟨b₀,b₁,d₀,h,hc⟩ htF
          · exact ih h₂ hA ⟨b₀,b₁,h,d₁,hm⟩ htF
        · rw [seq_eq] at hF
          obtain ⟨h₁,h₂⟩ := two hF
          have hc : (a₀+a₁)/2 ≤ 16384 := by
            have h : (a₀ : ℝ) ≤ a₁ := by
              have := b₀.trans b₁; rwa [div_le_div_iff_of_pos_right (by norm_num)] at this
            have : a₀ ≤ a₁ := by exact_mod_cast h
            omega
          rcases le_total a (((a₀+a₁)/2 : ℕ)/1024 : ℝ) with h | h
          · exact ih h₁ hc ⟨b₀,h,d₀,d₁,hm⟩ htF
          · exact ih h₂ hA ⟨h,b₁,d₀,d₁,hm⟩ htF
    change ite' (Bool.rec true (Bool.rec false (Nat.ble (Nat.mul (Bool.rec m₁ (Nat.sub 16384 m₀) pos) a₁) 4194304)
        (Nat.ble a₁ 1024)) (Nat.ble a₀ 0))
      (bounds' pos a₀ a₁ m₀ m₁ fun B => filterG (chk a₀ a₁ m₀ m₁ B) T split) (split T) = true at h
    rw [ite'_eq] at h
    split_ifs at h with hz
    · have hz' : a₀ = 0 → a₁ ≤ 1024 ∧ (Bool.rec m₁ (16384-m₀) pos : ℕ)*a₁ ≤ 4194304 := by
        intro h0
        subst h0
        change (Bool.rec false _ (Nat.ble a₁ 1024) : Bool) = true at hz
        cases h₁ : Nat.ble a₁ 1024 <;> rw [h₁] at hz
        · exact absurd hz (by simp)
        · exact ⟨Nat.le_of_ble_eq_true h₁,Nat.le_of_ble_eq_true hz⟩
      unfold bounds' at h
      simp only [seq_eq] at h
      have hb : InBox a₀ a₁ (Bool.rec m₀ (16384-m₁) pos) (Bool.rec m₁ (16384-m₀) pos) a (tilt pos μ) := by
        have hm₁ : m₁ ≤ 16384 := hm.trans htop
        have h₀₁ : (m₀ : ℝ) ≤ m₁ := by
          have := d₀.trans d₁; rwa [div_le_div_iff_of_pos_right (by norm_num)] at this
        have hm₀ : m₀ ≤ 16384 := (by exact_mod_cast h₀₁ : m₀ ≤ m₁).trans hm₁
        cases pos
        · exact ⟨b₀,b₁,ha,d₀,d₁,hA,hm₁⟩
        · refine ⟨b₀,b₁,ha,?_,?_,hA,Nat.sub_le _ _⟩
          · change ((16384-m₁ : ℕ) : ℝ)/16384 ≤ 1-μ
            rw [Nat.cast_sub hm₁]; push_cast; linarith
          · change 1-μ ≤ ((16384-m₀ : ℕ) : ℝ)/16384
            rw [Nat.cast_sub hm₀]; push_cast; linarith
      obtain ⟨B,hB,hE⟩ := bounds_sound hb hz' h
      obtain ⟨F,hF,hT⟩ := filterG_sound hB
      rcases hT t ht with h | h
      · exact hG ⟨b₀,b₁,d₀,d₁,hm⟩ hE h
      · exact hsplit hF h
    · exact hsplit h ht

end Chord.AnalyticKernel.MeanBox
