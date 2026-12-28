module

public import Chord.MeanBoxEnclose

@[expose] public section

/-! Soundness of the bisection: a passed cover gives the pointwise inequality
for every test, everywhere in the root box. -/

open Set

namespace Chord.AnalyticKernel.MeanBox

private theorem c (n : ℕ) : (0 : ℝ) ≤ n := Nat.cast_nonneg n
private theorem hH : (0 : ℝ) < 1048576 := by norm_num
private theorem hQ : (0 : ℝ) < 2147483648 := by norm_num

theorem exact_a {n : ℕ} (h : n ≤ 16384) : Exact (n*2097152) ((n : ℝ)/1024) :=
  ⟨by push_cast; ring,Dvd.dvd.mul_left (by norm_num) n,by omega⟩

theorem exact_u {n : ℕ} (h : n ≤ 268435456) : Exact (n*128) ((n : ℝ)/16777216) :=
  ⟨by push_cast; ring,Dvd.dvd.mul_left (by norm_num) n,by omega⟩

theorem bounds_sound {a₀ a₁ th₀ th₁ : ℕ} {a θ : ℝ} {k : Bounds → Bool} (hb : InBox a₀ a₁ th₀ th₁ a θ)
    (hz : a₀ = 0 → a₁ ≤ 1024 ∧ th₁*a₁ ≤ 4194304) (h : bounds a₀ a₁ th₀ th₁ (th₁*a₁) k = true) :
    ∃ B, k B = true ∧ Encloses B a (ratio a (θ*a)) (moment a (θ*a)) (excess a (θ*a)) (grow a (θ*a)) := by
  have hb' := hb
  obtain ⟨b₀,b₁,ha,t₀,t₁,hA₁,hT₁⟩ := hb'
  have hθ : 0 ≤ θ := (div_nonneg (c th₀) (by norm_num)).trans t₀
  have hu : 0 ≤ θ*a := mul_nonneg hθ ha.le
  have hA₀ : a₀ ≤ 16384 := by
    have h₁ : (a₀ : ℝ) ≤ a₁ := by
      have := b₀.trans b₁; rwa [div_le_div_iff_of_pos_right (by norm_num)] at this
    exact (by exact_mod_cast h₁ : a₀ ≤ a₁).trans hA₁
  have hT₀ : th₀ ≤ 16384 := by
    have h₁ : (th₀ : ℝ) ≤ th₁ := by
      have := t₀.trans t₁; rwa [div_le_div_iff_of_pos_right (by norm_num)] at this
    exact (by exact_mod_cast h₁ : th₀ ≤ th₁).trans hT₁
  have hra := ratio_pos ha (θ*a)
  have hu₁ : θ*a ≤ ((th₁*a₁ : ℕ) : ℝ)/16777216 := by
    have := mul_le_mul t₁ b₁ ha.le (by positivity); push_cast; linarith
  unfold bounds at h
  obtain ⟨N₀',N₁',Y₁,q₀,h,hN₀,hN₁,hY,hq₀⟩ := corner_sound (exact_a hA₁) (exact_u (n := th₀*a₀) (by nlinarith)) h
  have e₀ : ((th₀*a₀ : ℕ) : ℝ)/16777216 = th₀/16384*(a₀/1024) := by push_cast; ring
  rw [e₀] at hN₀ hN₁ hq₀
  simp only [ite'_eq,seq_eq] at h
  split_ifs at h with hc
  · have h0 : a₀ = 0 := Nat.le_zero.mp (Nat.le_of_ble_eq_true hc)
    obtain ⟨z₁,z₂⟩ := hz h0
    have z₂' : ((th₁*a₁ : ℕ) : ℝ) ≤ 4194304 := by exact_mod_cast z₂
    refine finish_sound hb hN₀ hN₁ hY hq₀ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ => z₁) h
    · have h₁ := ratio_ge ha (θ*a)
      have h₀ : ((th₁*a₁ : ℕ) : ℝ)/96-1 ≤ ((th₁*a₁/96 : ℕ) : ℝ) := by
        have := cl (th₁*a₁) (d := 96) (by norm_num); push_cast at this ⊢; linarith
      have h₂ := sub_le_max (n := 524287) (x := 524287) (by norm_num) h₀
      refine h₂.trans (max_le ?_ (mul_pos hH hra).le)
      push_cast at hu₁ ⊢; linarith
    · have h₁ := moment_le ha hu (hu₁.trans (by rw [div_le_iff₀ (by norm_num)]; linarith))
      have h₂ := cl (th₁*a₁) (d := 192) (by norm_num)
      change _ ≤ ((th₁*a₁/192+699052 : ℕ) : ℝ)
      push_cast at h₂ hu₁ ⊢; linarith
    · have h₁ := Real.add_one_le_exp (-(θ*a))
      have h₂ := sub_le_max (n := 2147483648) (x := 2147483648) (by norm_num) (le_refl ((th₁*a₁*128 : ℕ) : ℝ))
      refine le_trans (Nat.cast_le.mpr (Nat.sub_le _ _)) (h₂.trans (max_le ?_ (mul_pos hQ (Real.exp_pos _)).le))
      push_cast at hu₁ ⊢; linarith
    · have := damp_le_one ha; push_cast; linarith
    · simpa using (mul_pos ha hra).le
    · rw [Nat.cast_zero]; exact mul_nonneg (mul_pos hH (Real.exp_pos _)).le (mul_pos (mul_pos ha (Real.exp_pos _)) (N₀_pos ha _)).le
  · have h0 : 0 < a₀ := Nat.pos_of_ne_zero fun h' => hc (Nat.ble_eq_true_of_le h'.le)
    have h0' : (0 : ℝ) < a₀ := by exact_mod_cast h0
    have hA : (0 : ℝ) < a₀/1024 := by positivity
    obtain ⟨M₀,M₁,Y₀,q₁,h,hM₀,hM₁,hY₀,hq₁⟩ := corner_sound (exact_a hA₀) (exact_u (n := th₁*a₁) (by nlinarith)) h
    set u₁ : ℝ := ((th₁*a₁ : ℕ) : ℝ)/16777216
    have hYa : (0 : ℝ) < Y (a₀/1024) := Y_pos hA
    have hYl : 1/2048 ≤ Y (a₀/1024) := Y_large (by
      have : (1 : ℝ) ≤ a₀ := by exact_mod_cast h0
      linarith)
    have hral : (((M₀-2048)*1048576/(Y₀+2048) : ℕ) : ℝ) ≤ 1048576*ratio a (θ*a) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (ratio_mono hA b₀ hu₁) hH.le)
      refine quot_le (y := 2147483648*Y (a₀/1024)) (mul_pos hQ hYa) ?_ (ratio_pos hA _).le hY₀.hi
      have e : ratio (a₀/1024) u₁*Y (a₀/1024) = N₀ (a₀/1024) u₁ := div_mul_cancel₀ _ hYa.ne'
      have := hM₀.lo (N₀_pos hA u₁).le; rw [Nat.cast_mul]
      calc _ ≤ 2147483648*N₀ (a₀/1024) u₁*1048576 := by exact mul_le_mul_of_nonneg_right this (by norm_num)
        _ = _ := by rw [← e]; ring
    have hrl : ((a₀*((M₀-2048)*1048576/(Y₀+2048))/1024 : ℕ) : ℝ) ≤ 1048576*(a*ratio a (θ*a)) := by
      refine (fl _ _).trans ?_
      have := mul_le_mul b₀ hral (c _) ha.le
      rw [Nat.cast_mul]; push_cast at this ⊢; linarith
    refine finish_sound hb hN₀ hN₁ hY hq₀ hral ?_ ?_ ?_ hrl ?_ (fun h => absurd h h0.ne') h
    · have hR := moment_mono hA b₀ hu₁
      cases hc : Nat.ble M₀ 2048
      · have hd : 0 < M₀-2048 := Nat.sub_pos_of_lt (lt_of_not_ge fun h => by simp [Nat.ble_eq_true_of_le h] at hc)
        have hp := N₀_pos hA u₁
        refine (mul_le_mul_of_nonneg_left hR hH.le).trans ?_
        refine le_quot (y := 2147483648*N₀ (a₀/1024) u₁) hd ?_ (moment_pos hA _).le (hM₀.lo hp.le)
        have e : moment (a₀/1024) u₁*N₀ (a₀/1024) u₁ = N₁ (a₀/1024) u₁ := div_mul_cancel₀ _ hp.ne'
        change _ ≤ (((M₁+2048)*1048576 : ℕ) : ℝ)
        rw [Nat.cast_mul]
        calc _ = 2147483648*N₁ (a₀/1024) u₁*1048576 := by rw [← e]; ring
          _ ≤ _ := by exact mul_le_mul_of_nonneg_right hM₁.hi (by norm_num)
      · have := moment_le_one ha (θ*a); simp only; push_cast; linarith
    · refine (hq₁.lo (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left ?_ hQ.le)
      exact Real.exp_le_exp.mpr (neg_le_neg hu₁)
    · refine (mul_le_mul_of_nonneg_left (damp_anti hA b₀) hH.le).trans ?_
      have hd : 0 < Y₀-2048 := by
        have h₁ := (abs_le.mp hY₀).1
        have : (2048 : ℝ) < Y₀ := by linarith
        exact Nat.sub_pos_of_lt (by exact_mod_cast this)
      refine le_quot (y := 2147483648*Y (a₀/1024)) hd ?_ (damp_pos hA).le (hY₀.lo hYa.le)
      have e : damp (a₀/1024)*Y (a₀/1024) = a₀/1024*Real.exp (-(a₀/1024)) := div_mul_cancel₀ _ hYa.ne'
      have h₁ : 2147483648*Real.exp (-(a₀/1024 : ℝ)) ≤ (((2147483648-Y₀)+2048 : ℕ) : ℝ) := by
        have h₂ := (abs_le.mp hY₀).2
        have h₃ := (le_max_left _ _).trans (max_le_sub (n := 2147483648) (x := 2147483648) (by norm_num) (le_refl (Y₀ : ℝ)))
        have e' : Real.exp (-(a₀/1024 : ℝ)) = 1-Y (a₀/1024) := by unfold Y; ring
        rw [e',Nat.cast_add]; push_cast; linarith
      have h₂ := mul_le_mul_of_nonneg_left h₁ h0'.le
      change _ ≤ ((a₀*((2147483648-Y₀)+2048)*1024 : ℕ) : ℝ)
      rw [Nat.cast_mul,Nat.cast_mul a₀]
      calc _ = (a₀ : ℝ)*(2147483648*Real.exp (-(a₀/1024)))*1024 := by linear_combination (1048576*2147483648 : ℝ)*e
        _ ≤ _ := by exact mul_le_mul_of_nonneg_right h₂ (by norm_num)
    · set rl := a₀*((M₀-2048)*1048576/(Y₀+2048))/1024
      change ((rl*(Y₀-2048)/2147483648 : ℕ) : ℝ) ≤ _
      refine (fl _ _).trans ?_
      rw [Nat.cast_mul,div_le_iff₀ (by norm_num)]
      have h₁ := (hY₀.lo hYa.le).trans (mul_le_mul_of_nonneg_left (Y_mono b₀) hQ.le)
      have h₂ := mul_le_mul hrl h₁ (c _) (mul_pos hH (mul_pos ha hra)).le
      have h₃ : 1 ≤ Real.exp (-(th₀/16384*(a₀/1024) : ℝ))*Real.exp (θ*a) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by have := mul_le_mul t₀ b₀ (by positivity) hθ; linarith)
      rw [grow_eq ha]
      have h₄ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg hQ.le (mul_nonneg hH.le (mul_nonneg (mul_pos ha hra).le (Y_nonneg ha.le))))
      push_cast at h₂ ⊢; linarith

/-- The parameters of a test are fixed by μ alone: `Fits` holds on every box containing μ. -/
def Good (T : Test) (top : ℕ) (μ f M V h : ℝ) : Prop :=
  ∀ m₀ m₁ : ℕ, (m₀ : ℝ)/16384 ≤ μ → μ ≤ (m₁ : ℝ)/16384 → m₁ ≤ top → Fits T m₀ m₁ f M V h

/-- The value of a test at a point. -/
noncomputable def value (T : Test) (pos : Bool) (a μ f M V h : ℝ) : ℝ :=
  let u := tilt pos μ*a
  Z T.lo pos a (ratio a u) (moment a u) (excess a u) (grow a u) f M V h (T.A₀/1048576) (T.A₁/1048576) (T.b/1048576)

theorem filterK_sound {f : Test → Bool} {T : List Test} : ∀ {k : List Test → Bool}, filterK f T k = true →
    ∃ l, k l = true ∧ ∀ t ∈ T, f t = true ∨ t ∈ l := by
  induction T with
  | nil => intro k h; exact ⟨[],h,by simp⟩
  | cons t T ih =>
    intro k h
    change ite' (f t) (filterK f T k) (filterK f T fun l => k (t :: l)) = true at h
    rw [ite'_eq] at h
    split_ifs at h with ht
    · obtain ⟨l,hl,hT⟩ := ih h
      exact ⟨l,hl,fun s hs => (List.mem_cons.mp hs).elim (fun e => .inl (e ▸ ht)) (hT s)⟩
    · obtain ⟨l,hl,hT⟩ := ih h
      exact ⟨_,hl,fun s hs => (List.mem_cons.mp hs).elim (fun e => .inr (e ▸ List.mem_cons_self))
        fun h => (hT s h).imp_right (List.mem_cons_of_mem _)⟩

theorem cover_sound {pos : Bool} {top : ℕ} (htop : top ≤ 16384) (fuel : ℕ) :
    ∀ {a₀ a₁ m₀ m₁ : ℕ} {T : List Test}, cover pos fuel a₀ a₁ m₀ m₁ T = true → a₁ ≤ 16384 → m₁ ≤ top →
      ∀ {a μ : ℝ}, 0 < a → (a₀ : ℝ)/1024 ≤ a → a ≤ (a₁ : ℝ)/1024 → (m₀ : ℝ)/16384 ≤ μ → μ ≤ (m₁ : ℝ)/16384 →
      ∀ t ∈ T, ∀ {f M V h : ℝ}, Good t top μ f M V h → 0 ≤ value t pos a μ f M V h := by
  induction fuel with
  | zero => intro _ _ _ _ _ h; exact absurd h (by simp [cover])
  | succ n ih =>
    intro a₀ a₁ m₀ m₁ T h hA hm a μ ha b₀ b₁ d₀ d₁ t ht f M V h' hG
    let split (F : List Test) : Bool := List.rec true (fun _ _ _ =>
      ite' (Nat.ble (Nat.mul (Nat.sub a₁ a₀) 16384) (Nat.mul (Nat.mul 2 (Nat.sub m₁ m₀)) (max' 512 a₀)))
        (seq (Nat.div (Nat.add m₀ m₁) 2) fun c =>
          ite' (cover pos n a₀ a₁ m₀ c F) (cover pos n a₀ a₁ c m₁ F) false)
        (seq (Nat.div (Nat.add a₀ a₁) 2) fun c =>
          ite' (cover pos n a₀ c m₀ m₁ F) (cover pos n c a₁ m₀ m₁ F) false)) F
    have hsplit {F : List Test} (hF : split F = true) (htF : t ∈ F) : 0 ≤ value t pos a μ f M V h' := by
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
          · exact ih h₁ hA hc ha b₀ b₁ d₀ h t htF hG
          · exact ih h₂ hA hm ha b₀ b₁ h d₁ t htF hG
        · rw [seq_eq] at hF
          obtain ⟨h₁,h₂⟩ := two hF
          have hc : (a₀+a₁)/2 ≤ 16384 := by
            have h : (a₀ : ℝ) ≤ a₁ := by
              have := b₀.trans b₁; rwa [div_le_div_iff_of_pos_right (by norm_num)] at this
            have : a₀ ≤ a₁ := by exact_mod_cast h
            omega
          rcases le_total a (((a₀+a₁)/2 : ℕ)/1024 : ℝ) with h | h
          · exact ih h₁ hc hm ha b₀ h d₀ d₁ t htF hG
          · exact ih h₂ hA hm ha h b₁ d₀ d₁ t htF hG
    change ite' (Bool.rec true (Bool.rec false (Nat.ble (Nat.mul (Bool.rec m₁ (Nat.sub 16384 m₀) pos) a₁) 4194304)
        (Nat.ble a₁ 1024)) (Nat.ble a₀ 0))
      (bounds' pos a₀ a₁ m₀ m₁ fun B => filterK (test pos a₀ a₁ m₀ m₁ B) T split) (split T) = true at h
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
      obtain ⟨F,hF,hT⟩ := filterK_sound hB
      rcases hT t ht with h | h
      · exact test_sound b₀ b₁ ha (mul_pos (mul_pos ha (Real.exp_pos _)) (N₀_pos ha _)).le hE (hG _ _ d₀ d₁ hm) h
      · exact hsplit hF h
    · exact hsplit h ht

end Chord.AnalyticKernel.MeanBox
