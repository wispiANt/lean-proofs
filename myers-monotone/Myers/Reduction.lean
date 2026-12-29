module

public import Myers.Mixed
public import Myers.Statement

@[expose] public section

/-! The theorem for `s` (and `s+1`) and the four-variable inequality
imply the supporting line for `k = 2s` and `k = 2s+1`. -/
open Finset
namespace Myers
set_option linter.all false

section count
variable {α : Type*} [LinearOrder α] (r : α → α → Prop) [DecidableRel r]
abbrev fl (r : α → α → Prop) : α → α → Prop := fun x y => r y x
/-- number of `r`-chains with `n+1` points -/
def tot (n : ℕ) (V : Finset α) : ℕ := ∑ v ∈ V, ch r n V v
/-- chains counted by their `(s+1)`st point -/
theorem tot_split (s t : ℕ) (V : Finset α) : ∑ v ∈ V, ch r s V v * ch (fl r) t V v = tot r (s + t) V := by
  induction t generalizing s with
  | zero => simp [ch, tot]
  | succ t ih =>
    rw [show s + (t+1) = (s+1) + t by ring, ← ih (s+1)]
    simp only [ch, mul_sum, sum_mul, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
theorem tot_flip (n V) : tot (fl r) n V = tot r n V := by
  have := tot_split r 0 n V
  simpa [ch, tot] using this
end count

section thresh
variable {α : Type*} [LinearOrder α] (red blue : α → α → Prop) [DecidableRel red] [DecidableRel blue]
/-- the supporting lines for `s`, for every set of points -/
def Lines (s : ℕ) : Prop := ∀ (W : Finset α) (r : ℕ), #W * R s r ≤ tot red s W + tot blue s W + s ^ 2 * w (s + 2) r

theorem thresh {s} (hL : Lines red blue s) (W : Finset α) (r) :
    ∑ v ∈ W, (R s r - (ch red s W v + ch blue s W v)) ≤ s ^ 2 * w (s + 2) r := by
  let Z := {v ∈ W | ch red s W v + ch blue s W v < R s r}
  have hZ : Z ⊆ W := filter_subset _ _
  have h1 : ∑ v ∈ W, (R s r - (ch red s W v + ch blue s W v)) ≤ ∑ v ∈ Z, (R s r - (ch red s Z v + ch blue s Z v)) := by
    rw [← sum_subset hZ fun v hv h => by simp only [Z, mem_filter, hv, true_and, not_lt] at h; omega]
    refine sum_le_sum fun v _ => ?_
    have := ch_mono red hZ s v; have := ch_mono blue hZ s v; omega
  have h2 : ∑ v ∈ Z, (R s r - (ch red s Z v + ch blue s Z v)) + (tot red s Z + tot blue s Z) = #Z * R s r := by
    rw [tot, tot, ← sum_add_distrib, ← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun v hv => ?_
    have := ch_mono red hZ s v; have := ch_mono blue hZ s v; have := (mem_filter.1 hv).2; omega
  have := hL Z r; omega
end thresh

/-- `H(x,0)` in the even case -/
def Heven (s x : ℕ) : ℕ → ℕ := P^[s] fun r => R s r - x

section plane
variable {n : ℕ} (π : Equiv.Perm (Fin n))
abbrev Red (x y : Fin n) : Prop := x < y ∧ π x < π y
abbrev Blue (x y : Fin n) : Prop := x < y ∧ π y < π x
instance : IsTrans (Fin n) (Red π) := ⟨fun _ _ _ h k => ⟨h.1.trans k.1, h.2.trans k.2⟩⟩
instance : IsTrans (Fin n) (Blue π) := ⟨fun _ _ _ h k => ⟨h.1.trans k.1, k.2.trans h.2⟩⟩
instance : IsTrans (Fin n) (fl (Red π)) := ⟨fun _ _ _ h k => ⟨k.1.trans h.1, k.2.trans h.2⟩⟩
instance : IsTrans (Fin n) (fl (Blue π)) := ⟨fun _ _ _ h k => ⟨k.1.trans h.1, h.2.trans k.2⟩⟩
instance : Std.Irrefl (Red π) := ⟨fun _ h => lt_irrefl _ h.1⟩
instance : Std.Irrefl (Blue π) := ⟨fun _ h => lt_irrefl _ h.1⟩
instance : Std.Irrefl (fl (Red π)) := ⟨fun _ h => lt_irrefl _ h.1⟩
instance : Std.Irrefl (fl (Blue π)) := ⟨fun _ h => lt_irrefl _ h.1⟩

/-- number of monotone sets with `j+1` points -/
def mono (j : ℕ) (W : Finset (Fin n)) : ℕ := tot (Red π) j W + tot (Blue π) j W

theorem Lines.dirs {s} (h : Lines (Red π) (Blue π) s) :
    Lines (fl (Red π)) (fl (Blue π)) s ∧ Lines (Red π) (fl (Blue π)) s ∧ Lines (Blue π) (fl (Red π)) s := by
  refine ⟨fun W r => ?_, fun W r => ?_, fun W r => ?_⟩ <;>
  · have := h W r
    have a : tot (fl (Red π)) s W = tot (Red π) s W := tot_flip _ _ _
    have b : tot (fl (Blue π)) s W = tot (Blue π) s W := tot_flip _ _ _
    try rw [a]
    try rw [b]
    omega

/-- One of the two chain sums. -/
theorem same (red blue : Fin n → Fin n → Prop) [DecidableRel red] [DecidableRel blue] {s} (hL : Lines red blue s) (c h : ℕ) :
    ∑ v, P^[c] (fun r => R s r - (ch red s univ v + ch blue s univ v)) h ≤ s^2 * w (s + c + 2) h := by
  rw [← congrFun (Pit_sum univ (fun v r => R s r - (ch red s univ v + ch blue s univ v)) c) h]
  refine (Pit_mono (thresh red blue hL univ) c h).trans ?_
  rw [Pit_smul, Pit_w, show c + (s+2) = s + c + 2 by ring]

/-- Even case. -/
theorem reduction_even (s h : ℕ) (hL : Lines (Red π) (Blue π) s)
    (hΨ : ∀ a b c d : ℕ, w (2*s+1) h ≤ a*c + b*d + Heven s (a+b) h + Heven s (c+d) h + Heven s (a+d) h + Heven s (b+c) h) :
    n * w (2*s+1) h ≤ mono π (2*s) univ + (2*s)^2 * w (2*s+2) h := by
  obtain ⟨h1, h2, h3⟩ := hL.dirs
  have := sum_le_sum fun v (_ : v ∈ (univ : Finset (Fin n))) =>
    hΨ (ch (Red π) s univ v) (ch (Blue π) s univ v) (ch (fl (Red π)) s univ v) (ch (fl (Blue π)) s univ v)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, tot_split, ← two_mul] at this
  have e1 := same _ _ hL s h; have e2 := same _ _ h1 s h; have e3 := same _ _ h2 s h; have e4 := same _ _ h3 s h
  rw [show s + s + 2 = 2*s+2 by ring] at e1 e2 e3 e4
  unfold mono; unfold Heven at this; nlinarith

/-- Odd case. -/
theorem reduction_odd (s h : ℕ) (hL : Lines (Red π) (Blue π) s) (hL' : Lines (Red π) (Blue π) (s+1))
    (hΨ : ∀ a b c d : ℕ, w (2*s+2) h ≤ a*c + b*d + Hodd s (a+b) 0 h + Hodd s 0 (c+d) h + Hodd s a d h + Hodd s b c h) :
    n * w (2*s+2) h ≤ mono π (2*s+1) univ + (2*s+1)^2 * w (2*s+3) h := by
  obtain ⟨h1, h2, h3⟩ := hL.dirs
  have h1' := hL'.dirs.1
  have := sum_le_sum fun v (_ : v ∈ (univ : Finset (Fin n))) =>
    hΨ (ch (Red π) s univ v) (ch (Blue π) s univ v) (ch (fl (Red π)) (s+1) univ v) (ch (fl (Blue π)) (s+1) univ v)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, tot_split] at this
  -- the two unmixed sums
  have e1 := same _ _ hL (s+1) h
  have e2 := same _ _ h1' s h
  rw [show s + (s+1) + 2 = 2*s+3 by ring] at e1
  rw [show s + 1 + s + 2 = 2*s+3 by ring] at e2
  have f1 : ∀ x, Hodd s x 0 h = P^[s+1] (fun r => R s r - x) h := fun x => by simp [Hodd]
  have f2 : ∀ y, Hodd s 0 y h = P^[s] (fun r => R (s+1) r - y) h := fun y => by
    unfold Hodd R; rw [w_succ (s+1)]; simp
  simp only [f1, f2] at this
  -- the two mixed sums; the points are read from bottom to top, or from top to bottom
  have e3 : ∑ v, Hodd s (ch (Red π) s univ v) (ch (fl (Blue π)) (s+1) univ v) h ≤ s*(s+1)*w (2*s+3) h := by
    letI : LinearOrder (Fin n) := LinearOrder.lift' π π.injective
    refine @mixed (Fin n) this (Red π) (fl (Blue π)) _ _ _ _ _ _ s h univ (fun x v hx => ?_) (fun W _ r => thresh _ _ h2 W r)
    have hx' : π x < π v := hx
    have hne : x ≠ v := fun e => by subst e; exact lt_irrefl _ hx'
    rcases lt_or_gt_of_ne (fun e : x.1 = v.1 => hne (Fin.ext e)) with h | h
    · exact Or.inl ⟨h, hx'⟩
    · exact Or.inr ⟨h, hx'⟩
  have e4 : ∑ v, Hodd s (ch (Blue π) s univ v) (ch (fl (Red π)) (s+1) univ v) h ≤ s*(s+1)*w (2*s+3) h := by
    letI : LinearOrder (Fin n) := LinearOrder.lift' (OrderDual.toDual ∘ π) (OrderDual.toDual.injective.comp π.injective)
    refine @mixed (Fin n) this (Blue π) (fl (Red π)) _ _ _ _ _ _ s h univ (fun x v hx => ?_) (fun W _ r => thresh _ _ h3 W r)
    have hx' : π v < π x := hx
    have hne : x ≠ v := fun e => by subst e; exact lt_irrefl _ hx'
    rcases lt_or_gt_of_ne (fun e : x.1 = v.1 => hne (Fin.ext e)) with h | h
    · exact Or.inl ⟨h, hx'⟩
    · exact Or.inr ⟨h, hx'⟩
  unfold mono
  rw [show s + (s+1) = 2*s+1 by ring] at this
  nlinarith

/-! ### Chains are monotone sets -/
theorem ch_card (r : Fin n → Fin n → Prop) [DecidableRel r] [IsTrans (Fin n) r] (hlt : ∀ x y, r x y → x < y)
    (j : ℕ) (v : Fin n) : ch r j univ v =
      #((powersetCard j (univ : Finset (Fin n))).filter fun s : Finset (Fin n) =>
        (∀ x ∈ s, r x v) ∧ ∀ x ∈ s, ∀ y ∈ s, x < y → r x y) := by
  induction j generalizing v with
  | zero => rw [ch, powersetCard_zero, filter_true_of_mem] <;> simp
  | succ j ih =>
    rw [ch, sum_congr rfl fun x _ => ih x, ← card_sigma]
    refine card_bij' (fun a _ => insert a.1 a.2) (fun s _ => if h : s.Nonempty then ⟨s.max' h, s.erase (s.max' h)⟩ else ⟨v, ∅⟩) ?_ ?_ ?_ ?_
    · rintro ⟨x, s⟩ h
      simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ] at h ⊢
      obtain ⟨h1, h2, h3, h4⟩ := h
      have hx : x ∉ s := fun hx => lt_irrefl _ (hlt _ _ (h3 x hx))
      refine ⟨by rw [card_insert_of_notMem hx, h2], ?_, ?_⟩
      · simp only [mem_insert, forall_eq_or_imp]; exact ⟨h1, fun y hy => _root_.trans (h3 y hy) h1⟩
      · simp only [mem_insert, forall_eq_or_imp]
        exact ⟨⟨fun h => absurd h (lt_irrefl _), fun y hy h => absurd (hlt _ _ (h3 y hy)) h.asymm⟩,
          fun y hy => ⟨fun _ => h3 y hy, fun z hz => h4 y hy z hz⟩⟩
    · intro s h
      simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ] at h
      obtain ⟨h2, h3, h4⟩ := h
      have hs : s.Nonempty := card_pos.1 (by omega)
      simp only [hs, dif_pos, mem_sigma, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
      refine ⟨h3 _ (s.max'_mem hs), by rw [card_erase_of_mem (s.max'_mem hs)]; omega, fun x hx => ?_, fun x hx y hy => ?_⟩
      · have := mem_erase.1 hx
        exact h4 x this.2 _ (s.max'_mem hs) (lt_of_le_of_ne (s.le_max' x this.2) this.1)
      · exact h4 x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
    · rintro ⟨x, s⟩ h
      simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have hx : x ∉ s := fun hx => lt_irrefl _ (hlt _ _ (h3 x hx))
      have hm : (insert x s).max' (insert_nonempty _ _) = x :=
        le_antisymm (max'_le _ _ _ fun y hy => by
          rcases mem_insert.1 hy with rfl | hy
          · exact le_rfl
          · exact (hlt _ _ (h3 y hy)).le) (le_max' _ _ (mem_insert_self _ _))
      simp only [insert_nonempty, dif_pos, hm, erase_insert hx]
    · intro s h
      simp only [mem_filter, mem_powersetCard] at h
      have hs : s.Nonempty := card_pos.1 (by omega)
      simp only [hs, dif_pos]; exact insert_erase (s.max'_mem hs)

theorem tot_card (r : Fin n → Fin n → Prop) [DecidableRel r] [IsTrans (Fin n) r] (hlt : ∀ x y, r x y → x < y) (j : ℕ) :
    tot r j univ = #((powersetCard (j+1) (univ : Finset (Fin n))).filter fun s : Finset (Fin n) => ∀ x ∈ s, ∀ y ∈ s, x < y → r x y) := by
  -- add a last point `v` to the chain
  rw [tot, sum_congr rfl fun v _ => ch_card r hlt j v, ← card_sigma]
  refine card_bij' (fun a _ => insert a.1 a.2) (fun s h =>
      have hs : s.Nonempty := card_pos.1 (by have := (mem_powersetCard.1 (mem_filter.1 h).1).2; omega)
      ⟨s.max' hs, s.erase (s.max' hs)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨x, s⟩ h
    simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ] at h ⊢
    obtain ⟨h2, h3, h4⟩ := h
    have hx : x ∉ s := fun hx => lt_irrefl _ (hlt _ _ (h3 x hx))
    refine ⟨by rw [card_insert_of_notMem hx, h2], ?_⟩
    simp only [mem_insert, forall_eq_or_imp]
    exact ⟨⟨fun h => absurd h (lt_irrefl _), fun y hy h => absurd (hlt _ _ (h3 y hy)) h.asymm⟩,
      fun y hy => ⟨fun _ => h3 y hy, fun z hz => h4 y hy z hz⟩⟩
  · intro s h
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at h
    obtain ⟨h2, h4⟩ := h
    have hs : s.Nonempty := card_pos.1 (by omega)
    simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    refine ⟨by rw [card_erase_of_mem (s.max'_mem hs)]; omega, fun x hx => ?_, fun x hx y hy => ?_⟩
    · have := mem_erase.1 hx
      exact h4 x this.2 _ (s.max'_mem hs) (lt_of_le_of_ne (s.le_max' x this.2) this.1)
    · exact h4 x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
  · rintro ⟨x, s⟩ h
    simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ] at h
    obtain ⟨h2, h3, h4⟩ := h
    have hx : x ∉ s := fun hx => lt_irrefl _ (hlt _ _ (h3 x hx))
    have hm : (insert x s).max' (insert_nonempty _ _) = x :=
      le_antisymm (max'_le _ _ _ fun y hy => by
        rcases mem_insert.1 hy with rfl | hy
        · exact le_rfl
        · exact (hlt _ _ (h3 y hy)).le) (le_max' _ _ (mem_insert_self _ _))
    simp only [hm, erase_insert hx]
  · intro s h
    simp only [mem_filter, mem_powersetCard] at h
    exact insert_erase (s.max'_mem (card_pos.1 (by omega)))

/-- the chain count is the count in the final statement -/
theorem mono_eq (j : ℕ) (hj : 0 < j) : mono π j univ = monoCount π (j+1) := by
  rw [mono, tot_card (Red π) (fun _ _ h => h.1), tot_card (Blue π) (fun _ _ h => h.1), monoCount, ← card_union_of_disjoint, ← filter_or]
  · congr 1; ext s
    simp only [mem_filter, StrictMonoOn, StrictAntiOn, mem_coe]
    refine and_congr_right fun _ => or_congr ?_ ?_
    · exact ⟨fun h x hx y hy hxy => (h x hx y hy hxy).2, fun h x hx y hy hxy => ⟨hxy, h hx hy hxy⟩⟩
    · exact ⟨fun h x hx y hy hxy => (h x hx y hy hxy).2, fun h x hx y hy hxy => ⟨hxy, h hx hy hxy⟩⟩
  · rw [disjoint_filter]
    intro s hs h1 h2
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (show 1 < #s by have := (mem_powersetCard.1 hs).2; omega)
    rcases lt_or_gt_of_ne hab with h | h
    · exact lt_asymm (h1 a ha b hb h).2 (h2 a ha b hb h).2
    · exact lt_asymm (h1 b hb a ha h).2 (h2 b hb a ha h).2
end plane
end Myers
