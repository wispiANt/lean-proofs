module

public import Joined.LastStretch.State

@[expose] public section

open Finset
namespace LastStretch
variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {E : ι → Finset (Finset ℕ)} {d r t z m n : ℕ} {i : ι}

/-- closed under replacing an element by a smaller point `≥ z` -/
def LS (z : ℕ) (G : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ G, ∀ y ∈ A, ∀ x, z ≤ x → x < y → x ∉ A → insert x (A.erase y) ∈ G

/-- padded families -/
def Ds (z m : ℕ) (E : ι → Finset (Finset ℕ)) (i : ι) (Q : Finset ℕ) : Prop :=
  ∃ A ∈ E i, A ⊆ Ico z (z+m+1) ∧ Q \ range z ⊆ A

/-- missing from `G` -/
noncomputable def me (G : Finset (Finset ℕ)) (A : Finset ℕ) : ℝ := if A ∈ G then 0 else 1

theorem me_nonneg (G : Finset (Finset ℕ)) (A : Finset ℕ) : 0 ≤ me G A := by unfold me; split_ifs <;> norm_num
theorem me_le (G : Finset (Finset ℕ)) (A : Finset ℕ) : me G A ≤ 1 := by unfold me; split_ifs <;> norm_num

theorem ds_inc (h : LS z (E i)) : Inc (range (z+m+1)) (ms (Ds z m E) i) := by
  intro Q hQ x hx y hy hyQ hxy
  by_cases hD : Ds z m E i (insert y (Q.erase x))
  · have : Ds z m E i Q := by
      obtain ⟨A, hA, hAs, hQA⟩ := hD
      by_cases hxz : x < z
      · refine ⟨A, hA, hAs, fun p hp => hQA ?_⟩
        obtain ⟨p1, p2⟩ := mem_sdiff.mp hp
        refine mem_sdiff.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨?_, p1⟩), p2⟩
        rintro rfl; exact p2 (mem_range.mpr hxz)
      · push Not at hxz
        have hyA : y ∈ A := hQA (mem_sdiff.mpr ⟨mem_insert_self _ _, by rw [mem_range]; omega⟩)
        have hsub : ∀ p ∈ Q \ range z, p ≠ x → p ∈ A ∧ p ≠ y := by
          intro p hp hpx
          obtain ⟨p1, p2⟩ := mem_sdiff.mp hp
          exact ⟨hQA (mem_sdiff.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hpx, p1⟩), p2⟩), fun e => hyQ (e ▸ p1)⟩
        by_cases hxA : x ∈ A
        · refine ⟨A, hA, hAs, fun p hp => ?_⟩
          by_cases hpx : p = x
          · exact hpx ▸ hxA
          · exact (hsub p hp hpx).1
        · refine ⟨_, h A hA y hyA x hxz hxy hxA, ?_, fun p hp => ?_⟩
          · refine insert_subset ?_ ((erase_subset _ _).trans hAs)
            have := mem_range.mp (hQ hx)
            exact mem_Ico.mpr ⟨hxz, this⟩
          · by_cases hpx : p = x
            · rw [hpx]; exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_erase.mpr ⟨(hsub p hp hpx).2, (hsub p hp hpx).1⟩)
    rw [ms_of this]; exact ms_nonneg _ _
  · rw [ms_not hD]; exact ms_le _ _

theorem ds_dep (A B : Finset ℕ) (h : A \ range z = B \ range z) : ms (Ds z m E) i A = ms (Ds z m E) i B := by
  have : Ds z m E i A ↔ Ds z m E i B := by unfold Ds; rw [h]
  by_cases hB : Ds z m E i B
  · rw [ms_of hB, ms_of (this.mpr hB)]
  · rw [ms_not hB, ms_not (this.not.mpr hB)]

/-- **Lemma 1(b)** -/
theorem no_rainbow (hI : I.card = r) (hM : r * d = z+m+1)
    (hUB : ∀ X : ι → Finset ℕ, (∀ i ∈ I, X i ∈ E i) → (I.biUnion X).card ≤ m) :
    ¬ Rainbow d I (range (z+m+1)) (Ds z m E) := by
  rintro ⟨Q, h1, h2⟩
  have hc : (I.biUnion Q).card = z+m+1 := by
    rw [card_biUnion fun i hi j hj hij => h2 i hi j hj hij, sum_congr rfl fun i hi => (h1 i hi).2.1,
      sum_const, hI, smul_eq_mul, hM]
  have hU : I.biUnion Q = range (z+m+1) :=
    eq_of_subset_of_card_le (biUnion_subset.mpr fun i hi => (h1 i hi).1) (by rw [hc, card_range])
  have h3 : ∀ i ∈ I, ∃ A ∈ E i, A ⊆ Ico z (z+m+1) ∧ Q i \ range z ⊆ A := fun i hi => (h1 i hi).2.2
  choose! A a1 a2 a3 using h3
  have h4 : Ico z (z+m+1) ⊆ I.biUnion A := by
    intro p hp
    obtain ⟨p1, p2⟩ := mem_Ico.mp hp
    have : p ∈ I.biUnion Q := by rw [hU]; exact mem_range.mpr p2
    obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp this
    exact mem_biUnion.mpr ⟨i, hi, a3 i hi (mem_sdiff.mpr ⟨hpi, by rw [mem_range]; omega⟩)⟩
  have h5 := (card_le_card h4).trans (hUB A a1)
  rw [Nat.card_Ico] at h5; omega

/-- **Lemma 1(c)**, the completion argument: pads only help -/
theorem pad {φ : Finset ℕ → ℝ} (hmono : ∀ A B : Finset ℕ, A ⊆ B → φ A ≤ φ B)
    (hpad : ∀ A : Finset ℕ, ∀ p < z, φ (insert p A) = φ A) {a s : ℕ} (hs : z + a ≤ s) :
    avg (range s) a φ ≤ avg (Ico z s) a φ := by
  have key : ∀ q, q ≤ z → avg (Ico (z-q) s) a φ ≤ avg (Ico z s) a φ := by
    intro q
    induction q with
    | zero => intro _; exact le_rfl
    | succ q ih =>
      intro hq
      refine le_trans ?_ (ih (by omega))
      rcases a with _ | b
      · simp [avg_zero]
      set p := z - (q+1) with hp
      have hpz : z - q = p + 1 := by omega
      have hpV : p ∈ Ico p s := mem_Ico.mpr ⟨le_rfl, by omega⟩
      have hVe : (Ico p s).erase p = Ico (p+1) s := by
        ext x; simp only [mem_erase, mem_Ico]; omega
      have hc : (Ico p s).card = s - p := Nat.card_Ico _ _
      have hc' : (Ico (p+1) s).card = s - (p+1) := Nat.card_Ico _ _
      rw [hpz, avg_split hpV (by omega), hVe]
      have h1 : avg (Ico (p+1) s) b (fun A => φ (insert p A)) ≤ avg (Ico (p+1) s) (b+1) φ := by
        rw [avg_congr (g := φ) fun A _ _ => hpad A p (by omega), ← avg_tower (c := b+1) (by omega) (by omega) φ]
        refine avg_mono fun A _ hA => avg_le (by omega) fun B hB _ => hmono B A hB
      have h2 : 0 ≤ ((b:ℝ)+1)/(Ico p s).card := by positivity
      nlinarith
  have := key z le_rfl
  rwa [Nat.sub_self, ← range_eq_Ico] at this

theorem ds_mono (A B : Finset ℕ) (h : A ⊆ B) : ms (Ds z m E) i A ≤ ms (Ds z m E) i B := by
  by_cases hD : Ds z m E i B
  · obtain ⟨X, x1, x2, x3⟩ := hD
    have : Ds z m E i A := ⟨X, x1, x2, (sdiff_subset_sdiff h Subset.rfl).trans x3⟩
    rw [ms_of this]; exact ms_nonneg _ _
  · rw [ms_not hD]; exact ms_le _ _

theorem ds_pad (A : Finset ℕ) (p : ℕ) (hp : p < z) : ms (Ds z m E) i (insert p A) = ms (Ds z m E) i A :=
  ds_dep _ _ (insert_sdiff_of_mem _ (mem_range.mpr hp))

theorem ds_le_me {A : Finset ℕ} (h : A ⊆ Ico z (z+m+1)) : ms (Ds z m E) i A ≤ me (E i) A := by
  unfold me
  split_ifs with hA
  · rw [ms_of (⟨A, hA, h, sdiff_subset⟩ : Ds z m E i A)]
  · exact ms_le _ _

/-- missing proportion of `D_i` below the last point, and allowed proportion at the last point -/
noncomputable def xx (z m d : ℕ) (G : Finset (Finset ℕ)) : ℝ := avg (Ico z (z+m)) d (me G)
noncomputable def bb (z d s : ℕ) (G : Finset (Finset ℕ)) : ℝ :=
  avg (Ico z s) (d-1) (fun A => me G (insert s A))

theorem mean_ds (hd : d ≤ m) : avg (range (z+m)) d (ms (Ds z m E) i) ≤ xx z m d (E i) := by
  refine (pad ds_mono (fun A p hp => ds_pad A p hp) (by omega)).trans (avg_mono fun A hA _ => ds_le_me ?_)
  exact hA.trans (Ico_subset_Ico_right (by omega))

theorem range_top : top (range (z+m+1)) = z+m :=
  top_eq (by simp) fun x hx => by have := mem_range.mp hx; omega

theorem ld_ds (hd : d ≤ m) : ld (range (z+m+1)) d (ms (Ds z m E) i) ≤ bb z d (z+m) (E i) := by
  unfold ld bb
  have e : (range (z+m+1)).erase (z+m) = range (z+m) := by
    rw [range_add_one, erase_insert notMem_range_self]
  rw [range_top, e]
  refine (pad (φ := fun A => ms (Ds z m E) i (insert (z+m) A)) (fun A B h => ds_mono _ _ (insert_subset_insert _ h))
    (fun A p hp => ?_) (by omega)).trans (avg_mono fun A hA _ => ds_le_me ?_)
  · change ms (Ds z m E) i (insert (z+m) (insert p A)) = _
    rw [insert_comm]; exact ds_pad _ p hp
  · exact insert_subset (mem_Ico.mpr ⟨by omega, by omega⟩) (hA.trans (Ico_subset_Ico_right (by omega)))

/-! ### sizes, (5.1) -/

theorem me_inc {V : Finset ℕ} (h : LS z (E i)) (hV : ∀ x ∈ V, z ≤ x) : Inc V (me (E i)) := by
  intro A hA x hx y _ hyA hxy
  by_cases hD : insert y (A.erase x) ∈ E i
  · have hy' : y ∉ A.erase x := fun e => hyA (mem_of_mem_erase e)
    have := h _ hD y (mem_insert_self _ _) x (hV x (hA hx)) hxy
      (by rw [mem_insert]; exact fun e => e.elim hxy.ne (notMem_erase _ _))
    rw [erase_insert hy', insert_erase hx] at this
    unfold me; rw [ite_eq_left this]; split_ifs <;> norm_num
  · unfold me; rw [ite_eq_right hD]; split_ifs <;> norm_num

theorem bb_step (h : LS z (E i)) {s : ℕ} (hs : z + d ≤ s) : bb z d s (E i) ≤ bb z d (s+1) (E i) := by
  unfold bb
  have hVs : s ∈ Ico z (s+1) := mem_Ico.mpr ⟨by omega, by omega⟩
  have hVe : (Ico z (s+1)).erase s = Ico z s := by ext x; simp only [mem_erase, mem_Ico]; omega
  have hc : (Ico z (s+1)).card = s + 1 - z := Nat.card_Ico _ _
  have hc' : (Ico z s).card = s - z := Nat.card_Ico _ _
  have hF : Inc (Ico z (s+2)) (me (E i)) := me_inc h fun x hx => (mem_Ico.mp hx).1
  have hsV : Ico z s ⊆ Ico z (s+2) := Ico_subset_Ico_right (by omega)
  have hs2 : s ∈ Ico z (s+2) := mem_Ico.mpr ⟨by omega, by omega⟩
  have hs3 : s+1 ∈ Ico z (s+2) := mem_Ico.mpr ⟨by omega, by omega⟩
  have hle : ∀ A ⊆ Ico z s, me (E i) (insert s A) ≤ me (E i) (insert (s+1) A) := by
    intro A hA
    have a1 : s ∉ A := fun e => by have := mem_Ico.mp (hA e); omega
    have a2 : s+1 ∉ A := fun e => by have := mem_Ico.mp (hA e); omega
    have := hF (insert s A) (insert_subset hs2 (hA.trans hsV)) s (mem_insert_self _ _) (s+1) hs3
      (by rw [mem_insert]; exact fun e => e.elim (by omega) a2) (by omega)
    rwa [erase_insert a1] at this
  rcases hd : d - 1 with _ | b
  · simpa [avg_zero] using hle ∅ (empty_subset _)
  rw [avg_split hVs (by omega), hVe]
  have h5 : avg (Ico z s) (b+1) (fun A => me (E i) (insert s A)) ≤
      avg (Ico z s) b (fun A => me (E i) (insert (s+1) (insert s A))) := by
    have hi := hF.ins hs2
    have := inc_last (V := Ico z s) (m := s+1) (a := b) (fun x hx => by have := mem_Ico.mp hx; omega)
      (fun e => by have := mem_Ico.mp e; omega) (hi.mono fun x hx => ?_) (by omega)
    · exact this.trans (le_of_eq (avg_congr fun A _ _ => by rw [insert_comm]))
    · simp only [mem_insert, mem_erase, mem_Ico] at hx ⊢; omega
  have h6 := avg_mono (V := Ico z s) (a := b+1) fun A hA _ => hle A hA
  set q := ((b:ℝ)+1) / (Ico z (s+1)).card
  have q0 : 0 ≤ q := by positivity
  have q1 : q ≤ 1 := by
    simp only [q]
    rw [div_le_one (by exact_mod_cast (by omega : 0 < (Ico z (s+1)).card))]
    exact_mod_cast (by omega : b + 1 ≤ (Ico z (s+1)).card)
  have := mul_le_mul_of_nonneg_left h5 q0
  have := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ 1 - q)
  linarith

theorem bb_le (h : LS z (E i)) (hd : d ≤ m) (j : ℕ) : bb z d (z+m) (E i) ≤ bb z d (z+m+j) (E i) := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (bb_step h (by omega))

theorem count_level (h : LS z (E i)) (hd1 : 1 ≤ d) (hd : d ≤ m) (j : ℕ) :
    ∑ A ∈ (Ico z (z+m+j)).powersetCard d, (1 - me (E i) A) ≤
      m.choose d * (1 - xx z m d (E i)) +
        ((m+j).choose d - m.choose d) * (1 - bb z d (z+m) (E i)) := by
  induction j with
  | zero =>
    have hc : (Ico z (z+m)).card = m := by rw [Nat.card_Ico]; omega
    have h1 : (0:ℝ) < m.choose d := by exact_mod_cast Nat.choose_pos hd
    simp only [Nat.add_zero, sub_self, zero_mul, add_zero]
    rw [sum_sub_distrib, sum_const, card_powersetCard, hc, xx, avg, hc]
    refine le_of_eq ?_
    simp only [nsmul_eq_mul]; field_simp
  | succ j ih =>
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    set s := z+m+j with hs
    have hIn : Ico z (s+1) = insert s (Ico z s) := by ext x; simp only [mem_insert, mem_Ico]; omega
    have hsn : s ∉ Ico z s := by simp
    have hc : (Ico z s).card = m + j := by rw [Nat.card_Ico]; omega
    have h1 : ∑ A ∈ (Ico z (z+m+(j+1))).powersetCard (e+1), (1 - me (E i) A) =
        ∑ A ∈ (Ico z s).powersetCard (e+1), (1 - me (E i) A) +
        ∑ A ∈ (Ico z s).powersetCard e, (1 - me (E i) (insert s A)) := by
      rw [show z+m+(j+1) = s+1 by omega, hIn, powersetCard_succ_insert hsn, sum_union]
      · congr 1
        refine sum_image fun A hA B hB hAB => ?_
        have h1 : ∀ A ∈ ((Ico z s).powersetCard e : Finset _), s ∉ A := fun A hA h =>
          hsn ((mem_powersetCard.mp hA).1 h)
        rw [← erase_insert (h1 A hA), hAB, erase_insert (h1 B hB)]
      · rw [disjoint_left]
        intro S hS hS'
        obtain ⟨A, -, rfl⟩ := mem_image.mp hS'
        exact hsn ((mem_powersetCard.mp hS).1 (mem_insert_self _ _))
    have hch : (0:ℝ) < (m+j).choose e := by exact_mod_cast Nat.choose_pos (by omega)
    have h2 : ∑ A ∈ (Ico z s).powersetCard e, (1 - me (E i) (insert s A)) =
        (m+j).choose e * (1 - bb z (e+1) s (E i)) := by
      rw [sum_sub_distrib, sum_const, card_powersetCard, hc, bb, avg, hc]
      simp only [nsmul_eq_mul, Nat.add_sub_cancel]; field_simp
    have h3 := bb_le h hd j
    have h4 : (((m+(j+1)).choose (e+1) : ℕ):ℝ) = (m+j).choose e + (m+j).choose (e+1) := by
      rw [show m+(j+1) = (m+j)+1 by omega, Nat.choose_succ_succ]; push_cast; rfl
    rw [h1, h2, h4]
    have h5 : ((m+j).choose e:ℝ) * (1 - bb z (e+1) s (E i)) ≤ (m+j).choose e * (1 - bb z (e+1) (z+m) (E i)) := by
      gcongr
    linarith

theorem card_eq_level (hE : ∀ A ∈ E i, A ⊆ Ico z (z+m+t) ∧ A.card = d) :
    ((E i).card : ℝ) = ∑ A ∈ (Ico z (z+m+t)).powersetCard d, (1 - me (E i) A) := by
  have h1 : ∀ A, 1 - me (E i) A = if A ∈ E i then (1:ℝ) else 0 := fun A => by
    unfold me; split_ifs <;> norm_num
  simp only [h1]
  rw [sum_ite_mem, inter_eq_right.mpr fun A hA => mem_powersetCard.mpr (hE A hA)]
  simp

theorem xx_le_bb (h : LS z (E i)) (hd1 : 1 ≤ d) (hd : d ≤ m) : xx z m d (E i) ≤ bb z d (z+m) (E i) := by
  have := inc_last (V := Ico z (z+m)) (m := z+m) (a := d-1) (f := me (E i))
    (fun x hx => (mem_Ico.mp hx).2) (by simp)
    (me_inc h fun x hx => by rcases mem_insert.mp hx with h | h
                             · omega
                             · exact (mem_Ico.mp h).1) (by rw [Nat.card_Ico]; omega)
  rwa [show d - 1 + 1 = d by omega] at this

/-- ratio of binomials -/
theorem binom_ratio (hd : d ≤ m) : ∀ t : ℕ, (t:ℝ) * (d/(m+1)) ≤ 1 →
    ((m+t).choose d : ℝ) * (1 - t * (d/(m+1))) ≤ m.choose d := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    set δ : ℝ := d/(m+1) with hδ
    have hδ0 : 0 ≤ δ := by positivity
    push_cast at ht ⊢
    have h1 := ih (by linarith)
    have h2 : (((m+t+1).choose d : ℕ):ℝ) * (m+t+1-d) = (m+t).choose d * (m+t+1) := by
      have := Nat.choose_mul_succ_eq (m+t) d
      have e : (((m+t+1-d : ℕ)):ℝ) = m+t+1-d := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← e]; exact_mod_cast this.symm
    have hp : (0:ℝ) < m+t+1 := by positivity
    have h3 : ((m+t).choose d:ℝ) = (m+t+1).choose d * (1 - d/(m+t+1)) := by
      field_simp; linarith
    have h4 : (d:ℝ)/(m+t+1) ≤ δ := by
      rw [hδ]; gcongr; linarith [(Nat.cast_nonneg t : (0:ℝ) ≤ t)]
    have h5 : (0:ℝ) ≤ (m+t+1).choose d := Nat.cast_nonneg _
    refine le_trans ?_ h1
    rw [h3, ← Nat.add_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h5
    have h6 : 0 ≤ (δ - d/(m+t+1)) * (1 - t*δ) := mul_nonneg (by linarith) (by linarith)
    have h7 : 0 ≤ t*δ*δ := by positivity
    nlinarith

end LastStretch
