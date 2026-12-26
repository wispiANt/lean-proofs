module

public import LST.TailEstimate

@[expose] public section

namespace LST
open Finset
variable {t i j m n : ℕ} {p z : ℝ} {A B : Family n}

theorem threshold_partner (ht : 1 ≤ t) (hn : n = t+i+j)
    (h : Cross t A B) (ha : A = threshold n (n-i)) : B ⊆ threshold n (n-j) := by
  intro b hb
  obtain ⟨a,_,hs,he⟩ := exists_subsuperset_card_eq (empty_subset b)
    (show (∅ : Point n).card ≤ min i b.card by simp) (min_le_right i _)
  have e : aᶜ ∈ A := by
    rw [ha,mem_threshold,card_compl,Fintype.card_fin,he]
    omega
  have h1 := h _ e _ hb
  rw [inter_comm,← sdiff_eq_inter_compl,card_sdiff_of_subset hs,he] at h1
  rw [mem_threshold]
  omega

theorem pad_block (I : Point n) : pad (block t i I) = block t i (incl I) := by
  ext a
  rw [mem_pad,mem_block,mem_block,← incl_card]
  have e : incl (proj a ∩ I) = a ∩ incl I := by
    ext j
    induction j using Fin.lastCases <;> simp [proj]
  rw [e]

theorem Common.pad_pair (h : Common t i A B) : Common t i (pad A) (pad B) := by
  obtain ⟨I,he,rfl,rfl⟩ := h
  exact ⟨incl I,by rwa [incl_card],pad_block _,pad_block _⟩

theorem Partners.unpad {C D : Family (m+1)} (h : Partners t C D)
    (ha : C = pad (lower C)) (hb : D = pad (lower D)) : Partners t (lower C) (lower D) := by
  have a : upper C = lower C := by exact (congrArg upper ha).trans (pad_upper _)
  have b : upper D = lower D := by exact (congrArg upper hb).trans (pad_upper _)
  exact ⟨a ▸ upper_ne h.ai h.an,b ▸ upper_ne h.bi h.bn,h.ai.sections.1,h.bi.sections.1,
    h.sa.sections.1,h.sb.sections.1,b ▸ h.cross.sections.1⟩

theorem common_full (hn : n = t+2*i) (ha : A = threshold n (n-i))
    (hb : B = threshold n (n-i)) : Common t i A B := by
  have e : threshold n (n-i) = block t i univ := by
    ext a
    rw [mem_block,mem_threshold,inter_univ,show n-i = t+i by omega]
  exact ⟨univ,by simpa,ha.trans e,hb.trans e⟩

theorem Law.even {s : ℕ} (h : Law t p z) (hn : n = t+2*s)
    (hi : ∀ i < s, eta t i ≤ z) (hc : Partners t A B)
    (ha : μ p A = H p n s) (hb : μ p B = H p n s) :
    Common t s A B ∨ (z < eta t s ∧ ∃ (m : ℕ) (e : n = m+1),
      ∃ C D : Family m, A = e.symm ▸ pad C ∧ B = e.symm ▸ pad D) := by
  cases s with
  | zero => exact .inl (full_only (by omega) hc.cross hc.an hc.bn)
  | succ i =>
    obtain _|m := n
    · omega
    have one {C D : Family (m+1)} (hd : Partners t C D) (ec : μ p C = H p (m+1) (i+1))
        (ed : μ p D = H p (m+1) (i+1)) :
        C = threshold (m+1) (m+1-(i+1)) ∨ C = pad (lower C) ∧ z < eta t (i+1) := by
      have ei := hi i (by omega)
      have ex : level p (m+1) (i+1) 1 = μ p C := by rw [level_one,ec]
      have ey : μ p D = graph t p z (m+1) i (i+1) 1 := by
        simp [graph,ed,h.flat_total ei le_rfl]
      rcases (h.interval (by omega : m = t+i+(i+1)) ei C D hd 1 zero_le_one le_rfl ex.le).2 ex ey
        with ⟨_,k,ek⟩|⟨ep,eq⟩
      · exact .inl (threshold_unique h.pos h.unit (by omega) ec ⟨k,ek⟩)
      · exact .inr ⟨ep,lt_of_not_ge fun e => (share_lt (by omega : i < m)).ne (eq e).1.symm⟩
    have force {C D : Family (m+1)} (hd : Partners t C D)
        (ed : μ p D = H p (m+1) (i+1)) (ec : C = threshold (m+1) (m+1-(i+1))) :
        D = threshold (m+1) (m+1-(i+1)) := by
      have := h.size
      exact mass_injective h.pos h.unit
        (threshold_partner (by omega) (by omega) hd.cross ec) (by rw [threshold_mass p (by omega),ed])
    rcases one hc ha hb with e|⟨e,hh⟩
    · exact .inl (common_full hn e (force hc hb e))
    rcases one hc.symm hb ha with f|⟨f,_⟩
    · exact .inl (common_full hn (force hc.symm ha f) f)
    exact .inr ⟨hh,m,rfl,lower A,lower B,e,f⟩


theorem Law.diagonal (h : Law t p z) (hi : eta t i ≤ z) :
    1-arc (eta t i*eta t i) p ≤ p := by
  have hp := h.pos
  have hq := h.unit
  have e := h.ep i
  have a := h.eu i
  have d := arcDen_pos (mul_pos e e) ((mul_le_of_le_one_left e.le a.le).trans a.le) hp.le
  rw [sub_le_comm,arc,le_div_iff₀ d]
  have hh := mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hq.le)
  rw [h.odds] at hh
  unfold arcDen
  linarith only [pow_le_pow_left₀
    (mul_nonneg e.le (sub_nonneg.mpr hq.le)) hh 2]

theorem Law.odd_equal (h : Law t p z) (hm : m = t+2*i) (hi : eta t i ≤ z)
    {C D : Family (m+1)} (hc : Partners t C D)
    (ha : μ p C = H p (m+1+1) (i+1)) (hb : μ p D = H p (m+1+1) (i+1)) :
    Common t i C D := by
  have ht := h.size
  have ex : level p (m+1) (i+1) p = H p (m+1+1) (i+1) := by
    rw [H_loss p (by omega : i+1 ≤ m+1),level]
  have one {A B : Family (m+1)} (hc : Partners t A B)
      (ha : μ p A = H p (m+1+1) (i+1)) (hb : μ p B = H p (m+1+1) (i+1)) :
      A = pad (lower A) ∧ μ p (lower A) = H p m i := by
    have e := h.central (by omega : m = t+i+i) hi hi hc h.pos.le h.unit.le (ex.trans ha.symm)
    have le := (level_mono h.pos h.unit (by omega : i+1 ≤ m+1)).mpr (h.diagonal hi)
    rw [ex,← hb] at le
    rcases e.2 (le_antisymm e.1 le) with ⟨h0,_⟩|⟨a,_,b⟩
    · rcases h0 with g|g
      · exact (h.pos.ne' g).elim
      · exact (h.unit.ne g).elim
    · exact ⟨a,b⟩
  obtain ⟨a,ea⟩ := one hc ha hb
  obtain ⟨b,eb⟩ := one hc.symm hb ha
  have e := (h.even hm (fun _ hlt => (h.em hlt).le.trans hi) (hc.unpad a b) ea eb).resolve_right
    (fun z' => z'.1.not_ge hi)
  rw [a,b];exact e.pad_pair

theorem Law.core (h : Law t p z) (hn : n = t+2*(i+1)) (hi : eta t i ≤ z)
    (hc : Partners t A B) (ha : μ p A = H p n (i+1)) (hb : μ p B = H p n (i+1)) :
    Common t (i+1) A B ∨ Common t i A B := by
  have hs (j : ℕ) (hj : j < i+1) : eta t j ≤ z := by
    rcases lt_or_eq_of_le (by omega : j ≤ i) with e|e
    · exact (h.em e).le.trans hi
    · rwa [e]
  rcases h.even hn hs hc ha hb with e|⟨_,m,em,C,D,ea,eb⟩
  · exact .inl e
  right
  subst em
  change A = pad C at ea
  change B = pad D at eb
  subst A B
  obtain _|m := m
  · omega
  have hc' := hc.unpad (by rw [pad_lower]) (by rw [pad_lower])
  rw [pad_lower,pad_lower] at hc'
  rw [μ_pad] at ha hb
  exact (h.odd_equal (by omega) hi hc' ha hb).pad_pair

theorem core_equality : CoreEquality := by
  intro t s p ht hp hq hw A B ai bi sa sb hab ha hb
  have hu : p < 1 := by linarith
  have hg := G_pos hp hu t s
  have an : A.Nonempty := by
    by_contra! he
    rw [← ha,he] at hg
    simp [μ] at hg
  have bn : B.Nonempty := by
    by_contra! he
    rw [← hb,he] at hg
    simp [μ] at hg
  have hc : Partners t A B := ⟨an,bn,ai,bi,sa,sb,hab⟩
  cases s with
  | zero => exact ⟨0,hw.1,full_only (by omega) hab an bn⟩
  | succ i =>
    have h := makeBias ht hp hq hw
    rcases h.law.core rfl (h.small_eta (Nat.lt_succ_self i)) hc ha hb with e|e
    · exact ⟨i+1,hw.1,e⟩
    · refine ⟨i,(wins_eq hp hq (by omega) hw.1).mp ?_,e⟩
      obtain ⟨I,hi,ea,_⟩ := e
      rw [ea,block_measure p hi] at ha
      exact ha
end LST
