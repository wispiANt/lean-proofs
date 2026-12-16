module

public import Width.Fibers
public import Width.Gaussian

@[expose] public section

/-! Lower shadows by point degrees, following informal-proof.md, Width and weighted products, item 2. -/
noncomputable section
open Module Finset FT
open scoped Classical
namespace Width
variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {d j : ℕ}
local notation "q" => (Fintype.card K : ℝ)
local notation "n" => finrank K V

def down (d : ℕ) (F : Finset (Gr K V j)) : Finset (Gr K V d) :=
  univ.filter fun D => ∃ A ∈ F, D.val ≤ A.val

lemma down_ne (h : d ≤ j) {F : Finset (Gr K V j)} (hf : F.Nonempty) :
    (down d F).Nonempty := by
  obtain ⟨A,ha⟩ := hf
  obtain ⟨D,hl,he⟩ := exists_rank_le A.val (h.trans_eq A.property.symm)
  exact ⟨⟨D,he⟩,mem_filter.mpr ⟨mem_univ _, A,ha,hl⟩⟩

omit [Fintype K] in
lemma dim_le {F : Finset (Gr K V d)} (hf : F.Nonempty) : d ≤ n := by
  obtain ⟨A,_⟩ := hf
  exact A.property.ge.trans A.val.finrank_le

lemma width_exists (hd : 0 < d) {F : Finset (Gr K V d)} (hf : F.Nonempty) :
    ∃ w : ℝ, ↑d ≤ w ∧ w ≤ ↑(n) ∧ B q d w = F.card := by
  refine inverse (by linarith [card_ge_two K]) hd (dim_le hf) ?_ ?_
  · exact_mod_cast card_pos.mpr hf
  · rw [total (dim_le hf)]
    exact_mod_cast card_le_univ F

def degree (F : Finset (Gr K V d)) (P : Gr K V 1) : ℝ :=
  (F.filter fun A => P.val ≤ A.val).card

lemma degree_sum (F : Finset (Gr K V d)) :
    ∑ P, degree F P = F.card * qnum q d := by
  have h (P : Gr K V 1) : degree F P = ∑ A ∈ F, if P.val ≤ A.val then (1:ℝ) else 0 := by
    rw [← sum_filter]; simp [degree]
  simp_rw [h]
  rw [sum_comm]
  simp_rw [points_sum]
  rw [sum_congr rfl (g := fun _ => qnum q d) (fun A _ => congrArg (qnum q) A.property)]
  simp

def quotient (P : Gr K V 1) : LineMap K V (V ⧸ P.val) :=
  ⟨P.val.mkQ,P.val.mkQ_surjective,by rw [Submodule.ker_mkQ,P.property]⟩

lemma lower_one (F : Finset (Gr K V (d+1))) (w : ℝ)
    (hw : ↑(d+1 : ℕ) ≤ w) (he : B q (d+1) w = F.card) :
    B q d w ≤ (down d F).card := by
  induction d generalizing V w with
  | zero =>
    have hp := pos (by linarith [card_ge_two K] : 1 < q) hw
    rw [he] at hp
    have hf : F.Nonempty := card_pos.mp (by exact_mod_cast hp)
    simpa [B] using (show (1:ℝ) ≤ (down 0 F).card by
      exact_mod_cast card_pos.mpr (down_ne (Nat.zero_le _) hf))
  | succ d ih =>
    have hq : 1 < q := by linarith [card_ge_two K]
    have hp := pos hq hw
    rw [he] at hp
    have hf : F.Nonempty := card_pos.mp (by exact_mod_cast hp)
    let S := down (d+1) F
    obtain ⟨v,hv,_,ev⟩ := width_exists (Nat.succ_pos d)
      (show S.Nonempty from down_ne (by omega) hf)
    let b := bracket q (v-↑(d+1 : ℕ))
    have hb : 0 ≤ b := by
      simpa [b,bracket] using (br_mono hq).monotone (sub_nonneg.mpr hv)
    have key (P : Gr K V 1) : degree F P * qnum q (d+1) ≤ degree S P * b := by
      let p := quotient P
      have eq {k : ℕ} (G : Finset (Gr K V (k+1))) :
          degree G P = (p.link G).card := by
        rw [p.link_card,degree,show LinearMap.ker p.f = P.val from Submodule.ker_mkQ _]
      rw [eq,eq]
      by_cases h : (p.link F).Nonempty
      · obtain ⟨x,hx,_,ex⟩ := width_exists (Nat.succ_pos d) h
        have hl : down d (p.link F) ⊆ p.link S := by
          intro D hd
          obtain ⟨A,ha,hle⟩ := (mem_filter.mp hd).2
          exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,_,
            (mem_filter.mp ha).2,Submodule.comap_mono hle⟩⟩
        have hs := (ih _ x hx ex).trans (Nat.cast_le.mpr (card_le_card hl))
        have hg := p.lower (p.link F) S (by
          intro A ha D hd
          exact mem_filter.mpr ⟨mem_univ _,_,(mem_filter.mp ha).2,
            (mem_filter.mp (mem_filter.mp hd).1).2⟩)
        have hvx : x+1 ≤ v := by
          apply reflect hq (Nat.succ_pos _) hv
          rw [pascal hq,ex,ev]
          exact (add_le_add le_rfl hs).trans hg
        rw [← ex,step,mul_assoc,div_mul_cancel₀ _ (qnum_pos hq (Nat.succ_pos d)).ne']
        refine mul_le_mul hs ((br_mono hq).monotone ?_) (br_pos hq ?_).le (by positivity) <;>
          try unfold b
        all_goals push_cast at hx hvx ⊢; linarith
      · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,zero_mul]
        exact mul_nonneg (by positivity) hb
    have hh := sum_le_sum (s := univ) (fun P _ => key P)
    rw [← sum_mul,← sum_mul,degree_sum,degree_sum] at hh
    have hvw : w ≤ v := by
      by_contra! h
      have hc : B q (d+1+1) v < B q (d+1+1) w := by
        rw [step,step q (d+1) w]
        have h1 := (mono hq (Nat.succ_pos _) hv h).le
        have h2 := div_lt_div_of_pos_right (br_mono hq (sub_lt_sub_right h (↑(d+1 : ℕ))))
          (qnum_pos hq (Nat.succ_pos (d+1)))
        exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h1 h2
          (div_nonneg hb (qnum_pos hq (Nat.succ_pos _)).le) (pos hq (hv.trans h.le))
      rw [he,step,ev,← mul_div_assoc,div_lt_iff₀ (qnum_pos hq (Nat.succ_pos _))] at hc
      have hh' := le_of_mul_le_mul_right (show
        (F.card:ℝ) * qnum q (d+1+1) * qnum q (d+1) ≤ S.card * b * qnum q (d+1)
          by linarith only [hh]) (qnum_pos hq (Nat.succ_pos _))
      exact hc.not_ge hh'
    rw [← show B q (d+1) v = (down (d+1) F).card from ev]
    rcases hvw.eq_or_lt with rfl|hlt
    · exact le_rfl
    · exact (mono hq (Nat.succ_pos _) (by push_cast at *; linarith) hlt).le

lemma lower (hd : 0 < d) (hj : d ≤ j) (F : Finset (Gr K V j)) (w : ℝ)
    (hw : ↑j ≤ w) (he : B q j w = F.card) : B q d w ≤ (down d F).card := by
  have hq : 1 < q := by linarith [card_ge_two K]
  induction j, hj using Nat.le_induction generalizing w with
  | base =>
    rw [he]
    exact Nat.cast_le.mpr (card_le_card fun A ha => mem_filter.mpr ⟨mem_univ _,A,ha,le_rfl⟩)
  | succ j hj ih =>
    have hp := pos hq hw
    rw [he] at hp
    have hf : F.Nonempty := card_pos.mp (by exact_mod_cast hp)
    obtain ⟨v,hv,_,ev⟩ := width_exists (hd.trans_le hj) (down_ne (Nat.le_succ j) hf)
    have h : w ≤ v := reflect hq (hd.trans_le hj) hv (ev.symm ▸ lower_one F w hw he)
    have hl : down d (down j F) ⊆ down d F := by
      intro A ha
      obtain ⟨B,hb,hab⟩ := (mem_filter.mp ha).2
      obtain ⟨C,hc,hbc⟩ := (mem_filter.mp hb).2
      exact mem_filter.mpr ⟨mem_univ _,C,hc,hab.trans hbc⟩
    refine le_trans ?_ ((ih _ v hv ev).trans (Nat.cast_le.mpr (card_le_card hl)))
    rcases h.eq_or_lt with rfl|hlt
    · exact le_rfl
    · exact (mono hq hd ((show (d:ℝ) ≤ ↑(j+1:ℕ) by exact_mod_cast hj.trans (Nat.le_succ _)).trans hw) hlt).le

end Width
