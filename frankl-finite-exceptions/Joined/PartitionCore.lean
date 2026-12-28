module

public import Joined.PartitionHighStep
public import Joined.PartitionJoin
public import Joined.PartitionLowStep

@[expose] public section

open Finset LastStretch
open scoped BigOperators

namespace WindowCompare

noncomputable def partitionFirstLabel (V : Finset ℕ) : ℕ :=
  if h : V.Nonempty then V.min' h else 0

theorem partition_first_mem {V : Finset ℕ} (h : V.Nonempty) : partitionFirstLabel V ∈ V := by
  simp [partitionFirstLabel,h,min'_mem]

theorem partition_first_le {V : Finset ℕ} {z : ℕ} (hz : z ∈ V) : partitionFirstLabel V ≤ z := by
  simp [partitionFirstLabel,show V.Nonempty from ⟨z,hz⟩,min'_le _ _ hz]

noncomputable def partitionMaxLink (V W : Finset ℕ) (k l : ℕ) (F : Finset ℕ → Finset ℕ → ℝ) : ℝ :=
  max (deg V k (partitionFirstMarginal W l F) (partitionFirstLabel V))
    (deg W l (partitionSecondMarginal V k F) (partitionFirstLabel W))

theorem partition_max_link {V W : Finset ℕ} {k l : ℕ} (hk : k ≤ V.card) (hl : l ≤ W.card)
    (F : Finset ℕ → Finset ℕ → ℝ) (hF : PartitionIncreasing V W (fun A B => -F A B)) :
    partitionLinkCap V W k l F (partitionMaxLink V W k l F) := by
  constructor
  · intro x hx
    exact (partition_link_decreasing hk _ (partition_marginal_decreasing F hF)
      (partition_first_mem ⟨x,hx⟩) hx (partition_first_le hx)).trans (le_max_left _ _)
  · intro y hy
    exact (partition_link_decreasing hl _ (partition_marginal_decreasing _ (partition_flip_increasing _ hF))
      (partition_first_mem ⟨y,hy⟩) hy (partition_first_le hy)).trans (le_max_right _ _)

theorem partition_high_step {V W : Finset ℕ} {h k l : ℕ} {a η : ℝ}
    (hV : V.card = h*k) (hW : W.card = h*l) (hh : 4 ≤ h) (hk : 0 < k) (hl : 0 < l)
    (ha : 0 < a) (ha' : a < 1) (hη : 0 < η)
    (hbig : 100/a ≤ (h : ℝ))
    (F : Finset ℕ → Finset ℕ → ℝ) (hF : ∀ A B, F A B = 0 ∨ F A B = 1)
    (hinc : PartitionIncreasing V W (fun A B => -F A B))
    (hΔ : η ≤ partitionMaxLink V W k l F) (hΔ' : partitionMaxLink V W k l F ≤ 1-a/2)
    (hsmall : partitionMean V W k l F ≤ a*η^2/16384)
    (hsm' : partitionMean V W k l F ≤ η/4) :
    let b := partitionMean V W k l F
    ∃ P ⊆ V, P.card = k ∧ ∃ Q ⊆ W, Q.card = l ∧ F P Q = 0 ∧
      partitionMean (sdiff V P) (sdiff W Q) k l F ≤ b - η/(2*h) ∧
      partitionLinkCap (sdiff V P) (sdiff W Q) k l F (partitionMaxLink V W k l F+(2+1000/a)/h) := by
  let Δ := partitionMaxLink V W k l F
  let x := partitionFirstLabel V
  let y := partitionFirstLabel W
  have hVc : k ≤ V.card := by rw [hV]; exact Nat.le_mul_of_pos_left k (by omega)
  have hWc : l ≤ W.card := by rw [hW]; exact Nat.le_mul_of_pos_left l (by omega)
  have hVne : V.Nonempty := card_pos.mp (by omega)
  have hWne : W.Nonempty := card_pos.mp (by omega)
  have hcap := partition_max_link hVc hWc F hinc
  rcases le_total (deg W l (partitionSecondMarginal V k F) y)
      (deg V k (partitionFirstMarginal W l F) x) with h | h
  · exact partition_high_step_left hV hW hh hk hl ha ha' hη hΔ hΔ' hbig F hF hinc hcap
      (partition_first_mem hVne)
      (max_eq_left h).symm hsmall hsm'
  · have he : partitionMean W V l k (fun B A => F A B) = partitionMean V W k l F :=
      (partition_average_commute V W k l _).symm
    obtain ⟨Q,hQ,hQc,P,hP,hPc,hacc,hdrop,hlinks⟩ :=
      partition_high_step_left hW hV hh hl hk ha ha' hη hΔ hΔ' hbig (fun B A => F A B)
        (fun B A => hF A B) (partition_flip_increasing _ hinc) ⟨hcap.2,hcap.1⟩
        (partition_first_mem hWne)
        (max_eq_right h).symm (he ▸ hsmall) (he ▸ hsm')
    rw [he] at hdrop
    have he' : partitionMean (sdiff W Q) (sdiff V P) l k (fun B A => F A B) =
        partitionMean (sdiff V P) (sdiff W Q) k l F :=
      (partition_average_commute (sdiff V P) (sdiff W Q) k l F).symm
    rw [he'] at hdrop
    exact ⟨P,hP,hPc,Q,hQ,hQc,hacc,hdrop,⟨hlinks.2,hlinks.1⟩⟩

structure RepairState (h k l : ℕ) (F : Finset ℕ → Finset ℕ → ℝ) where
  left : Finset ℕ
  right : Finset ℕ
  cardLeft : left.card = h*k
  cardRight : right.card = h*l
  order : PartitionIncreasing left right (fun A B => -F A B)

theorem partition_core {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (F : Finset ℕ → Finset ℕ → ℝ) (hF : ∀ A B, F A B = 0 ∨ F A B = 1)
    {a η C B H : ℝ} (ha : 0 < a) (ha' : a < 1) (hη : 0 < η) (hη' : η ≤ 1/1000)
    (hB : 0 < B) (hC : 0 ≤ C) (hH : 4 ≤ H)
    (hH₁ : 100/a ≤ H) (hH₂ : 3*(2*(1+128/η)/H^2) ≤ 1/4)
    (hcut : 2*B ≤ 1/H) (hsmall : 2*B ≤ 1/10000)
    (hsmall' : 2*B ≤ a*η^2/16384) (hsmall'' : 2*B ≤ η/4)
    (hηa : 2*η ≤ 1-a)
    (hC₁ : 2+1000/a ≤ C) (hC₂ : 9*(2*(1+128/η))+6*32 ≤ C)
    (hdensity : 4*(C*Real.sqrt (2*B)) ≤ 1) (hlinks : 2*(2*C/η)*B ≤ a/2)
    {h : ℕ} (hh : 0 < h) (s : RepairState h k l F)
    (hb : partitionMean s.left s.right k l F ≤ B) (hD : partitionMaxLink s.left s.right k l F ≤ 1-a) :
    PartitionSolved s.left s.right h k l F := by
  let State (n : ℕ) := RepairState n k l F
  let b (n : ℕ) (t : State n) := partitionMean t.left t.right k l F
  let D (n : ℕ) (t : State n) := partitionMaxLink t.left t.right k l F
  let S (n : ℕ) (t : State n) := PartitionSolved t.left t.right n k l F
  have hF₀ (A B : Finset ℕ) : 0 ≤ F A B := (hF A B).elim (fun h => h.symm ▸ le_rfl) (fun h => h.symm ▸ zero_le_one)
  have hb₀ (n : ℕ) (t : State n) : 0 ≤ b n t := partitionMean_nonneg hF₀
  refine partition_repair_iteration State b D S B a η C hB ha hη hC (by linarith)
    hηa hdensity hlinks hb₀ (fun n t hh => partition_base_ground t.cardLeft t.cardRight F hF hh)
    ?_ h hh s hb hD
  intro n t hn hrun hb' hD'
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hHR : 0 < H := by linarith
  have hHn : H ≤ (n : ℝ) := by
    have hp := mul_le_mul_of_nonneg_left (hb'.trans hcut) hnR.le
    have h := hrun.trans hp
    rw [show (n : ℝ)*(1/H) = n/H by ring, le_div_iff₀ hHR, one_mul] at h
    exact h
  have hn4 : 4 ≤ n := by exact_mod_cast (hH.trans hHn)
  have hmake (P Q : Finset ℕ) (hP : P ⊆ t.left) (hQ : Q ⊆ t.right)
      (hPc : P.card = k) (hQc : Q.card = l) (haq : F P Q = 0)
      (hs : ((partitionMean (sdiff t.left P) (sdiff t.right Q) k l F ≤ b n t-η/(2*n)) ∧
        partitionLinkCap (sdiff t.left P) (sdiff t.right Q) k l F (D n t+C/n)) ∨
        ((partitionMean (sdiff t.left P) (sdiff t.right Q) k l F ≤
          b n t+C * Real.sqrt (b n t)/(n : ℝ)^2) ∧
        partitionLinkCap (sdiff t.left P) (sdiff t.right Q) k l F (2*η))) :
      ∃ u : State (n-1), (S (n-1) u → S n t) ∧
        ((b (n-1) u ≤ b n t-η/(2*n) ∧ D (n-1) u ≤ D n t+C/n) ∨
          (b (n-1) u ≤ b n t+C*Real.sqrt (b n t)/(n : ℝ)^2 ∧ D (n-1) u ≤ 2*η)) := by
    let u : State (n-1) := ⟨sdiff t.left P,sdiff t.right Q,
      by rw [card_sdiff_of_subset hP, t.cardLeft, hPc, Nat.sub_mul, one_mul],
      by rw [card_sdiff_of_subset hQ, t.cardRight, hQc, Nat.sub_mul, one_mul],
      ⟨fun Q => (t.order.1 Q).mono sdiff_subset,fun P => (t.order.2 P).mono sdiff_subset⟩⟩
    refine ⟨u,partition_prepend (by omega) hP hPc hQ hQc F haq,?_⟩
    have hne₁ : u.left.Nonempty := card_pos.mp (by rw [u.cardLeft]; exact Nat.mul_pos (by omega) hk)
    have hne₂ : u.right.Nonempty := card_pos.mp (by rw [u.cardRight]; exact Nat.mul_pos (by omega) hl)
    have hlink {c : ℝ} (h : partitionLinkCap u.left u.right k l F c) : D (n-1) u ≤ c :=
      max_le (h.1 _ (partition_first_mem hne₁)) (h.2 _ (partition_first_mem hne₂))
    exact hs.imp (fun h => ⟨h.1,hlink h.2⟩) (fun h => ⟨h.1,hlink h.2⟩)
  by_cases hhi : η ≤ D n t
  · obtain ⟨P,hP,hPc,Q,hQ,hQc,hacc,hdrop,hcap⟩ :=
      partition_high_step t.cardLeft t.cardRight hn4 hk hl ha ha' hη (hH₁.trans hHn)
        F hF t.order hhi hD' (hb'.trans hsmall') (hb'.trans hsmall'')
    have hs : D n t + (2+1000/a)/(n : ℝ) ≤ D n t+C/n :=
      add_le_add le_rfl (div_le_div_of_nonneg_right hC₁ hnR.le)
    exact hmake P Q hP hQ hPc hQc hacc (Or.inl ⟨hdrop,
      ⟨fun x hx => (hcap.1 x hx).trans hs,fun y hy => (hcap.2 y hy).trans hs⟩⟩)
  · have hcap := partition_max_link
      (t.cardLeft ▸ Nat.le_mul_of_pos_left k (show 0 < n by omega))
      (t.cardRight ▸ Nat.le_mul_of_pos_left l (show 0 < n by omega)) F t.order
    have hlcap : partitionLinkCap t.left t.right k l F η :=
      ⟨fun x hx => (hcap.1 x hx).trans (le_of_lt (lt_of_not_ge hhi)),
        fun y hy => (hcap.2 y hy).trans (le_of_lt (lt_of_not_ge hhi))⟩
    have hE : 3*(2*(1+128/η)/(n : ℝ)^2) ≤ 1/4 :=
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
        (sq_pos_of_pos hHR) (pow_le_pow_left₀ hHR.le hHn 2)) (by norm_num)).trans hH₂
    obtain ⟨P,hP,hPc,Q,hQ,hQc,hacc,hdrop,hcap⟩ :=
      partition_low_step t.cardLeft t.cardRight hn4 hk hl hη hη' F hF t.order hlcap
        ((div_le_iff₀ hnR).mpr (by rwa [mul_comm])) (hb'.trans hsmall) hE
    have hd := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₂ (Real.sqrt_nonneg (b n t))) (sq_nonneg (n : ℝ))
    exact hmake P Q hP hQ hPc hQc hacc (Or.inr ⟨hdrop.trans (add_le_add le_rfl hd),hcap⟩)

end WindowCompare
