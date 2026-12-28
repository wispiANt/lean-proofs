module

public import Joined.Leaf.Statements
public import Joined.Mean.RowLimit

@[expose] public section

/-! One row of the tree of (31.1): its positions, and its averages in `Leaf/Statements.lean` as
averages over the tilted chain of `Mean/`. -/

open Finset Filter Window WindowTree WindowRanks WindowShort WindowLong Window.Pairs
open scoped Topology BigOperators Pointwise NNReal

namespace WindowMean

variable {a : Parameters} {b : Split a} {D : Design b} {X : Parts b} {B : Family a.n}
  {p : PrecisionScore a.n} {k : Constants}

/-- One row receives at most its share of the repeats, plus one. -/
theorem recipient_slots (D : Design b) (U V : Finset ℕ)
    (hd : Disjoint U V) (hU : a.r ≤ 3*U.card) (hV : a.r ≤ 3*V.card) (hr : 0 < a.r)
    {x : ℕ} (hx : x ∈ U ∪ V) :
    a.r*(nodeRecipients D.label U V {x}).card ≤ 3*D.slots+a.r := by
  have hs : (univ.map D.label).card = D.slots := by rw [card_map,card_univ,Fintype.card_fin]
  have h := recipient_marks {D with T := univ.map D.label}
    (by simp only [hs]; congr 1; ext j; simp) hs.le U V hd hU hV hr hx
  simp only [hs] at h
  rwa [inter_eq_right.mpr] at h
  exact (node_recipients D.label U V hd (by omega) (by omega)).2.2.1 _

/-- The sizes used for the rows of a design. -/
theorem free_cards {z : ℕ} {S β : ℝ} {c : Fin a.n → ℝ} (h : D.Fits z S β c X.φ X.ψ) :
    D.Aᶜ.card + a.t = b.m + z ∧ (univ.map D.label)ᶜ.card + D.slots = b.N := by
  have h₁ := h.holes_card
  have h₂ : D.A.card ≤ b.m := by simpa using card_le_univ D.A
  have h₃ : D.slots ≤ b.N := by simpa using Fintype.card_le_of_embedding D.label
  rw [card_compl,card_compl,card_map,card_univ,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  omega

theorem exists_row {Q : ℕ} (t : Tree D X B p k) (ht : t.Good) (hkQ : k.Q = Q)
    {z : ℕ} {β : ℝ} (hD : D.Fits z p.scale β p.coeff X.φ X.ψ) {S U C ρ : ℝ}
    (hroom : DesignRoom b (clipM b Q) (clipL b) S U C ρ) (hq : 20 ≤ a.r/k.Q) {j : ℕ}
    (hj : j ∈ range a.r) :
    RowShare D (t.recipients {j}) ∧
      Nonempty (RowPlace D (t.recipients {j}) (clipM b Q) (clipL b)) := by
  obtain ⟨hr,hL,⟨i₁,i₂,i₃⟩,⟨o₁,o₂,o₃⟩,⟨ρ₀,ρ₁⟩,hh,hsl,-,hfree,-⟩ := hroom
  obtain ⟨hd,hu,hl,hr'⟩ := root_split ht hr hq
  have hj' := hu ▸ hj
  have hc := card_le_card hD.repeats_sub
  rw [card_map,card_univ,Fintype.card_fin] at hc
  have hall := recipient_slots D _ _ hd hl hr' (by omega) hj'
  have hsub := (node_recipients D.label _ _ hd (by omega) (by omega)).2.2.1 {j}
  have hmarks := recipient_marks D hD.prefix_eq hc _ _ hd hl hr' (by omega) hj'
  refine ⟨⟨hsub,hall,hmarks⟩,?_⟩
  change a.r*(t.recipients {j}).card ≤ _ at hall
  obtain ⟨c₁,c₂⟩ := free_cards hD
  have hrep := hD.repeats_card
  -- the numbers of slots are small
  have hs36 : 36*(D.slots+a.r) ≤ a.r*b.g := by
    have h₁ : 0 ≤ ((a.r:ℝ)*b.g) := by positivity
    have h₂ := mul_le_mul_of_nonneg_right ρ₁ h₁
    have h₃ : (D.slots:ℝ) ≤ ((a.r*b.g:ℕ):ℝ)-b.N := by
      rw [le_sub_iff_add_le]; exact_mod_cast (by omega : D.slots+b.N ≤ a.r*b.g)
    exact_mod_cast (by push_cast at h₃ hsl ⊢; linarith : ((36*(D.slots+a.r):ℕ):ℝ) ≤ a.r*b.g)
  have hQg : 12*(t.recipients {j}).card ≤ b.g := by
    have : a.r*(12*(t.recipients {j}).card) ≤ a.r*b.g := by nlinarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hK : 16*b.K ≤ a.r*b.K := Nat.mul_le_mul_right _ hr
  have hg : 16*b.g ≤ a.r*b.g := Nat.mul_le_mul_right _ hr
  obtain ⟨A,-,hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (D.Aᶜ.card)))) (n := b.K)
    (by rw [card_univ,Fintype.card_fin]; omega)
  obtain ⟨E,-,hE⟩ := exists_subset_card_eq (s := (univ : Finset (Fin ((univ.map D.label)ᶜ.card))))
    (n := b.g-(t.recipients {j}).card) (by rw [card_univ,Fintype.card_fin]; omega)
  obtain ⟨r,-,-⟩ := exists_place D hsub A E hA (by change _+(t.recipients {j}).card = _; omega)
    (M := clipM b Q) (L := clipL b) (by omega) (by omega) (by omega) (by omega)
  exact ⟨r⟩

/-- The number `E Z_j` of a row with repeats in the positions `Q`: the design mean of its
prescribed sum less the sampling fractions times the removed sums. -/
noncomputable def Design.rowShift (D : Design b) (X : Parts b) (c : Fin a.n → ℝ) (Q : Row b.N) : ℝ :=
  ∑ x : D.Outcome, D.mass x * ((∑ y ∈ Q, c (X.ψ (x.2 y))) -
    (b.K:ℝ)/(D.Aᶜ.card) * (∑ y ∈ D.A, c (X.φ (x.1 y))) -
    ((b.g-Q.card:ℕ):ℝ)/((univ.map D.label)ᶜ.card) * ∑ y ∈ univ.map D.label, c (X.ψ (x.2 y)))

theorem rowShift_eq (D : Design b) (X : Parts b) (c : Fin a.n → ℝ) {Q : Row b.N}
    (hQ : Q ⊆ univ.map D.label) :
    D.rowShift X c Q = ∑ x : D.Outcome, D.mass x * rowDelta D X c Q hQ (D.marks x.1 x.2) := by
  refine sum_congr rfl fun x _ => congrArg _ ?_
  unfold rowDelta Design.marks
  rw [sum_coe_sort Q fun y => c (X.ψ (x.2 y)),sum_coe_sort D.A fun y => c (X.φ (x.1 y)),
    sum_coe_sort (univ.map D.label) fun y => c (X.ψ (x.2 y))]

theorem sum_nodeCentered {m n : ℕ} (s : Fin m ↪ Fin n) (c : Fin n → ℝ) :
    ∑ x, nodeCentered s c x = 0 := by
  rw [sum_centered s c univ,card_univ,Fintype.card_fin]
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp
  · rw [div_self (by positivity),one_mul,sub_self]

theorem cutoff_const {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (l h : ℤ) (f : ℤ → Finset α → Finset β → Bool) (z : ℝ) (Y : Finset α) (V : Finset β) :
    trialConditionalCutoff l h f (fun _ => z) Y V = z := by
  simp [trialConditionalCutoff]

section Place
variable {t : Tree D X B p k} {j : ℕ}

theorem row_rank (ht : t.Good) (hf : ScoreFacts b B p k.C) (hs : t.recipients {j} ⊆ univ.map D.label)
    (A : Row (D.Aᶜ.card)) (E : Row ((univ.map D.label)ᶜ.card)) (L : ℕ) (π ρ) :
    TrialRankTest (-((10*k.Q*lowClip b : ℕ):ℤ)) L A E
      (nodeTrial (t.σ π) (t.τ ρ) ((ρ • t.recipients {j}).map X.ψ) (10*k.Q*lowClip b) t.rows) := by
  have hI := X.map_φ
  have hO := X.map_ψ
  refine node_trial_test _ _ (initialSegment a.n b.m) _ ?_ ?_ ?_ _ _ _ _ _ _ _ _ _ hf.score hf.shifted _ _
  · rw [ht.map_σ,← hI]; exact map_subset_map.mpr (subset_univ _)
  · rw [ht.map_τ,← map_union]
    refine disjoint_left.mpr fun x hx => ?_
    have : x ∈ (initialSegment a.n b.m)ᶜ := hO ▸ map_subset_map.mpr (subset_univ _) hx
    exact mem_compl.mp this
  · rw [ht.map_τ,Finset.disjoint_map,← image_smul,← image_smul]
    refine (disjoint_image (MulAction.injective ρ)).mpr ?_
    exact disjoint_left.mpr fun x hx hy => mem_compl.mp hx (hs hy)

/-- A row average is an average over the tilted chain of the row. -/
theorem row_average_marks (ht : t.Good) (hf : ScoreFacts b B p k.C)
    (r : RowPlace D (t.recipients {j}) (clipM b k.Q) (clipL b)) (hm : b.m ≤ a.n)
    (hw : ∀ x, 0 < D.w x) (hv : ∀ y, 0 < D.v y) (hM : D.M ⊆ D.A) (hT : D.T ⊆ univ.map D.label)
    (Φ : ℤ → ℝ → D.Marks → ℝ) :
    t.rowAverage j (fun x i s => Φ i s (D.marks x.1 x.2)) =
      ∑ x : D.Outcome, D.mass x * Φ (recoveryCutoff b p B k.Q k.δ (r.chain x.1 x.2))
        (RowInput.freeScore r X p x) (D.marks x.1 x.2) := by
  have h := free_row r X hm p B k.δ hf.inside hf.outside hw hv hM hT ht.map_σ ht.map_τ
    (fun π ρ => row_rank ht hf r.slots r.A r.B _ π ρ) Φ
  have hc : b.g-(t.recipients {j}).card = r.B.card := by have := r.cardB; omega
  rw [← D.sum_mass hw hv fun π ρ => Φ (recoveryCutoff b p B k.Q k.δ (r.chain π ρ))
      ((centralScore p (r.chain π ρ) - rowDelta D X p.coeff _ r.slots (D.marks π ρ))/b.P)
      (D.marks π ρ)] at h
  unfold Tree.rowAverage
  rw [hc]
  rw [r.cardA] at h
  exact h

theorem row_average (ht : t.Good) (hf : ScoreFacts b B p k.C)
    (r : RowPlace D (t.recipients {j}) (clipM b k.Q) (clipL b)) (hm : b.m ≤ a.n)
    (hw : ∀ x, 0 < D.w x) (hv : ∀ y, 0 < D.v y) (hM : D.M ⊆ D.A) (hT : D.T ⊆ univ.map D.label)
    (Φ : ℤ → ℝ → ℝ) :
    t.rowAverage j (fun _ i s => Φ i s) =
      ∑ x : D.Outcome, D.mass x * Φ (recoveryCutoff b p B k.Q k.δ (r.chain x.1 x.2))
        (RowInput.freeScore r X p x) :=
  row_average_marks ht hf r hm hw hv hM hT fun i s _ => Φ i s

/-- The tilted mean of the central score of a row is `rowShift`. -/
theorem mean_central (ht : t.Good) (hf : ScoreFacts b B p k.C)
    (r : RowPlace D (t.recipients {j}) (clipM b k.Q) (clipL b)) (hm : b.m ≤ a.n) (hP : 0 < b.P)
    (hw : ∀ x, 0 < D.w x) (hv : ∀ y, 0 < D.v y) (hM : D.M ⊆ D.A) (hT : D.T ⊆ univ.map D.label) :
    ∑ x : D.Outcome, D.mass x * centralScore p (r.chain x.1 x.2) =
      D.rowShift X p.coeff (t.recipients {j}) := by
  have h := row_average ht hf r hm hw hv hM hT fun _ s => s
  have h₀ : t.rowAverage j (fun _ _ s => s) = 0 := by
    refine sum_eq_zero fun x _ => ?_
    simp only [cutoff_const]
    have hA : b.K ≤ (univ : Finset (Fin (D.Aᶜ.card))).card := by
      rw [card_univ,Fintype.card_fin]; have := r.room₁.2; omega
    have hB : b.g-(t.recipients {j}).card ≤
        (univ : Finset (Fin ((univ.map D.label)ᶜ.card))).card := by
      rw [card_univ,Fintype.card_fin]; have := r.room₂.2; have := r.cardB; omega
    have n₁ := powersetCard_nonempty.mpr hA
    have n₂ := powersetCard_nonempty.mpr hB
    have l₁ := LastTools.smean_linear hA (nodeCentered (t.σ x.1) p.coeff)
    have l₂ := LastTools.smean_linear hB (nodeCentered (t.τ x.2) p.coeff)
    rw [sum_nodeCentered,mul_zero] at l₁ l₂
    unfold LastTools.smean at l₁ l₂
    simp only [trialPartScore,← expect_div,expect_add_distrib,expect_const n₂,expect_const n₁,l₁,l₂]
    simp
  rw [h₀] at h
  rw [rowShift_eq D X p.coeff r.slots]
  have e : ∑ x : D.Outcome, D.mass x * RowInput.freeScore r X p x =
      ((∑ x : D.Outcome, D.mass x * centralScore p (r.chain x.1 x.2)) -
        ∑ x : D.Outcome, D.mass x * rowDelta D X p.coeff _ r.slots (D.marks x.1 x.2))/b.P := by
    rw [← sum_sub_distrib,sum_div]
    exact sum_congr rfl fun x _ => by unfold RowInput.freeScore; ring
  rw [e,eq_comm,div_eq_zero_iff] at h
  rcases h with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h hP.ne'

/-- The variance of the free labels is a function of the prescribed labels. -/
theorem variance_marks (ht : t.Good) :
    ∃ V : D.Marks → ℝ≥0, ∀ x, t.variance x = V (D.marks x.1 x.2) := by
  classical
  have key (x y : D.Outcome) (h : D.marks x.1 x.2 = D.marks y.1 y.2) : t.variance x = t.variance y := by
    have part {n : ℕ} (π ρ : Equiv.Perm (Fin n)) (Y : Row n) (h : ∀ z ∈ Y, π z = ρ z) :
        π • Yᶜ = ρ • Yᶜ := by
      have : π • Y = ρ • Y := by
        rw [← image_smul,← image_smul]; exact image_congr fun z hz => h z hz
      rw [compl_eq_univ_sdiff,smul_finset_sdiff,smul_finset_sdiff,this,smul_finset_univ,smul_finset_univ]
    have h₁ := part x.1 y.1 D.A fun z hz => congrFun (congrArg Prod.fst h) ⟨z,hz⟩
    have h₂ := part x.2 y.2 (univ.map D.label) fun z hz => congrFun (congrArg Prod.snd h) ⟨z,hz⟩
    have s₁ : t.σ x.1 = t.σ y.1 := node_order_unique _ _ (ht.mono_σ _) (ht.mono_σ _) (by
      rw [ht.map_σ,ht.map_σ,h₁])
    have s₂ : t.τ x.2 = t.τ y.2 := node_order_unique _ _ (ht.mono_τ _) (ht.mono_τ _) (by
      rw [ht.map_τ,ht.map_τ,h₂])
    unfold Tree.variance
    rw [s₁,s₂]
  refine ⟨fun m => if h : ∃ x : D.Outcome, D.marks x.1 x.2 = m then t.variance h.choose else 0,
    fun x => ?_⟩
  have h : ∃ y : D.Outcome, D.marks y.1 y.2 = D.marks x.1 x.2 := ⟨x,rfl⟩
  beta_reduce
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact (key _ _ h.choose_spec).symm

end Place

end WindowMean
