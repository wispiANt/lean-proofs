module

public import Joined.WindowHomogeneous.GroupTest

@[expose] public section

/-! Averages over rows of a pool, and over rows drawn one after the other. -/

namespace WindowRepairs

open Finset Window WindowHomogeneous
open scoped BigOperators

variable {N : ℕ}

/-- The mean of `φ` over the `d`-subsets of the pool `P`. -/
noncomputable def rowAvg (d : ℕ) (P : Row N) (φ : Row N → ℝ) : ℝ :=
  expectation (P.powersetCard d) φ

theorem rowAvg_mono {d : ℕ} {P : Row N} {φ ψ : Row N → ℝ}
    (h : ∀ X ⊆ P, X.card = d → φ X ≤ ψ X) : rowAvg d P φ ≤ rowAvg d P ψ :=
  avg_mono fun X hX => h X (mem_powersetCard.mp hX).1 (mem_powersetCard.mp hX).2

theorem rowAvg_congr {d : ℕ} {P : Row N} {φ ψ : Row N → ℝ}
    (h : ∀ X ⊆ P, X.card = d → φ X = ψ X) : rowAvg d P φ = rowAvg d P ψ :=
  avg_congr fun X hX => h X (mem_powersetCard.mp hX).1 (mem_powersetCard.mp hX).2

theorem rowAvg_nonneg {d : ℕ} {P : Row N} {φ : Row N → ℝ}
    (h : ∀ X ⊆ P, X.card = d → 0 ≤ φ X) : 0 ≤ rowAvg d P φ :=
  avg_nonneg fun X hX => h X (mem_powersetCard.mp hX).1 (mem_powersetCard.mp hX).2

theorem rowAvg_add (d : ℕ) (P : Row N) (φ ψ : Row N → ℝ) :
    rowAvg d P (fun X => φ X+ψ X) = rowAvg d P φ+rowAvg d P ψ := avg_add _ _ _

theorem rowAvg_sub (d : ℕ) (P : Row N) (φ ψ : Row N → ℝ) :
    rowAvg d P (fun X => φ X-ψ X) = rowAvg d P φ-rowAvg d P ψ := avg_sub _ _ _

theorem rowAvg_mul (d : ℕ) (P : Row N) (c : ℝ) (φ : Row N → ℝ) :
    rowAvg d P (fun X => c*φ X) = c*rowAvg d P φ := avg_mul _ _ _

theorem rowAvg_const {d : ℕ} {P : Row N} (h : d ≤ P.card) (c : ℝ) :
    rowAvg d P (fun _ => c) = c := avg_const (powersetCard_nonempty.mpr h) c

theorem rowAvg_le {d : ℕ} {P : Row N} (h : d ≤ P.card) {φ : Row N → ℝ} {c : ℝ}
    (hφ : ∀ X ⊆ P, X.card = d → φ X ≤ c) : rowAvg d P φ ≤ c :=
  (rowAvg_mono hφ).trans_eq (rowAvg_const h c)

theorem le_rowAvg {d : ℕ} {P : Row N} (h : d ≤ P.card) {φ : Row N → ℝ} {c : ℝ}
    (hφ : ∀ X ⊆ P, X.card = d → c ≤ φ X) : c ≤ rowAvg d P φ :=
  (rowAvg_const h c).symm.trans_le (rowAvg_mono hφ)

theorem rowAvg_eq (d : ℕ) (P : Row N) (φ : Row N → ℝ) :
    rowAvg d P φ = (∑ X ∈ P.powersetCard d, φ X)/(P.card.choose d) := by
  unfold rowAvg expectation; rw [card_powersetCard]

theorem sum_split (P : Row N) (a b : ℕ) (Φ : Row N → Row N → ℝ) :
    ∑ U ∈ P.powersetCard (a+b), ∑ X ∈ U.powersetCard a, Φ X (U \ X) =
      ∑ X ∈ P.powersetCard a, ∑ Y ∈ (P \ X).powersetCard b, Φ X Y := by
  classical
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun z _ => ⟨z.2,z.1 \ z.2⟩) (fun z _ => ⟨z.1 ∪ z.2,z.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨U,X⟩ h
    simp only [mem_sigma,mem_powersetCard] at h ⊢
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := h
    refine ⟨⟨h₃.trans h₁,h₄⟩,sdiff_subset_sdiff h₁ le_rfl,?_⟩
    rw [card_sdiff_of_subset h₃]; omega
  · rintro ⟨X,Y⟩ h
    simp only [mem_sigma,mem_powersetCard] at h ⊢
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := h
    have hd : Disjoint X Y := (disjoint_sdiff_self_left.mono_left h₃).symm
    exact ⟨⟨union_subset h₁ (h₃.trans sdiff_subset),by rw [card_union_of_disjoint hd,h₂,h₄]⟩,
      subset_union_left,h₂⟩
  · rintro ⟨U,X⟩ h
    simp only [mem_sigma,mem_powersetCard] at h
    simp only [union_sdiff_of_subset h.2.1]
  · rintro ⟨X,Y⟩ h
    simp only [mem_sigma,mem_powersetCard] at h
    have hd : Disjoint X Y := (disjoint_sdiff_self_left.mono_left h.2.1).symm
    simp only [union_sdiff_cancel_left hd]
  · rintro ⟨U,X⟩ _
    rfl

/-- A uniform `a`-subset of a uniform `a+b`-subset and the rest are uniform disjoint sets. -/
theorem rowAvg_split {P : Row N} {a b : ℕ} (h : a+b ≤ P.card) (Φ : Row N → Row N → ℝ) :
    rowAvg (a+b) P (fun U => rowAvg a U fun X => Φ X (U \ X)) =
      rowAvg a P fun X => rowAvg b (P \ X) (Φ X) := by
  classical
  have h₁ : rowAvg (a+b) P (fun U => rowAvg a U fun X => Φ X (U \ X)) =
      (∑ U ∈ P.powersetCard (a+b), ∑ X ∈ U.powersetCard a, Φ X (U \ X))/
        ((P.card.choose (a+b):ℝ)*((a+b).choose a)) := by
    rw [rowAvg_eq,mul_comm (P.card.choose (a+b):ℝ),← div_div,sum_div (powersetCard (a+b) P) _ (((a+b).choose a:ℕ):ℝ)]
    refine congrArg (· / (P.card.choose (a+b):ℝ)) (sum_congr rfl fun U hU => ?_)
    rw [rowAvg_eq,(mem_powersetCard.mp hU).2]
  have h₂ : (rowAvg a P fun X => rowAvg b (P \ X) (Φ X)) =
      (∑ X ∈ P.powersetCard a, ∑ Y ∈ (P \ X).powersetCard b, Φ X Y)/
        ((P.card.choose a:ℝ)*((P.card-a).choose b)) := by
    rw [rowAvg_eq,mul_comm (P.card.choose a:ℝ),← div_div,sum_div (powersetCard a P) _ (((P.card-a).choose b:ℕ):ℝ)]
    refine congrArg (· / (P.card.choose a:ℝ)) (sum_congr rfl fun X hX => ?_)
    obtain ⟨hX₁,hX₂⟩ := mem_powersetCard.mp hX
    rw [rowAvg_eq,card_sdiff_of_subset hX₁,hX₂]
  rw [h₁,h₂,sum_split]
  congr 1
  have := Nat.choose_mul (n := P.card) (k := a+b) (s := a) (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at this
  exact_mod_cast this

/-- Two uniform disjoint rows can be drawn in either order. -/
theorem rowAvg_swap {P : Row N} {a b : ℕ} (h : a+b ≤ P.card) (Φ : Row N → Row N → ℝ) :
    (rowAvg a P fun X => rowAvg b (P \ X) (Φ X)) =
      rowAvg b P fun Y => rowAvg a (P \ Y) fun X => Φ X Y := by
  classical
  rw [← rowAvg_split h,← rowAvg_split (by omega : b+a ≤ P.card),add_comm b a]
  refine rowAvg_congr fun U _ hU => ?_
  rw [rowAvg_eq,rowAvg_eq,hU]
  congr 1
  · refine sum_bij' (fun X _ => U \ X) (fun Y _ => U \ Y) ?_ ?_ ?_ ?_ ?_
    · intro X hX
      obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hX
      exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset h₁]; omega⟩
    · intro X hX
      obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hX
      exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset h₁]; omega⟩
    · intro X hX; exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hX).1
    · intro X hX; exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hX).1
    · intro X hX; rw [Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hX).1]
  · rw [Nat.choose_symm_add]

theorem rowAvg_tower {P : Row N} {a b : ℕ} (h : a+b ≤ P.card) (φ : Row N → ℝ) :
    (rowAvg a P fun X => rowAvg b (P \ X) φ) = rowAvg b P φ := by
  classical
  rw [rowAvg_swap h]
  refine rowAvg_congr fun Y hY hc => rowAvg_const ?_ _
  rw [card_sdiff_of_subset hY]; omega

/-- A uniform row of a uniform pool is a uniform row. -/
theorem rowAvg_pool {P : Row N} {a b : ℕ} (hab : a ≤ b) (h : b ≤ P.card) (φ : Row N → ℝ) :
    (rowAvg b P fun U => rowAvg a U φ) = rowAvg a P φ := by
  classical
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [rowAvg_split h (fun X _ => φ X)]
  refine rowAvg_congr fun X hX hc => rowAvg_const ?_ _
  rw [card_sdiff_of_subset hX]; omega

/-- The mean of `F` over `k` disjoint rows drawn one after the other from `P`. -/
noncomputable def seqAvg (d : ℕ) : ℕ → Row N → (List (Row N) → ℝ) → ℝ
  | 0, _, F => F []
  | k+1, P, F => rowAvg d P fun X => seqAvg d k (P \ X) fun t => F (X :: t)

/-- The lists of disjoint rows over which `seqAvg` averages. -/
def IsDraw (d : ℕ) : ℕ → Row N → List (Row N) → Prop
  | 0, _, t => t = []
  | _+1, _, [] => False
  | k+1, P, X :: t => X ⊆ P ∧ X.card = d ∧ IsDraw d k (P \ X) t

theorem seqAvg_mono {d : ℕ} : ∀ {k : ℕ} {P : Row N} {F G : List (Row N) → ℝ},
    (∀ t, IsDraw d k P t → F t ≤ G t) → seqAvg d k P F ≤ seqAvg d k P G
  | 0, _, _, _, h => h [] rfl
  | _+1, _, _, _, h => rowAvg_mono fun X hX hc => seqAvg_mono fun t ht => h (X :: t) ⟨hX,hc,ht⟩

theorem seqAvg_congr {d k : ℕ} {P : Row N} {F G : List (Row N) → ℝ}
    (h : ∀ t, IsDraw d k P t → F t = G t) : seqAvg d k P F = seqAvg d k P G :=
  le_antisymm (seqAvg_mono fun t ht => (h t ht).le) (seqAvg_mono fun t ht => (h t ht).ge)

theorem seqAvg_add {d : ℕ} : ∀ (k : ℕ) (P : Row N) (F G : List (Row N) → ℝ),
    seqAvg d k P (fun t => F t+G t) = seqAvg d k P F+seqAvg d k P G
  | 0, _, _, _ => rfl
  | k+1, P, F, G => by
    simp only [seqAvg,seqAvg_add k]
    exact rowAvg_add _ _ _ _

theorem seqAvg_mul {d : ℕ} : ∀ (k : ℕ) (P : Row N) (c : ℝ) (F : List (Row N) → ℝ),
    seqAvg d k P (fun t => c*F t) = c*seqAvg d k P F
  | 0, _, _, _ => rfl
  | k+1, P, c, F => by
    simp only [seqAvg,seqAvg_mul k]
    exact rowAvg_mul _ _ _ _

theorem card_sdiff_row {d k : ℕ} {P X : Row N} (h : (k+1)*d ≤ P.card) (hX : X ⊆ P)
    (hc : X.card = d) : k*d ≤ (P \ X).card := by
  rw [card_sdiff_of_subset hX,hc]
  rw [Nat.succ_mul] at h; omega

theorem seqAvg_const {d : ℕ} : ∀ {k : ℕ} {P : Row N}, k*d ≤ P.card → ∀ c : ℝ,
    seqAvg d k P (fun _ => c) = c
  | 0, _, _, _ => rfl
  | k+1, P, h, c => by
    have hd : d ≤ P.card := by rw [Nat.succ_mul] at h; omega
    exact (rowAvg_congr fun X hX hc => seqAvg_const (card_sdiff_row h hX hc) c).trans
      (rowAvg_const hd c)

theorem seqAvg_nonneg {d k : ℕ} {P : Row N} (h : k*d ≤ P.card) {F : List (Row N) → ℝ}
    (hF : ∀ t, IsDraw d k P t → 0 ≤ F t) : 0 ≤ seqAvg d k P F :=
  (seqAvg_const h 0).symm.trans_le (seqAvg_mono hF)

/-- Rows drawn from a uniform pool are drawn from the whole ground set. -/
theorem seqAvg_pool {d : ℕ} : ∀ {k : ℕ} {P : Row N}, k*d ≤ P.card → ∀ F : List (Row N) → ℝ,
    (rowAvg (k*d) P fun U => seqAvg d k U F) = seqAvg d k P F
  | 0, P, _, F => by
    simp only [seqAvg]
    exact rowAvg_const (by omega) _
  | k+1, P, h, F => by
    have he : (k+1)*d = d+k*d := by ring
    simp only [seqAvg]
    rw [he] at h ⊢
    rw [rowAvg_split h fun X Y => seqAvg d k Y fun t => F (X :: t)]
    refine rowAvg_congr fun X hX hc => seqAvg_pool ?_ _
    rw [card_sdiff_of_subset hX]; omega

theorem seqAvg_sum {d : ℕ} (φ : Row N → ℝ) : ∀ {k : ℕ} {P : Row N}, k*d ≤ P.card →
    seqAvg d k P (fun t => (t.map φ).sum) = k*rowAvg d P φ
  | 0, _, _ => by simp [seqAvg]
  | k+1, P, h => by
    have hd : d+0 ≤ P.card := by rw [Nat.succ_mul] at h; omega
    have h₁ : seqAvg d (k+1) P (fun t => (t.map φ).sum) =
        rowAvg d P fun X => φ X+k*rowAvg d (P \ X) φ := by
      simp only [seqAvg]
      refine rowAvg_congr fun X hX hc => ?_
      simp only [List.map_cons,List.sum_cons]
      rw [seqAvg_add,seqAvg_const (card_sdiff_row h hX hc),
        seqAvg_sum φ (card_sdiff_row h hX hc)]
    rw [h₁,rowAvg_add,rowAvg_mul]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [rowAvg_tower (by rw [Nat.succ_mul] at h; nlinarith)]
      push_cast; ring

/-- The sum over pairs of rows of a list. -/
noncomputable def pairSum (φ : Row N → ℝ) : List (Row N) → ℝ
  | [] => 0
  | X :: t => φ X*(t.map φ).sum+pairSum φ t

/-- The mean over two disjoint rows of `P`. -/
noncomputable def twoAvg (d : ℕ) (P : Row N) (φ : Row N → ℝ) : ℝ :=
  rowAvg d P fun X => φ X*rowAvg d (P \ X) φ

theorem twoAvg_tower {d : ℕ} {P : Row N} (h : d+(d+d) ≤ P.card) (φ : Row N → ℝ) :
    (rowAvg d P fun X => twoAvg d (P \ X) φ) = twoAvg d P φ := by
  classical
  unfold twoAvg
  rw [rowAvg_swap (by omega : d+d ≤ P.card) fun X Y => φ Y*rowAvg d ((P \ X) \ Y) φ]
  refine rowAvg_congr fun Y hY hc => ?_
  rw [rowAvg_mul]
  congr 1
  refine (rowAvg_congr fun X _ _ => ?_).trans
    (rowAvg_tower (by rw [card_sdiff_of_subset hY]; omega : d+d ≤ (P \ Y).card) φ)
  rw [sdiff_right_comm]

theorem seqAvg_pairSum {d : ℕ} (φ : Row N → ℝ) : ∀ {k : ℕ} {P : Row N}, k*d ≤ P.card →
    seqAvg d k P (pairSum φ) = k.choose 2*twoAvg d P φ
  | 0, _, _ => by simp [seqAvg,pairSum]
  | k+1, P, h => by
    have h₁ : seqAvg d (k+1) P (pairSum φ) =
        rowAvg d P fun X => k*(φ X*rowAvg d (P \ X) φ)+k.choose 2*twoAvg d (P \ X) φ := by
      simp only [seqAvg]
      refine rowAvg_congr fun X hX hc => ?_
      simp only [pairSum]
      rw [seqAvg_add,seqAvg_mul,seqAvg_sum φ (card_sdiff_row h hX hc),
        seqAvg_pairSum φ (card_sdiff_row h hX hc)]
      ring
    rw [h₁,rowAvg_add,rowAvg_mul,rowAvg_mul,Nat.choose_succ_succ' k 1,Nat.choose_one_right]
    rcases Nat.lt_or_ge k 2 with hk | hk
    · rw [Nat.choose_eq_zero_of_lt hk]; simp [twoAvg]
    · rw [twoAvg_tower (by rw [Nat.succ_mul] at h; nlinarith)]
      push_cast [twoAvg]; ring

theorem IsDraw.length {d : ℕ} : ∀ {k : ℕ} {P : Row N} {t : List (Row N)}, IsDraw d k P t →
    t.length = k
  | 0, _, _, h => by rw [show _ = [] from h]; rfl
  | _+1, _, [], h => h.elim
  | _+1, _, _ :: _, h => by rw [List.length_cons,h.2.2.length]

theorem IsDraw.sub {d : ℕ} : ∀ {k : ℕ} {P : Row N} {t : List (Row N)}, IsDraw d k P t →
    ∀ X ∈ t, X ⊆ P ∧ X.card = d
  | 0, _, _, h, X, hX => by rw [show _ = [] from h] at hX; simp at hX
  | _+1, _, [], h, _, _ => h.elim
  | _+1, _, Y :: t, h, X, hX => by
    rcases List.mem_cons.mp hX with rfl | hX
    · exact ⟨h.1,h.2.1⟩
    · exact ⟨(h.2.2.sub X hX).1.trans sdiff_subset,(h.2.2.sub X hX).2⟩

theorem IsDraw.pairwise {d : ℕ} : ∀ {k : ℕ} {P : Row N} {t : List (Row N)}, IsDraw d k P t →
    t.Pairwise Disjoint
  | 0, _, _, h => by rw [show _ = [] from h]; exact .nil
  | _+1, _, [], h => h.elim
  | _+1, _, _ :: _, h => List.pairwise_cons.mpr
    ⟨fun Y hY => (disjoint_sdiff_self_left.mono_left (h.2.2.sub Y hY).1).symm,h.2.2.pairwise⟩

theorem IsDraw.cover {d : ℕ} : ∀ {k : ℕ} {P : Row N} {t : List (Row N)}, IsDraw d k P t →
    P.card = k*d → ∀ x, x ∈ P ↔ ∃ X ∈ t, x ∈ X
  | 0, P, _, h, hc, x => by
    rw [show _ = [] from h]
    rw [Nat.zero_mul,card_eq_zero] at hc
    simp [hc]
  | _+1, _, [], h, _, _ => h.elim
  | k+1, P, X :: t, h, hc, x => by
    have := h.2.2.cover (by rw [card_sdiff_of_subset h.1,h.2.1,hc,Nat.succ_mul]; omega) x
    rw [mem_sdiff] at this
    simp only [List.mem_cons,exists_eq_or_imp,← this]
    by_cases hx : x ∈ X
    · simp [hx,h.1 hx]
    · simp [hx]

theorem IsDraw.sum_eq {d : ℕ} (w : Fin N → ℝ) : ∀ {k : ℕ} {P : Row N} {t : List (Row N)},
    IsDraw d k P t → P.card = k*d → score w P = (t.map (score w)).sum
  | 0, P, _, h, hc => by
    rw [show _ = [] from h]
    rw [Nat.zero_mul,card_eq_zero] at hc
    simp [hc,score]
  | _+1, _, [], h, _ => h.elim
  | k+1, P, X :: t, h, hc => by
    rw [List.map_cons,List.sum_cons,← h.2.2.sum_eq w
      (by rw [card_sdiff_of_subset h.1,h.2.1,hc,Nat.succ_mul]; omega)]
    unfold score
    rw [add_comm,sum_sdiff h.1]

/-- A draw that exhausts the pool is a partition into rows. -/
theorem IsDraw.partition {d k : ℕ} {P : Row N} {t : List (Row N)} (h : IsDraw d k P t)
    (hc : P.card = k*d) : RowPartition d k P (fun i => t.get (i.cast h.length.symm)) where
  card i := (h.sub _ (List.get_mem _ _)).2
  disj i j hij := by
    rcases lt_or_gt_of_ne hij with hl | hl
    · exact List.pairwise_iff_get.mp h.pairwise _ _ (by simpa using hl)
    · exact (List.pairwise_iff_get.mp h.pairwise _ _ (by simpa using hl)).symm
  cover := by
    ext x
    rw [h.cover hc x]
    simp only [mem_biUnion,mem_univ,true_and]
    constructor
    · rintro ⟨i,hi⟩; exact ⟨_,List.get_mem _ _,hi⟩
    · rintro ⟨X,hX,hx⟩
      obtain ⟨n,rfl⟩ := List.get_of_mem hX
      exact ⟨n.cast h.length,hx⟩

end WindowRepairs
