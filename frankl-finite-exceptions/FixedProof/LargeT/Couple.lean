module

public import FixedProof.LargeT.Rows
public import FixedProof.LargeT.Hyper

@[expose] public section

open Finset
namespace LargeT
variable {r n d m k : ℕ}

/-- sets of the layer `k` whose part below `m` lies in `X` and whose part above contains that of `X` -/
def comp (n d m k : ℕ) (X : Finset ℕ) : Finset (Finset ℕ) :=
  (layer n d m k).filter fun A => A ∩ range m ⊆ X ∩ range m ∧ X ∩ Ico m n ⊆ A ∩ Ico m n

theorem mem_comp {X A : Finset ℕ} : A ∈ comp n d m k X ↔
    A ∈ layer n d m k ∧ A ∩ range m ⊆ X ∩ range m ∧ X ∩ Ico m n ⊆ A ∩ Ico m n := mem_filter

theorem comp_nonempty (hm : m ≤ n) (hk : k ≤ d) (hd : d - k ≤ n - m) {X : Finset ℕ} (h1 : k ≤ (X ∩ range m).card)
    (h2 : (X ∩ Ico m n).card + k ≤ d) : (comp n d m k X).Nonempty := by
  obtain ⟨J, hJ, hJc⟩ := exists_subset_card_eq h1
  obtain ⟨B, hB, hB2, hBc⟩ := exists_subsuperset_card_eq (inter_subset_right : X ∩ Ico m n ⊆ Ico m n)
    (by omega : (X ∩ Ico m n).card ≤ d - k) (by rw [Nat.card_Ico]; exact hd)
  have hJm : J ⊆ range m := hJ.trans inter_subset_right
  have hdis : Disjoint J B := (range_disj m n).mono hJm hB2
  have e1 : (J ∪ B) ∩ range m = J := by
    rw [union_inter_distrib_right, inter_eq_left.mpr hJm,
      disjoint_iff_inter_eq_empty.mp ((range_disj m n).symm.mono_left hB2), union_empty]
  have e2 : (J ∪ B) ∩ Ico m n = B := by
    rw [union_inter_distrib_right, inter_eq_left.mpr hB2,
      disjoint_iff_inter_eq_empty.mp ((range_disj m n).mono_left hJm), empty_union]
  refine ⟨J ∪ B, mem_comp.mpr ⟨mem_layer.mpr ⟨mem_Cn.mpr ⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩⟩
  · rw [range_split hm]; exact union_subset_union hJm hB2
  · rw [card_union_of_disjoint hdis, hJc, hBc]; omega
  · unfold sz; rw [e1, hJc]
  · rw [e1]; exact hJ
  · rw [e2]; exact hB

/-- a permutation of the labels that keeps `[m]` and `[n]` -/
structure Keeps (n m : ℕ) (e : Equiv.Perm ℕ) : Prop where
  top : ∀ x, e x < n ↔ x < n
  mid : ∀ x, e x < m ↔ x < m

theorem Keeps.lo {e : Equiv.Perm ℕ} (h : Keeps n m e) (A : Finset ℕ) :
    A.map e.toEmbedding ∩ range m = (A ∩ range m).map e.toEmbedding := by
  ext x; obtain ⟨y, rfl⟩ := e.surjective x
  simp [h.mid]

theorem Keeps.hi {e : Equiv.Perm ℕ} (h : Keeps n m e) (A : Finset ℕ) :
    A.map e.toEmbedding ∩ Ico m n = (A ∩ Ico m n).map e.toEmbedding := by
  ext x; obtain ⟨y, rfl⟩ := e.surjective x
  have := h.mid y; have := h.top y
  simp only [mem_inter, mem_map_equiv, Equiv.symm_apply_apply, mem_Ico]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by omega, by omega⟩

theorem Keeps.mem_layer {e : Equiv.Perm ℕ} (h : Keeps n m e) (A : Finset ℕ) :
    A.map e.toEmbedding ∈ layer n d m k ↔ A ∈ layer n d m k := by
  rw [LargeT.mem_layer, LargeT.mem_layer, mem_Cn, mem_Cn, card_map]
  unfold sz; rw [h.lo, card_map]
  have : A.map e.toEmbedding ⊆ range n ↔ A ⊆ range n := by
    constructor
    · intro h1 x hx
      have := mem_range.mp (h1 (mem_map_of_mem _ hx)); exact mem_range.mpr ((h.top x).mp this)
    · intro h1 y hy
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
      exact mem_range.mpr ((h.top x).mpr (mem_range.mp (h1 hx)))
  rw [this]

theorem Keeps.mem_comp {e : Equiv.Perm ℕ} (h : Keeps n m e) (A X : Finset ℕ) :
    A.map e.toEmbedding ∈ comp n d m k (X.map e.toEmbedding) ↔ A ∈ comp n d m k X := by
  rw [LargeT.mem_comp, LargeT.mem_comp, h.mem_layer, h.lo, h.lo, h.hi, h.hi, map_subset_map, map_subset_map]

theorem map_back (e : Equiv.Perm ℕ) (B : Finset ℕ) : (B.map e.symm.toEmbedding).map e.toEmbedding = B := by
  ext x; simp

theorem Keeps.comp_card {e : Equiv.Perm ℕ} (h : Keeps n m e) (X : Finset ℕ) :
    (comp n d m k (X.map e.toEmbedding)).card = (comp n d m k X).card := by
  symm
  refine card_bij (fun A _ => A.map e.toEmbedding) (fun A hA => (h.mem_comp A X).mpr hA)
    (fun A _ B _ h => map_injective _ h) fun B hB => ?_
  refine ⟨B.map e.symm.toEmbedding, (h.mem_comp _ X).mp ?_, map_back e B⟩
  rw [map_back]; exact hB

/-- two sets of one layer differ by such a permutation -/
theorem exists_keeps {A A' : Finset ℕ} (hA : A ∈ layer n d m k) (hA' : A' ∈ layer n d m k) :
    ∃ σ : Equiv.Perm (Fin n), ∃ e : Equiv.Perm ℕ, Keeps n m e ∧ A.map e.toEmbedding = A' ∧
      ∀ x : Fin n, e x = σ x := by
  classical
  obtain ⟨h1, h2⟩ := mem_layer.mp hA
  obtain ⟨h1', h2'⟩ := mem_layer.mp hA'
  obtain ⟨hs, hc⟩ := mem_Cn.mp h1
  obtain ⟨hs', hc'⟩ := mem_Cn.mp h1'
  -- colour the labels by the side and by membership
  let κ : Finset ℕ → Fin n → Bool × Bool := fun B x => (decide (x.val < m), decide (x.val ∈ B))
  have cnt : ∀ (B : Finset ℕ), B ⊆ range n → B.card = d → sz m B = k → ∀ p : ℕ → Prop, ∀ [DecidablePred p],
      (univ.filter fun x : Fin n => p x.val).card = ((range n).filter p).card := by
    intro B _ _ _ p _
    refine card_bij (fun x _ => x.val) (fun x hx => mem_filter.mpr ⟨mem_range.mpr x.isLt, (mem_filter.mp hx).2⟩)
      (fun x _ y _ h => Fin.ext h) fun y hy => ?_
    obtain ⟨h1, h2⟩ := mem_filter.mp hy
    exact ⟨⟨y, mem_range.mp h1⟩, mem_filter.mpr ⟨mem_univ _, h2⟩, rfl⟩
  have fib : ∀ c : Bool × Bool, Fintype.card {x // κ A x = c} = Fintype.card {x // κ A' x = c} := by
    have val : ∀ (B : Finset ℕ), B ⊆ range n → B.card = d → sz m B = k → ∀ c : Bool × Bool,
        Fintype.card {x // κ B x = c} = match c with
          | (true, true) => k
          | (true, false) => (range n ∩ range m).card - k
          | (false, true) => d - k
          | (false, false) => (range n \ range m).card - (d - k) := by
      intro B hB hBc hBk c
      have hin : (B ∩ range m).card = k := hBk
      have hout : (B \ range m).card = d - k := by
        have := card_sdiff_add_card_inter B (range m); omega
      rw [Fintype.card_subtype]
      rcases c with ⟨_ | _, _ | _⟩
      · have e : (univ.filter fun x : Fin n => κ B x = (false, false)) = univ.filter fun x : Fin n => ¬ x.val < m ∧ x.val ∉ B := by
          ext x; simp [κ]
        rw [e, cnt B hB hBc hBk (fun x => ¬ x < m ∧ x ∉ B)]
        have e2 : (range n).filter (fun x => ¬ x < m ∧ x ∉ B) = (range n \ range m) \ (B \ range m) := by
          ext x; simp only [mem_filter, mem_sdiff, mem_range]; tauto
        rw [e2, card_sdiff_of_subset (sdiff_subset_sdiff hB Subset.rfl), hout]
      · have e : (univ.filter fun x : Fin n => κ B x = (false, true)) = univ.filter fun x : Fin n => ¬ x.val < m ∧ x.val ∈ B := by
          ext x; simp [κ]
        rw [e, cnt B hB hBc hBk (fun x => ¬ x < m ∧ x ∈ B)]
        have e2 : (range n).filter (fun x => ¬ x < m ∧ x ∈ B) = B \ range m := by
          ext x; have := @hB x
          simp only [mem_filter, mem_sdiff, mem_range] at this ⊢; tauto
        rw [e2, hout]
      · have e : (univ.filter fun x : Fin n => κ B x = (true, false)) = univ.filter fun x : Fin n => x.val < m ∧ x.val ∉ B := by
          ext x; simp [κ]
        rw [e, cnt B hB hBc hBk (fun x => x < m ∧ x ∉ B)]
        have e2 : (range n).filter (fun x => x < m ∧ x ∉ B) = (range n ∩ range m) \ (B ∩ range m) := by
          ext x; simp only [mem_filter, mem_sdiff, mem_inter, mem_range]; tauto
        rw [e2, card_sdiff_of_subset (inter_subset_inter hB Subset.rfl), hin]
      · have e : (univ.filter fun x : Fin n => κ B x = (true, true)) = univ.filter fun x : Fin n => x.val < m ∧ x.val ∈ B := by
          ext x; simp [κ]
        rw [e, cnt B hB hBc hBk (fun x => x < m ∧ x ∈ B)]
        have e2 : (range n).filter (fun x => x < m ∧ x ∈ B) = B ∩ range m := by
          ext x; have := @hB x
          simp only [mem_filter, mem_inter, mem_range] at this ⊢; tauto
        rw [e2, hin]
    intro c; rw [val A hs hc h2 c, val A' hs' hc' h2' c]
  let σ : Equiv.Perm (Fin n) := Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (fib c)
  have hσ : ∀ x, κ A' (σ x) = κ A x := fun x => Equiv.ofFiberEquiv_map _ x
  let e : Equiv.Perm ℕ := σ.extendDomain (Fin.equivSubtype (n := n))
  have he : ∀ x : Fin n, e x = σ x := fun x => Equiv.Perm.extendDomain_apply_image σ Fin.equivSubtype x
  have he' : ∀ x, ¬ x < n → e x = x := fun x hx => Equiv.Perm.extendDomain_apply_not_subtype σ Fin.equivSubtype hx
  have hk : ∀ x : Fin n, ((e x < m) ↔ (x.val < m)) ∧ (e x ∈ A' ↔ x.val ∈ A) := fun x => by
    rw [he]
    have := hσ x
    simp only [κ, Prod.mk.injEq, decide_eq_decide] at this
    exact this
  have top : ∀ x, e x < n ↔ x < n := fun x => by
    by_cases hx : x < n
    · have := he ⟨x, hx⟩; simp only at this; rw [this]; exact ⟨fun _ => hx, fun _ => (σ ⟨x, hx⟩).isLt⟩
    · rw [he' x hx]
  refine ⟨σ, e, ⟨top, fun x => ?_⟩, ?_, he⟩
  · by_cases hx : x < n
    · exact (hk ⟨x, hx⟩).1
    · rw [he' x hx]
  · ext y; obtain ⟨x, rfl⟩ := e.surjective y
    simp only [mem_map_equiv, Equiv.symm_apply_apply]
    by_cases hx : x < n
    · exact (hk ⟨x, hx⟩).2.symm
    · rw [he' x hx]
      exact ⟨fun h => absurd (mem_range.mp (hs h)) hx, fun h => absurd (mem_range.mp (hs' h)) hx⟩

theorem cl_perm {σ : Equiv.Perm (Fin n)} {e : Equiv.Perm ℕ} (hk : Keeps n m e) (he : ∀ x : Fin n, e x = σ x)
    (χ : Fin n → Fin r) (i : Fin r) : (cl (χ ∘ σ) i).map e.toEmbedding = cl χ i := by
  ext y; obtain ⟨x, rfl⟩ := e.surjective y
  simp only [mem_map_equiv, Equiv.symm_apply_apply, mem_cl]
  constructor
  · rintro ⟨h, h2⟩
    refine ⟨(hk.top x).mpr h, ?_⟩
    rw [← h2]; exact congrArg χ (Fin.ext (he ⟨x, h⟩))
  · rintro ⟨h, h2⟩
    have hx := (hk.top x).mp h
    refine ⟨hx, ?_⟩
    rw [← h2]; exact congrArg χ (Fin.ext (he ⟨x, hx⟩).symm)

/-- the share of `Q` among the compatible sets -/
noncomputable def shr (n d m k : ℕ) (Q : Finset (Finset ℕ)) (X : Finset ℕ) : ℝ :=
  ((comp n d m k X).filter fun A => A ∈ Q).card / (comp n d m k X).card

theorem shr_nonneg (Q : Finset (Finset ℕ)) (X : Finset ℕ) : 0 ≤ shr n d m k Q X :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem shr_le (Q : Finset (Finset ℕ)) (X : Finset ℕ) : shr n d m k Q X ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (Nat.cast_nonneg _)

/-- averages over colourings do not see which sets of the layer are chosen -/
theorem sym_avg (w : (Fin n → Fin r) → ℝ)
    (hw : ∀ (σ : Equiv.Perm (Fin n)) (e : Equiv.Perm ℕ), Keeps n m e → (∀ x : Fin n, e x = σ x) → ∀ χ, w (χ ∘ σ) = w χ)
    (i : Fin r) {Q : Finset (Finset ℕ)} (hQ : Q ⊆ layer n d m k) :
    Ex r n (fun χ => w χ * shr n d m k Q (cl χ i)) * (layer n d m k).card =
      Q.card * Ex r n (fun χ => w χ * shr n d m k (layer n d m k) (cl χ i)) := by
  classical
  let N : Finset ℕ → ℝ := fun A => Ex r n fun χ => w χ * ((if A ∈ comp n d m k (cl χ i) then 1 else 0) / (comp n d m k (cl χ i)).card)
  have hN : ∀ A ∈ layer n d m k, ∀ A' ∈ layer n d m k, N A = N A' := by
    intro A hA A' hA'
    obtain ⟨σ, e, hk, hAe, he⟩ := exists_keeps hA hA'
    change (∑ χ, _) / _ = (∑ χ, _) / _
    congr 1
    refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl _)) _ _ fun χ => ?_
    obtain ⟨χ', rfl⟩ : ∃ χ' : Fin n → Fin r, χ = χ' ∘ σ := ⟨χ ∘ σ.symm, by funext x; simp⟩
    have e1 : (Equiv.arrowCongr σ (Equiv.refl (Fin r))) (χ' ∘ σ) = χ' := by funext x; simp [Equiv.arrowCongr]
    rw [e1, hw σ e hk he, ← cl_perm hk he χ' i, hk.comp_card, ← hAe]
    simp only [hk.mem_comp]
  have sumN : ∀ Q ⊆ layer n d m k, Ex r n (fun χ => w χ * shr n d m k Q (cl χ i)) = ∑ A ∈ Q, N A := by
    intro Q _
    change _ = ∑ A ∈ Q, Ex r n _
    rw [← Ex_sum]
    congr 1; funext χ
    rw [← mul_sum, ← sum_div]
    unfold shr
    congr 2
    rw [filter_mem_eq_inter, inter_comm, ← filter_mem_eq_inter, card_filter]
    push_cast; rfl
  rcases (layer n d m k).eq_empty_or_nonempty with h | ⟨A₀, hA₀⟩
  · have : Q = ∅ := subset_empty.mp (h ▸ hQ)
    simp [this, h]
  · have s1 : ∀ Q ⊆ layer n d m k, ∑ A ∈ Q, N A = Q.card * N A₀ := fun Q hQ => by
      rw [sum_congr rfl (fun A hA => hN A (hQ hA) A₀ hA₀), sum_const, nsmul_eq_mul]
    rw [sumN Q hQ, sumN _ Subset.rfl, s1 Q hQ, s1 _ Subset.rfl]; ring

end LargeT
