module
public import OneSixteenth.FiniteRows
public import OneSixteenth.CertSec

@[expose] public section


/-! The rows used by the certificates hold for every down-closed family of density one sixteenth. -/
namespace FangHuang
open Finset
variable {n : ℕ}

/-- `j`-subsets avoiding `i`. -/
def layer (i : Fin n) (j : ℕ) : Finset (Finset (Fin n)) := (univ.erase i).powerset.filter fun I => I.card = j

theorem mem_layer (i : Fin n) (j : ℕ) (I : Finset (Fin n)) : I ∈ layer i j ↔ i ∉ I ∧ I.card = j := by
  unfold layer
  rw [mem_filter, mem_powerset, subset_erase]; simp

theorem sum_layer (i : Fin n) (g : ℕ → ℝ) (v : Finset (Fin n) → ℝ) :
    ∑ j ∈ range n, g j * ∑ I ∈ layer i j, v I = ∑ I ∈ (univ.erase i).powerset, g I.card * v I := by
  rw [← sum_fiberwise_of_maps_to (s := (univ.erase i).powerset) (t := range n) (g := card)]
  · refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun I hI => ?_
    rw [((mem_layer i j I).mp hI).2]
  · intro I hI
    have := card_le_card (mem_powerset.mp hI)
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at this
    have := i.pos
    exact mem_range.mpr (by omega)

theorem layer_zero (i : Fin n) (v : Finset (Fin n) → ℝ) : ∑ I ∈ layer i 0, v I = v ∅ := by
  have : layer i 0 = {∅} := by
    ext I; rw [mem_layer, mem_singleton, card_eq_zero]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ notMem_empty i, h⟩⟩
  rw [this, sum_singleton]

theorem free_orthogonal (i : Fin n) (x y : Vertex n) :
    2 * ∑ I ∈ (univ.erase i).powerset, chi I x * chi I y =
      2^n * ((if x = y then 1 else 0) + if toggle i x = y then 1 else 0) := by
  have h (z : Vertex n) : ∑ s : Finset (Fin n), chi s z * chi s y =
      ∑ I ∈ (univ.erase i).powerset, chi I z * chi I y +
      ∑ I ∈ (univ.erase i).powerset, chi (insert i I) z * chi (insert i I) y := by
    rw [← sum_powerset_insert (notMem_erase i univ) fun s => chi s z * chi s y,
      insert_erase (mem_univ i), powerset_univ]
  have h1 := h x
  have h2 := h (toggle i x)
  rw [chi_orthogonal] at h1 h2
  have e1 : ∑ I ∈ (univ.erase i).powerset, chi I (toggle i x) * chi I y =
      ∑ I ∈ (univ.erase i).powerset, chi I x * chi I y := by
    refine sum_congr rfl fun I hI => ?_
    rw [chi_toggle fun hh => notMem_erase i univ (mem_powerset.mp hI hh)]
  have e2 : ∑ I ∈ (univ.erase i).powerset, chi (insert i I) (toggle i x) * chi (insert i I) y =
      - ∑ I ∈ (univ.erase i).powerset, chi (insert i I) x * chi (insert i I) y := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun I hI => ?_
    have hi : i ∉ I := fun hh => notMem_erase i univ (mem_powerset.mp hI hh)
    have fac (y : Vertex n) : chi (insert i I) y = chi {i} y * chi I y := by
      unfold chi; rw [prod_insert hi, prod_singleton]
    have fl : chi {i} (toggle i x) = - chi {i} x := by cases hx : x i <;> simp [chi, toggle, hx]
    rw [fac (toggle i x), fac x, chi_toggle hi, fl]; ring
  rw [e1, e2] at h2
  have : (2:ℝ)^n * ((if x = y then 1 else 0) + if toggle i x = y then 1 else 0) =
      (if x = y then 2^n else 0) + if toggle i x = y then 2^n else 0 := by
    split <;> split <;> ring
  rw [this, h1, h2]; ring

theorem free_parseval (i : Fin n) (A B : Finset (Vertex n)) :
    2 * ∑ I ∈ (univ.erase i).powerset, (∑ x ∈ A, chi I x) * ∑ y ∈ B, chi I y =
      2^n * (((A.filter fun x => x ∈ B).card : ℝ) + (A.filter fun x => toggle i x ∈ B).card) := by
  simp_rw [sum_mul_sum]
  rw [sum_comm]
  have (x : Vertex n) : 2 * ∑ I ∈ (univ.erase i).powerset, ∑ y ∈ B, chi I x * chi I y =
      2^n * ((if x ∈ B then 1 else 0) + if toggle i x ∈ B then 1 else 0) := by
    rw [sum_comm, mul_sum]
    simp_rw [free_orthogonal, ← mul_sum, sum_add_distrib, sum_ite_eq]
  rw [mul_sum, sum_congr rfl fun x _ => this x, ← mul_sum, sum_add_distrib]
  simp [filter_mem_eq_inter]

/-- Everything a down-closed family gives on one coordinate. -/
theorem sect_of_downClosed (F : Finset (Vertex n)) (hF : (2 : ℝ)^n = 16 * F.card)
    (hd : DownClosed F) (i : Fin n) :
    ∃ X Y Z : ℕ → ℝ, Sect n (coe F {i}) (lev F) X Y Z := by
  have h0 : (0 : ℝ) < F.card := by have : (0 : ℝ) < 2^n := by positivity
                                   linarith
  have h0' : (F.card : ℝ) ≠ 0 := h0.ne'
  have hF0 : 0 < F.card := by exact_mod_cast h0
  set B := bdry i F with hB
  have cI (I) (hI : I ∈ (univ.erase i).powerset) :
      coe F (insert i I) = (∑ x ∈ B, chi I x) / F.card := by
    unfold coe
    rw [sum_insert_bdry i F (fun x hx => hd x hx i) I
      fun hh => notMem_erase i univ (mem_powerset.mp hI hh)]
  have hb : coe F {i} = B.card / F.card := by
    have := cI ∅ (empty_mem_powerset _)
    rw [insert_empty_eq] at this
    rw [this]; simp [chi]
  have Jc : (univ.erase i : Finset (Fin n)).card = n-1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  have sq2 : (0:ℝ) ≤ ((F.card : ℝ)^2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  refine ⟨fun j => ∑ I ∈ layer i j, coe F I ^ 2, fun j => ∑ I ∈ layer i j, coe F (insert i I) ^ 2,
    fun j => ∑ I ∈ layer i j, coe F I * coe F (insert i I), ?_⟩
  -- cardinalities
  have b1 : B.filter (fun x => x ∈ B) = B := filter_true_of_mem fun _ h => h
  have b2 : B.filter (fun x => toggle i x ∈ B) = ∅ := filter_false_of_mem fun x hx h =>
    (mem_filter.mp hx).2 (mem_filter.mp h).1
  have b3 : F.filter (fun x => x ∈ B) = B := by
    ext x; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
  have b4 : F.filter (fun x => toggle i x ∈ B) = ∅ := filter_false_of_mem fun x hx h => by
    have := (mem_filter.mp h).2
    rw [toggle_twice] at this; exact this hx
  have b5 : F.filter (fun x => x ∈ F) = F := filter_true_of_mem fun _ h => h
  have b6 : ((F.filter fun x => toggle i x ∈ F).card : ℝ) = F.card - B.card := by
    have := card_filter_add_card_filter_not (s := F) (fun x => toggle i x ∈ F)
    rw [hB, bdry, ← this]; push_cast; ring
  have pX := free_parseval i F F
  have pY := free_parseval i B B
  have pZ := free_parseval i F B
  rw [b5, b6, hF] at pX
  rw [b1, b2, hF, card_empty] at pY
  rw [b3, b4, hF, card_empty] at pZ
  have pX' : ∑ I ∈ (univ.erase i).powerset, (∑ x ∈ F, chi I x) * ∑ x ∈ F, chi I x =
      16 * (F.card:ℝ)^2 - 8 * F.card * B.card := by linarith
  have pY' : ∑ I ∈ (univ.erase i).powerset, (∑ x ∈ B, chi I x) * ∑ x ∈ B, chi I x =
      8 * F.card * B.card := by push_cast at pY; linarith
  have pZ' : ∑ I ∈ (univ.erase i).powerset, (∑ x ∈ F, chi I x) * ∑ x ∈ B, chi I x =
      8 * F.card * B.card := by push_cast at pZ; linarith
  have lin (u v : Finset (Fin n) → ℝ) (S T : Finset (Fin n) → ℝ)
      (hu : ∀ I ∈ (univ.erase i).powerset, u I = S I / F.card)
      (hv : ∀ I ∈ (univ.erase i).powerset, v I = T I / F.card) :
      ∑ j ∈ range n, ∑ I ∈ layer i j, u I * v I =
        (∑ I ∈ (univ.erase i).powerset, S I * T I) * ((F.card : ℝ)^2)⁻¹ := by
    have := sum_layer i (fun _ => 1) (fun I => u I * v I)
    simp only [one_mul] at this
    rw [this, sum_mul]
    refine sum_congr rfl fun I hI => ?_
    rw [hu I hI, hv I hI]; ring
  have cc (d) (I : Finset (Fin n)) : (kr I.card (n-1-I.card) d : ℝ) =
      kr I.card ((univ.erase i : Finset (Fin n)).card - I.card) d := by rw [Jc]
  have cc' (d) (I : Finset (Fin n)) : (kr (I.card-1) (n-1-I.card) d : ℝ) =
      kr (I.card-1) ((univ.erase i : Finset (Fin n)).card - I.card) d := by rw [Jc]
  -- the two sections
  let A0 := F.filter fun x => x i = false
  let A1 := F.filter fun x => ¬ x i = false
  have sp (I) : ∑ x ∈ F, chi I x = ∑ x ∈ A0, chi I x + ∑ x ∈ A1, chi I x :=
    (sum_filter_add_sum_filter_not F (fun x => x i = false) _).symm
  have sm (I) (hI : I ∈ (univ.erase i).powerset) :
      ∑ x ∈ B, chi I x = ∑ x ∈ A0, chi I x - ∑ x ∈ A1, chi I x := by
    have hi : i ∉ I := fun hh => notMem_erase i univ (mem_powerset.mp hI hh)
    rw [← sum_insert_bdry i F (fun x hx => hd x hx i) I hi,
      ← sum_filter_add_sum_filter_not F (fun x => x i = false), sub_eq_add_neg, ← sum_neg_distrib]
    have fac (y : Vertex n) : chi (insert i I) y = chi {i} y * chi I y := by
      unfold chi; rw [prod_insert hi, prod_singleton]
    congr 1
    · refine sum_congr rfl fun x hx => ?_
      rw [fac]; simp [chi, (mem_filter.mp hx).2]
    · refine sum_congr rfl fun x hx => ?_
      have := (mem_filter.mp hx).2
      rw [Bool.not_eq_false] at this
      rw [fac]; simp [chi, this]
  have cl0 : ∀ l ∈ univ.erase i, ∀ x ∈ A0, x l = true → toggle l x ∈ A0 := by
    intro l hl x hx h
    obtain ⟨h1, h2⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hd x h1 l h, ?_⟩
    simpa [toggle, (ne_of_mem_erase hl).symm] using h2
  have cl1 : ∀ l ∈ univ.erase i, ∀ x ∈ A1, x l = true → toggle l x ∈ A1 := by
    intro l hl x hx h
    obtain ⟨h1, h2⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hd x h1 l h, ?_⟩
    simpa [toggle, (ne_of_mem_erase hl).symm] using h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [layer_zero, coe_empty F hF0, one_pow]
  · simp only [layer_zero, insert_empty_eq]
  · simp only [layer_zero, coe_empty F hF0, insert_empty_eq, one_mul]
  · refine sum_eq_zero fun I hI => ?_
    obtain ⟨h1, h2⟩ := (mem_layer i n I).mp hI
    have := card_lt_univ_of_notMem h1
    rw [Fintype.card_fin] at this; omega
  · exact fun j => sum_nonneg fun _ _ => sq_nonneg _
  · exact fun j => sum_nonneg fun _ _ => sq_nonneg _
  · exact fun j => sum_mul_sq_le_sq_mul_sq _ _ _
  · have := lin (coe F) (coe F) _ _ (fun I _ => rfl) (fun I _ => rfl)
    simp only [sq (coe F _)]
    rw [this, pX', hb, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero 2 h0')]
    field_simp
  · have := lin (fun I => coe F (insert i I)) (fun I => coe F (insert i I)) _ _ cI cI
    simp only [sq (coe F _)]
    rw [this, pY', hb, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero 2 h0')]
    field_simp
  · have := lin (coe F) (fun I => coe F (insert i I)) _ _ (fun I _ => rfl) cI
    rw [this, pZ', hb, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero 2 h0')]
    field_simp
  · intro j
    have : (univ.filter fun s : Finset (Fin n) => s.card = j+1) =
        layer i (j+1) ∪ (layer i j).image (insert i) := by
      ext s
      rw [mem_filter, mem_union, mem_layer, mem_image]
      constructor
      · rintro ⟨-, h⟩
        by_cases hi : i ∈ s
        · right
          refine ⟨s.erase i, (mem_layer _ _ _).mpr ⟨notMem_erase i s, ?_⟩, insert_erase hi⟩
          rw [card_erase_of_mem hi, h]; rfl
        · exact Or.inl ⟨hi, h⟩
      · rintro (h | ⟨I, hI, rfl⟩)
        · exact ⟨mem_univ _, h.2⟩
        · obtain ⟨h1, h2⟩ := (mem_layer _ _ _).mp hI
          exact ⟨mem_univ _, by rw [card_insert_of_notMem h1, h2]⟩
    unfold lev
    rw [this, sum_union, sum_image]
    · intro I hI I' hI' h
      have h1 := ((mem_layer _ _ _).mp hI).1
      have h2 := ((mem_layer _ _ _).mp hI').1
      rw [← erase_insert h1, h, erase_insert h2]
    · rw [disjoint_left]
      intro s hs hs'
      obtain ⟨I, _, rfl⟩ := mem_image.mp hs'
      exact ((mem_layer _ _ _).mp hs).1 (mem_insert_self i I)
  · intro d
    have h := mul_nonneg (pair_pos (univ.erase i) A1 A1 d) sq2
    rw [sum_mul] at h
    have e := sum_layer i (fun j => (kr j (n-1-j) d : ℝ))
      (fun I => coe F I^2 + coe F (insert i I)^2 - 2*(coe F I * coe F (insert i I)))
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at e
    rw [e]
    have := mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) h
    rw [mul_sum] at this
    refine this.trans_eq (sum_congr rfl fun I hI => ?_)
    rw [cI I hI, sm I hI, cc, coe, sp I]; ring
  · intro d
    have h := mul_nonneg (pair_pos (univ.erase i) B B d) sq2
    rw [sum_mul] at h
    have e := sum_layer i (fun j => (kr j (n-1-j) d : ℝ)) (fun I => coe F (insert i I)^2)
    rw [e]
    refine h.trans_eq (sum_congr rfl fun I hI => ?_)
    rw [cI I hI, cc]; ring
  · intro m
    have h := mul_nonneg (bdry_pos (univ.erase i) A0 A0 cl0 cl0 m) sq2
    rw [sum_mul] at h
    have e := sum_layer i (fun j => ((j * kr (j-1) (n-1-j) m : ℤ) : ℝ))
      (fun I => coe F I^2 + coe F (insert i I)^2 + 2*(coe F I * coe F (insert i I)))
    simp only [sum_add_distrib, ← mul_sum] at e
    rw [e]
    have := mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) h
    rw [mul_sum] at this
    refine this.trans_eq (sum_congr rfl fun I hI => ?_)
    rw [cI I hI, sm I hI, Int.cast_mul, cc', coe, sp I]; push_cast; ring
  · intro m
    have h := mul_nonneg (bdry_pos (univ.erase i) A0 A1 cl0 cl1 m) sq2
    rw [sum_mul] at h
    have e := sum_layer i (fun j => ((j * kr (j-1) (n-1-j) m : ℤ) : ℝ))
      (fun I => coe F I^2 - coe F (insert i I)^2)
    simp only [sum_sub_distrib] at e
    rw [e]
    have := mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) h
    rw [mul_sum] at this
    refine this.trans_eq (sum_congr rfl fun I hI => ?_)
    rw [cI I hI, sm I hI, Int.cast_mul, cc', coe, sp I]; push_cast; ring

end FangHuang
