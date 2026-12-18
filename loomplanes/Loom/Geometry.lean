module
public import Loom.Covers

@[expose] public section
namespace Loom
open Finset Function

variable {V : Type} [DecidableEq V] {r : ℕ} {H : Fin (r+1) → Family V}

/-- Each parallel class is a matching. Giving each of its lines weight one
saturates every active point and gives total weight equal to the order. -/
theorem Affine.matching (h : Affine r H) (i : Fin (r+1)) : Match (H i) r := by
  obtain ⟨_, P, _, hp, _⟩ := h
  obtain ⟨hc, _, hd⟩ := hp i
  refine ⟨fun _ => 1, fun _ _ => zero_le_one, ?_, by simp [hc]⟩
  intro v
  unfold load
  by_cases he : ∃ e ∈ H i, v ∈ e
  · obtain ⟨e, he, hv⟩ := he
    rw [sum_eq_single_of_mem e he]
    · simp [hv]
    intro f hf hne
    exact ite_eq_right (disjoint_left.mp (hd he hf hne.symm) hv)
  · push Not at he
    rw [sum_eq_zero (fun e he' => ite_eq_right (he e he'))]
    exact zero_le_one

theorem sharp_of_affine {n : ℕ} {A : Fin (r+1) → Family (Fin n)}
    (h : Affine r A) : Sharp r :=
  ⟨n, A, h.1, h.matching⟩

/-- Number the lines in each parallel class. Two distinct coordinates
identify a point bijectively, since the corresponding lines meet once. -/
theorem Affine.coordinates (h : Affine r H) :
    ∃ P : Finset V, ∃ c : Fin (r+1) → P → Fin r,
      ∀ i j, i ≠ j → Bijective (fun p => (c i p, c j p)) := by
  obtain ⟨_, P, hP, hp, hint, _⟩ := h
  have hline (i : Fin (r+1)) (p : P) : ∃ e : H i, p.val ∈ e.val := by
    have hm : p.val ∈ active (H i) := (hp i).2.1.symm ▸ p.property
    obtain ⟨e, he, hpe⟩ := mem_biUnion.mp hm
    exact ⟨⟨e, he⟩, hpe⟩
  choose line hmem using hline
  let num (i : Fin (r+1)) : H i ≃ Fin r :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (hp i).1)
  let c (i : Fin (r+1)) (p : P) := num i (line i p)
  refine ⟨P, c, fun i j hij => (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨?_, by simp [hP]⟩⟩
  intro p q hpq
  have aux (k : Fin (r+1)) (he : c k p = c k q) : q.val ∈ (line k p).val := by
    rw [(num k).injective he]
    exact hmem k q
  apply Subtype.ext
  exact card_le_one_iff.mp (hint i j hij _ (line i p).property _ (line j p).property).le
    (mem_inter.mpr ⟨hmem i p, hmem j p⟩)
    (mem_inter.mpr ⟨aux i (congrArg Prod.fst hpq), aux j (congrArg Prod.snd hpq)⟩)

/-- Rows and columns are permutations of the symbols. -/
def Latin (L : Fin r → Fin r → Fin r) : Prop :=
  (∀ x, Bijective (L x)) ∧ ∀ y, Bijective (fun x => L x y)

/-- The two symbols together label the cells bijectively. -/
def OrthogonalPair (r : ℕ) : Prop :=
  ∃ L K : Fin r → Fin r → Fin r, Latin L ∧ Latin K ∧
    Bijective (fun p : Fin r × Fin r => (L p.1 p.2, K p.1 p.2))

/-- Rows and columns come from two classes. Two further classes give
orthogonal Latin squares, regardless of the chosen line numberings. -/
theorem Affine.orthogonal (h : Affine r H) (hr : 3 ≤ r) : OrthogonalPair r := by
  obtain ⟨P, c, hc⟩ := h.coordinates
  let i : Fin (r+1) := ⟨0, by omega⟩
  let j : Fin (r+1) := ⟨1, by omega⟩
  let k : Fin (r+1) := ⟨2, by omega⟩
  let l : Fin (r+1) := ⟨3, by omega⟩
  let grid := Equiv.ofBijective _ (hc i j (by simp [i, j]))
  let square (a : Fin (r+1)) (x y : Fin r) := c a (grid.symm (x,y))
  have xcoord (x y : Fin r) : c i (grid.symm (x,y)) = x :=
    congrArg Prod.fst (grid.apply_symm_apply (x,y))
  have ycoord (x y : Fin r) : c j (grid.symm (x,y)) = y :=
    congrArg Prod.snd (grid.apply_symm_apply (x,y))
  have latin (a : Fin (r+1)) (hi : i ≠ a) (hj : j ≠ a) : Latin (square a) := by
    constructor
    · intro x
      apply Finite.injective_iff_bijective.mp
      intro y z hyz
      have hq : grid.symm (x,y) = grid.symm (x,z) :=
        (hc i a hi).injective (Prod.ext ((xcoord x y).trans (xcoord x z).symm) hyz)
      exact congrArg Prod.snd (grid.symm.injective hq)
    · intro y
      apply Finite.injective_iff_bijective.mp
      intro x z hxz
      have hq : grid.symm (x,y) = grid.symm (z,y) :=
        (hc j a hj).injective (Prod.ext ((ycoord x y).trans (ycoord z y).symm) hxz)
      exact congrArg Prod.fst (grid.symm.injective hq)
  exact ⟨square k, square l, latin k (by simp [i,k]) (by simp [j,k]),
    latin l (by simp [i,l]) (by simp [j,l]),
    (hc k l (by simp [k,l])).comp grid.symm.bijective⟩

/-- One line from each class through a given point exhausts all other
points. Consequently the line through that point in a class is unique. -/
theorem affine_of_exact (hr : 2 ≤ r) (hs : System r H)
    (P : Finset V) (hP : P.card = r*r) (ha : ∀ i, active (H i) = P)
    (hex : ∀ i j, i ≠ j → ∀ e ∈ H i, ∀ f ∈ H j, (e ∩ f).card = 1) :
    Affine r H := by
  have sub (i) (e) (he : e ∈ H i) : e ⊆ P := by
    rw [← ha i]
    exact fun _ hv => mem_biUnion.mpr ⟨e, he, hv⟩
  have sep (v w : V) (i j) (hij : i ≠ j) (e) (he : e ∈ H i) (f) (hf : f ∈ H j)
      (hve : v ∈ e) (hvf : v ∈ f) (hwe : w ∈ e) (hwf : w ∈ f) : w = v :=
    card_le_one_iff.mp (hex i j hij e he f hf).le
      (mem_inter.mpr ⟨hwe, hwf⟩) (mem_inter.mpr ⟨hve, hvf⟩)
  have star (v) (hv : v ∈ P) :
      ∃ L : Fin (r+1) → Finset V, (∀ i, L i ∈ H i ∧ v ∈ L i) ∧
      (∀ w ∈ P, v ≠ w → ∃ i, w ∈ L i) ∧
      ∀ i, ∀ e ∈ H i, v ∈ e → e = L i := by
    have through (i) : ∃ e ∈ H i, v ∈ e := by
      have hm : v ∈ active (H i) := (ha i).symm ▸ hv
      exact mem_biUnion.mp hm
    choose L hL hvL using through
    let R := fun i => (L i).erase v
    have hd : (↑(univ : Finset (Fin (r+1))) : Set (Fin (r+1))).PairwiseDisjoint R := by
      intro i _ j _ hij
      apply disjoint_left.mpr
      intro w hi hj
      exact (mem_erase.mp hi).1 (sep v w i j hij _ (hL i) _ (hL j) (hvL i) (hvL j)
        (mem_erase.mp hi).2 (mem_erase.mp hj).2)
    have heq : univ.biUnion R = P.erase v := by
      apply eq_of_subset_of_card_le
      · intro w hw
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp hw
        exact mem_erase.mpr ⟨(mem_erase.mp hi).1, sub i _ (hL i) (mem_erase.mp hi).2⟩
      rw [card_biUnion hd, card_erase_of_mem hv, hP]
      have hc (i) : (R i).card = r-1 := by
        rw [show R i = (L i).erase v from rfl, card_erase_of_mem (hvL i), hs.1 i _ (hL i)]
      simp only [hc, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      rw [Nat.mul_sub, Nat.add_mul, Nat.one_mul, Nat.mul_one]
      omega
    have cov (w) (hw : w ∈ P) (hne : v ≠ w) : ∃ i, w ∈ L i := by
      have hx : w ∈ univ.biUnion R := by rw [heq]; exact mem_erase.mpr ⟨hne.symm, hw⟩
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
      exact ⟨i, (mem_erase.mp hi).2⟩
    refine ⟨L, fun i => ⟨hL i, hvL i⟩, cov, ?_⟩
    intro i e he hve
    apply eq_of_subset_of_card_le _ (by rw [hs.1 i _ (hL i), hs.1 i e he])
    intro w hw
    by_cases h : v = w
    · exact h ▸ hvL i
    obtain ⟨j, hj⟩ := cov w (sub i e he hw) h
    by_cases hij : i = j
    · exact hij.symm ▸ hj
    exact (h (sep v w i j hij e he _ (hL j) hve (hvL j) hw hj).symm).elim
  refine ⟨hs, P, hP, ?_, hex, ?_⟩
  · intro i
    have disj : (H i : Set (Finset V)).Pairwise Disjoint := by
      intro e he f hf hne
      apply disjoint_left.mpr
      intro v hv hv'
      obtain ⟨L, _, _, hu⟩ := star v (sub i e he hv)
      exact hne ((hu i e he hv).trans (hu i f hf hv').symm)
    refine ⟨?_, ha i, disj⟩
    have hcard : (active (H i)).card = (H i).card * r := by
      unfold active
      rw [card_biUnion (show (H i : Set (Finset V)).PairwiseDisjoint id from disj)]
      simp only [id_eq, sum_congr rfl (hs.1 i), sum_const, smul_eq_mul]
    rw [ha i, hP] at hcard
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r) hcard.symm
  · intro v hv w hw hne
    obtain ⟨L, hL, cov, hu⟩ := star v hv
    obtain ⟨i, hi⟩ := cov w hw hne
    refine ⟨L i, ⟨⟨i, (hL i).1⟩, (hL i).2, hi⟩, ?_⟩
    rintro e ⟨⟨j, hj⟩, he, he'⟩
    by_cases hij : i = j
    · subst j
      exact hu i e hj he
    exact (hne (sep v w i j hij _ (hL i).1 e hj (hL i).2 he hi he').symm).elim

/-- A positive load witnesses membership of the vertex in a positive edge. -/
theorem active_of_positive {F : Family V} {w : Finset V → ℝ} {v : V}
    (h : 0 < load F w v) : v ∈ active (F.filter fun e => 0 < w e) := by
  by_contra hv
  apply not_lt_of_ge _ h
  apply sum_nonpos
  intro e he
  split
  · rename_i hve
    exact le_of_not_gt (fun hp => hv (mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨he, hp⟩, hve⟩))
  · exact le_rfl

theorem affine_of_matching (hr : 2 ≤ r) (hs : System r H)
    (hm : ∀ i, Match (H i) r) :
    ∃ A : Fin (r+1) → Family V, Affine r A ∧ ∀ i, A i ⊆ H i := by
  choose w hw hcap hmass using hm
  let A := fun i => (H i).filter fun e => 0 < w i e
  have sub (i) : A i ⊆ H i := filter_subset _ _
  have sub' (i) : active (A i) ⊆ active (H i) := by
    intro v hv
    obtain ⟨e, he, hv⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨e, sub i he, hv⟩
  have star (i j) (hij : i ≠ j) (v) (hv : v ∈ active (H i)) :
      load (H j) (w j) v = 1 := by
    obtain ⟨e, he, hve⟩ := mem_biUnion.mp hv
    have h := load_floor (hw j) (hcap j) (hs.2 i j hij e he) (hs.1 i e he) hve
    exact le_antisymm (hcap j v) (by linarith [hmass j])
  have contain (i j) (hij : i ≠ j) : active (H i) ⊆ active (A j) :=
    fun v hv => active_of_positive (by rw [star i j hij v hv]; norm_num)
  have other (i : Fin (r+1)) : ∃ j, i ≠ j := by
    by_cases hi : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by simp [hi]⟩
    · exact ⟨_, hi⟩
  have same (i j) : active (H i) ⊆ active (A j) := by
    by_cases hij : i = j
    · subst j
      obtain ⟨k, hk⟩ := other i
      exact Subset.trans (contain i k hk) (Subset.trans (sub' k) (contain k i hk.symm))
    exact contain i j hij
  let P := active (H 0)
  have hA (i) : active (A i) = P :=
    Subset.antisymm (Subset.trans (sub' i) (Subset.trans (same i 0) (sub' 0))) (same 0 i)
  have sat (i) (v) (hv : v ∈ P) : load (H i) (w i) v = 1 := by
    obtain ⟨j, hj⟩ := other i
    exact star j i hj.symm v (sub' j ((hA j).symm ▸ hv))
  have nonempty (i) : (H i).Nonempty := by
    by_contra hn
    have z := hmass i
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at z
    have : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    linarith
  have equality (i j) (hij : i ≠ j) (e) (he : e ∈ H i) :
      ∑ f ∈ H j, w j f * (e ∩ f).card = (r : ℝ) := by
    rw [← load_sum]
    have hx (v) (hv : v ∈ e) : load (H j) (w j) v = 1 :=
      star i j hij v (mem_biUnion.mpr ⟨e, he, hv⟩)
    rw [sum_congr rfl hx, sum_const, nsmul_eq_mul, mul_one, hs.1 i e he]
  have mass (i) : ∑ e ∈ H i, w i e = (r : ℝ) := by
    obtain ⟨j, hj⟩ := other i
    obtain ⟨e, he⟩ := nonempty j
    have hb := cover_load (hw i) e (hs.2 j i hj.symm e he)
    rw [load_sum, equality j i hj.symm e he] at hb
    exact le_antisymm hb (hmass i)
  have hP : P.card = r*r := by
    have eq := load_sum (H 0) (w 0) P
    have term (e) (he : e ∈ H 0) : w 0 e * (P ∩ e).card = w 0 e * (r : ℝ) := by
      have he' : e ⊆ P := fun _ hv => mem_biUnion.mpr ⟨e, he, hv⟩
      rw [inter_eq_right.mpr he', hs.1 0 e he]
    rw [sum_congr rfl (sat 0), sum_const, nsmul_eq_mul, mul_one,
      sum_congr rfl term, ← sum_mul, mass] at eq
    exact_mod_cast eq
  refine ⟨A, affine_of_exact hr ⟨fun i e he => hs.1 i e (sub i he),
    fun i j hij e he f hf => hs.2 i j hij e (sub i he) f (sub j hf)⟩ P hP hA ?_, sub⟩
  intro i j hij e he f hf
  have hle (g) (hg : g ∈ H j) : w j g ≤ w j g * (e ∩ g).card :=
    le_mul_of_one_le_right (hw j g hg)
      (by exact_mod_cast card_pos.mpr (hs.2 i j hij e (sub i he) g hg))
  have eq := (sum_eq_sum_iff_of_le hle).mp
    ((mass j).trans (equality i j hij e (sub i he)).symm) f (sub j hf)
  have hp : 0 < w j f := (mem_filter.mp hf).2
  have : ((e ∩ f).card : ℝ) = 1 := mul_left_cancel₀ hp.ne' (eq.symm.trans (mul_one _).symm)
  exact_mod_cast this

theorem question32 (hr : 2 ≤ r) :
    Sharp r ↔ ∃ n, ∃ H : Fin (r+1) → Family (Fin n), Affine r H := by
  constructor
  · rintro ⟨n, H, hs, hm⟩
    obtain ⟨A, hA, _⟩ := affine_of_matching hr hs hm
    exact ⟨n, A, hA⟩
  · rintro ⟨n, A, hA⟩
    exact sharp_of_affine hA

theorem orthogonal_of_sharp (hr : 3 ≤ r) (h : Sharp r) : OrthogonalPair r := by
  obtain ⟨n, A, hA⟩ := (question32 (by omega : 2 ≤ r)).mp h
  exact hA.orthogonal hr

end Loom
