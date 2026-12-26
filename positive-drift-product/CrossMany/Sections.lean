module
public import CrossMany.Core
public import CrossMany.Root
@[expose] public section
noncomputable section
open EF Finset
namespace CrossMany
variable {n r t : ℕ} {p : Fin r → ℝ} {F : Fin r → Family n}

def upper (x : Fin n) (U : Family n) : Family n := univ.filter fun X => insert x X ∈ U
def lower (x : Fin n) (U : Family n) : Family n := univ.filter fun X => X.erase x ∈ U

theorem increasing (hp : Valid p) (hn : t ≤ n) (hf : Best p t F) (i : Fin r)
    {X Y : PointSet n} (hx : X ∈ F i) (h : X ⊆ Y) : Y ∈ F i := by
  let G := fun j => univ.filter fun Z : PointSet n => ∃ W ∈ F j, W ⊆ Z
  have sub (j) : F j ⊆ G j := fun Z hz => mem_filter.mpr ⟨mem_univ _,Z,hz,Subset.rfl⟩
  have c : Cross t G := by
    intro A ha
    choose W hw he using fun j => (mem_filter.mp (ha j)).2
    exact (hf.1 W hw).trans (card_le_card (fun x h => mem_filter.mpr
      ⟨mem_univ _,fun j => he j ((mem_filter.mp h).2 j)⟩))
  rw [maximal hp hn hf c sub]
  exact mem_filter.mpr ⟨mem_univ _,X,hx,h⟩

theorem competitor (hf : Cross t F) (x : Fin n) (i : Fin r) :
    Cross t (fun j => if j = i then lower x (F j) else upper x (F j)) := by
  intro A ha
  let W := fun j => if j = i then (A j).erase x else insert x (A j)
  have hw (j) : W j ∈ F j := by
    specialize ha j
    by_cases h : j = i <;> simpa [W,h,upper,lower] using ha
  apply (hf W hw).trans
  apply card_le_card
  intro y hy
  have a := (mem_filter.mp hy).2
  have b : y ≠ x := (mem_erase.mp (show y ∈ (A i).erase x by simpa [W] using a i)).1
  refine mem_filter.mpr ⟨mem_univ _,fun j => ?_⟩
  by_cases h : j = i <;> simpa [W,h,b] using a j

private theorem split_mass {a : ℝ} (_ha : 0 < a ∧ a < 1) (x : Fin n) (U : Family n)
    (free : ∀ X, insert x X ∈ U ↔ X.erase x ∈ U) :
    μ a (U.filter fun X => x ∈ X) = a * μ a U ∧
    μ a (U.filter fun X => x ∉ X) = (1-a)*μ a U := by
  let E := U.filter fun X => x ∈ X
  let D := U.filter fun X => x ∉ X
  have s : μ a E + μ a D = μ a U := sum_filter_add_sum_filter_not _ _ _
  have e : (1-a)*μ a E = a*μ a D := by
    unfold μ
    rw [mul_sum,mul_sum]
    refine sum_bij' (fun X _ => X.erase x) (fun X _ => insert x X) ?_ ?_ ?_ ?_ ?_
    · intro X h
      obtain ⟨h,hx⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(free X).mp (by rwa [insert_eq_of_mem hx]), notMem_erase _ _⟩
    · intro X h
      obtain ⟨h,hx⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(free X).mpr (by rwa [erase_eq_of_notMem hx]),mem_insert_self _ _⟩
    · exact fun X h => insert_erase (mem_filter.mp h).2
    · exact fun X h => erase_insert (mem_filter.mp h).2
    · intro X h
      have c := card_erase_of_mem (mem_filter.mp h).2
      have u := card_finset_fin_le X
      have v := card_pos.mpr (show X.Nonempty from ⟨x,(mem_filter.mp h).2⟩)
      rw [show n-(X.erase x).card = n-X.card+1 by omega, pow_succ,
        show X.card = (X.erase x).card+1 by omega, pow_succ]
      ring
  change μ a E = _ ∧ μ a D = _
  constructor <;> linarith [congrArg (a*·) s]

theorem sections {a : ℝ} (ha : 0 < a ∧ a < 1) (x : Fin n) (U : Family n) :
    μ a U = a*μ a (upper x U) + (1-a)*μ a (lower x U) ∧
    μ a (U.filter fun X => x ∉ X) = (1-a)*μ a (lower x U) := by
  have u := (split_mass ha x (upper x U) (by simp [upper])).1
  have l := (split_mass ha x (lower x U) (by simp [lower])).2
  rw [show (upper x U).filter (fun X => x ∈ X) = U.filter (fun X => x ∈ X) by
    ext X; by_cases h : x ∈ X <;> simp [upper,h]] at u
  rw [show (lower x U).filter (fun X => x ∉ X) = U.filter (fun X => x ∉ X) by
    ext X; by_cases h : x ∈ X <;> simp [lower,h]] at l
  exact ⟨by rw [← u,← l]; exact (sum_filter_add_sum_filter_not _ _ _).symm, l⟩

theorem posterior (hr : 2 ≤ r) (hp : Valid p) (hn : t ≤ n) (hf : Best p t F)
    {θ : ℝ} (ht : Root p θ) {x : Fin n} (hx : x ∈ support F) (i : Fin r) :
    (∃ X, X ∉ F i ∧ insert x X ∈ F i) ∧
    μ (p i) ((F i).filter fun X => x ∉ X) ≤ rate (p i) θ * μ (p i) (F i) := by
  let E := fun j => μ (p j) (upper x (F j))
  let L := fun j => μ (p j) (lower x (F j))
  let y := fun j => L j/E j
  let P := ∏ j, E j
  let Z := score p F / P
  have sub (j) : F j ⊆ upper x (F j) := fun X h =>
    mem_filter.mpr ⟨mem_univ _,increasing hp hn hf j h (subset_insert _ _)⟩
  have m (j : Fin r) : 0 < μ (p j) (F j) :=
    sum_pos (fun _ _ => mul_pos (pow_pos (hp j).1 _) (pow_pos (sub_pos.mpr (hp j).2) _))
      (rows_nonempty (score_pos hp hn hf) j)
  have le (j) : μ (p j) (F j) ≤ E j := mass_mono (hp j) (sub j)
  have e (j) : 0 < E j := (m j).trans_le (le j)
  have ep : 0 < P := prod_pos fun j _ => e j
  have z0 : 0 < Z := div_pos (score_pos hp hn hf) ep
  have z1 : Z < 1 := by
    obtain ⟨j,X,h⟩ := (mem_filter.mp hx).2
    have a : F j ⊂ upper x (F j) := by
      refine ⟨sub j, fun h' => h ⟨fun u => increasing hp hn hf j u (subset_insert _ _),
        fun u => h' (mem_filter.mpr ⟨mem_univ _,u⟩)⟩⟩
    exact (div_lt_one ep).mpr (prod_lt_prod₀ (fun j _ => m j) (fun j _ => le j)
      ⟨j,mem_univ _,mass_strict (hp j) a⟩)
  have yZ (j) : y j ≤ Z := by
    apply (le_div_iff₀ ep).mpr
    apply le_trans _ (hf.2 _ (competitor hf.1 x j))
    have a : y j * P = ∏ k, ((if k = j then y j else 1) * E k) := by
      rw [prod_mul_distrib]
      simp [P]
    rw [a]
    exact le_of_eq (prod_congr rfl fun k _ => by
      by_cases h : k = j
      · subst k; simp [y,div_mul_cancel₀ _ (e j).ne',L]
      simp [h,E])
  have zt : Z ≤ θ := by
    apply root_barrier hr hp ht z1
    conv_lhs => unfold Z score P
    conv_lhs => rw [← prod_div_distrib]
    apply prod_le_prod₀ (fun j _ => (div_pos (m j) (e j)).le)
    intro j _
    change μ (p j) (F j)/E j ≤ p j+(1-p j)*Z
    rw [(sections (hp j) x (F j)).1,add_div,mul_div_cancel_right₀ _ (e j).ne',mul_div_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (yZ j) (sub_nonneg.mpr (hp j).2.le)) _
  have lt : L i < E i := (div_lt_one (e i)).mp ((yZ i).trans_lt z1)
  constructor
  · by_contra! h
    apply lt.not_ge
    refine mass_mono (hp i) (fun X hX => mem_filter.mpr ⟨mem_univ _,?_⟩)
    by_contra hn'
    apply h _ hn'
    have := (mem_filter.mp hX).2
    by_cases hmem : x ∈ X
    · rwa [insert_erase hmem, ← insert_eq_of_mem hmem]
    rwa [erase_eq_of_notMem hmem]
  obtain ⟨a,b⟩ := sections (hp i) x (F i)
  rw [b, a, rate, div_mul_eq_mul_div, le_div_iff₀
    (add_pos (hp i).1 (mul_pos (sub_pos.mpr (hp i).2) ht.1))]
  have l : L i ≤ θ*E i := (div_le_iff₀ (e i)).mp ((yZ i).trans zt)
  change (1-p i)*L i*(p i+(1-p i)*θ) ≤ (1-p i)*θ*(p i*E i+(1-p i)*L i)
  linarith only [mul_le_mul_of_nonneg_left l (mul_pos (hp i).1 (sub_pos.mpr (hp i).2)).le]
end CrossMany
