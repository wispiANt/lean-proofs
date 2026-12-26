module

public import ChanPak.SystemsBasic

@[expose] public section


/-! Coordinate witnesses for the span of each region. Indicators of a closed principal
ideal and its strict version differ at exactly the generator, and dually for filters. -/
open Set
open scoped Classical
noncomputable section
namespace ChanPak.Systems
variable {P Q : Marked} {p q d : ℝ}

def point (F : Rest P → ℝ) (G : Rest Q → ℝ) (t r : ℝ) : Idx P Q → ℝ
  | .inl (.inl i) => F i
  | .inl (.inr j) => G j
  | .inr false => t
  | .inr true => r

private theorem point_mem {F : Rest P → ℝ} {G : Rest Q → ℝ} {r : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hf : ∀ i, F i ∈ Icc 0 p) (hg : ∀ j, G j ∈ Icc 0 q)
    (ha : Antitone F) (hb : Monotone G) (hr : r ∈ Icc 0 d) :
    point F G p r ∈ region P Q p q d :=
  ⟨hf, hg, ha, hb, ⟨hp, le_add_of_nonneg_right hq⟩, fun i _ => (hf i).2,
    fun j _ => sub_le_self _ (hg j).1, hr⟩

private theorem mon_bit {a b : Prop} (h : a → b) :
    (if a then (1 : ℝ) else 0) ≤ (if b then 1 else 0) := by
  by_cases ha : a
  · simp [ha, h ha]
  · simp [ha]
    split <;> simp

private theorem bit_bound (h : 1 ≤ p) (a : Prop) :
    (if a then (1 : ℝ) else 0) ∈ Icc 0 p := by
  split
  · exact ⟨zero_le_one, h⟩
  · exact ⟨le_rfl, zero_le_one.trans h⟩

private theorem bit_sub {α : Type} [PartialOrder α] (a b : α) :
    (if a ≤ b then (1 : ℝ) else 0) - (if a < b then 1 else 0) =
      if a = b then 1 else 0 := by
  by_cases h : a = b
  · simp [h]
  · simp [lt_iff_le_and_ne, h]

theorem basis_u (hp : 1 ≤ p) (hq : 0 ≤ q) (hd : 0 ≤ d) (i : Rest P) :
    Pi.single (u i) (1 : ℝ) ∈ Submodule.span ℝ (region P Q p q d) := by
  let F : Rest P → ℝ := fun a => if a ≤ i then 1 else 0
  let G : Rest P → ℝ := fun a => if a < i then 1 else 0
  have hx : point F (0 : Rest Q → ℝ) p 0 ∈ region P Q p q d :=
    point_mem (zero_le_one.trans hp) hq (fun _ => bit_bound hp _) (fun _ => ⟨le_rfl, hq⟩)
      (fun _ _ h => mon_bit (fun hb => h.trans hb)) monotone_const ⟨le_rfl, hd⟩
  have hy : point G (0 : Rest Q → ℝ) p 0 ∈ region P Q p q d :=
    point_mem (zero_le_one.trans hp) hq (fun _ => bit_bound hp _) (fun _ => ⟨le_rfl, hq⟩)
      (fun _ _ h => mon_bit (fun hb => h.trans_lt hb)) monotone_const ⟨le_rfl, hd⟩
  have hdiff : Pi.single (u i : Idx P Q) (1 : ℝ) =
      point F (0 : Rest Q → ℝ) p 0 - point G 0 p 0 := by
    funext a
    rcases a with ((a|b)|(_|_)) <;> simp [Pi.single_apply, u, point, F, G, bit_sub]
  rw [hdiff]
  exact Submodule.sub_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)

theorem basis_v (hp : 0 ≤ p) (hq : 1 ≤ q) (hd : 0 ≤ d) (j : Rest Q) :
    Pi.single (v j) (1 : ℝ) ∈ Submodule.span ℝ (region P Q p q d) := by
  let F : Rest Q → ℝ := fun a => if j ≤ a then 1 else 0
  let G : Rest Q → ℝ := fun a => if j < a then 1 else 0
  have hx : point (0 : Rest P → ℝ) F p 0 ∈ region P Q p q d :=
    point_mem hp (zero_le_one.trans hq) (fun _ => ⟨le_rfl, hp⟩) (fun _ => bit_bound hq _)
      antitone_const (fun _ _ h => mon_bit (fun hb => hb.trans h)) ⟨le_rfl, hd⟩
  have hy : point (0 : Rest P → ℝ) G p 0 ∈ region P Q p q d :=
    point_mem hp (zero_le_one.trans hq) (fun _ => ⟨le_rfl, hp⟩) (fun _ => bit_bound hq _)
      antitone_const (fun _ _ h => mon_bit (fun hb => hb.trans_le h)) ⟨le_rfl, hd⟩
  have hdiff : Pi.single (v j : Idx P Q) (1 : ℝ) =
      point (0 : Rest P → ℝ) F p 0 - point 0 G p 0 := by
    funext a
    rcases a with ((a|b)|(_|_)) <;> simp [Pi.single_apply, v, point, F, G, bit_sub, eq_comm]
  rw [hdiff]
  exact Submodule.sub_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)

theorem basis_w (hp : 1 ≤ p) (hq : 0 ≤ q) (hd : 0 ≤ d) :
    Pi.single w (1 : ℝ) ∈ region P Q p q d := by
  have hp0 := zero_le_one.trans hp
  have hpq := hp.trans (le_add_of_nonneg_right hq)
  simp [region, u, v, w, z, Antitone, Monotone, hp, hp0, hpq, hq, hd]

theorem basis_z (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : 1 ≤ d) :
    Pi.single z (1 : ℝ) ∈ region P Q p q d := by
  simp [region, u, v, w, z, Antitone, Monotone, hp, hq, add_nonneg hp hq, hd]

private theorem in_span (hp : 1 ≤ p) (hq : 1 ≤ q) (x : Idx P Q → ℝ)
    (hz : x z = 0 ∨ d = 1) (hd : 0 ≤ d) :
    x ∈ Submodule.span ℝ (region P Q p q d) := by
  have hp0 := zero_le_one.trans hp
  have hq0 := zero_le_one.trans hq
  have one_coord (i : Idx P Q) :
      Pi.single i (x i) ∈ Submodule.span ℝ (region P Q p q d) := by
    by_cases h : x i = 0
    · simp [h]
    have heq : Pi.single i (x i) = x i • Pi.single i (1 : ℝ) := by
      rw [← Pi.single_smul', smul_eq_mul, mul_one]
    rw [heq]
    apply Submodule.smul_mem
    rcases i with ((a|b)|(_|_))
    · exact basis_u hp hq0 hd a
    · exact basis_v hp0 hq hd b
    · exact Submodule.subset_span (basis_w hp hq0 hd)
    · exact Submodule.subset_span (basis_z hp0 hq0 (hz.resolve_left h).ge)
  rw [← Finset.univ_sum_single x]
  exact Submodule.sum_mem _ fun i _ => one_coord i

theorem full_rank (P Q : Marked) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Module.finrank ℝ (Submodule.span ℝ (region P Q p q 1)) = Fintype.card (Idx P Q) := by
  have htop : Submodule.span ℝ (region P Q p q 1) = ⊤ :=
    top_unique fun x _ => in_span hp hq x (.inr rfl) zero_le_one
  rw [htop, finrank_top, Module.finrank_pi]

theorem flat_rank (P Q : Marked) :
    Module.finrank ℝ (Submodule.span ℝ (region P Q 1 1 0)) = Fintype.card (Idx P Q) - 1 := by
  let L : (Idx P Q → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj z
  have hker : Submodule.span ℝ (region P Q 1 1 0) = LinearMap.ker L := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro x ⟨_,_,_,_,_,_,_,hx⟩
      exact LinearMap.mem_ker.mpr (le_antisymm hx.2 hx.1)
    · exact fun x hx => in_span le_rfl le_rfl x (.inl (LinearMap.mem_ker.mp hx)) le_rfl
  have hsur : LinearMap.range L = ⊤ :=
    LinearMap.range_eq_top.mpr fun t => ⟨fun _ => t, rfl⟩
  have h := L.finrank_range_add_finrank_ker
  rw [hsur, finrank_top, Module.finrank_self, Module.finrank_pi] at h
  rw [hker]
  omega

theorem unequal_AB (P Q : Marked) (h : 2 ≤ size P) :
    region P Q 2 1 1 ≠ region P Q 1 2 1 := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Rest P) by
    rw [card_rest]
    omega)
  let x : Idx P Q → ℝ := point (fun _ => 2) (fun _ => 0) 2 0
  have hx : x ∈ region P Q 2 1 1 := by
    exact point_mem (by norm_num) zero_le_one (fun _ => ⟨by norm_num, le_rfl⟩)
      (fun _ => ⟨le_rfl, zero_le_one⟩) antitone_const monotone_const ⟨le_rfl, zero_le_one⟩
  intro heq
  rw [heq] at hx
  have hbad : (2 : ℝ) ≤ 1 := (hx.1 i).2
  norm_num at hbad

theorem unequal_flat (P Q : Marked) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    region P Q p q 1 ≠ region P Q 1 1 0 := by
  have hx : Pi.single z (1 : ℝ) ∈ region P Q p q 1 := basis_z hp hq le_rfl
  intro heq
  rw [heq] at hx
  have hz := hx.2.2.2.2.2.2.2.2
  norm_num at hz

end ChanPak.Systems
