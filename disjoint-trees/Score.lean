module
public import Split
public import Witness
public import Average

@[expose] public noncomputable section
namespace Shore
open Set Module exteriorPower
variable {Y X : Type*} {n p q : ℕ}

abbrev Vec (n : ℕ) := Fin (n+1) → ℚ
abbrev Family (Y : Type*) (p : ℕ) := (Fin p → Y) → Prop

def prepend (z : Vec n) (p : ℕ) : ⋀[ℚ]^p (Vec n) →ₗ[ℚ] ⋀[ℚ]^(1+p) (Vec n) :=
  wedge ℚ _ 1 p (ιMulti ℚ 1 fun _ => z)

lemma prepend_basis (b : Basis (Fin (n+1)) ℚ (Vec n)) (i : Fin (n+1)) :
    prepend (b i) p = mark b p i := by
  unfold prepend mark
  rw [basis_apply]
  unfold ιMulti_family
  have h : (⇑b ∘ ⇑(powersetCard.ofFinEmbEquiv.symm (point i))) = fun _ : Fin 1 => b i := by
    funext j
    exact congrArg b (Finset.mem_singleton.mp
      ((point i).val.orderEmbOfFin_mem (point i).property j))
  rw [h]

variable (v : Y → Vec n)

def marked (y : Y) (P : Family Y p) :=
  (space ℚ v P).map (prepend (v y) p)

def score (y : Y) (P : Family Y p) : ℚ := loss n p (finrank ℚ (marked v y P))

lemma score_le_one (y : Y) (P : Family Y p) (h : p ≤ n) : score v y P ≤ 1 := by
  have hp : (0:ℚ) < n.choose p := Nat.cast_pos.mpr (Nat.choose_pos h)
  unfold score loss
  rw [div_le_iff₀ hp,one_mul]
  exact sub_le_self _ (Nat.cast_nonneg _)

lemma score_nonneg (y : Y) (P : Family Y p)
    (b : Basis (Fin (n+1)) ℚ (Vec n)) (i : Fin (n+1)) (e : b i = v y) :
    0 ≤ score v y P := by
  classical
  have hm : prepend (v y) p = mark b p i := e ▸ prepend_basis b i
  unfold score marked loss
  rw [hm,← hit_card]
  apply div_nonneg _ (Nat.cast_nonneg _)
  rw [sub_nonneg,Nat.cast_le,← pool_card (i := i)]
  apply Finset.card_filter_le

lemma score_anti (y : Y) {P Q : Family Y p} (h : ∀ a, P a → Q a) :
    score v y Q ≤ score v y P := by
  let _ : Module.Finite ℚ (⋀[ℚ]^(1+p) (Vec n)) :=
    Module.Finite.of_basis ((Pi.basisFun ℚ (Fin (n+1))).exteriorPower _)
  exact div_le_div_of_nonneg_right (sub_le_sub_left (Nat.cast_le.mpr
    (Submodule.finrank_mono (Submodule.map_mono (space_mono v h)))) _) (Nat.cast_nonneg _)

attribute [local instance] words
variable [DecidableEq X]

theorem score_split (s : List X) (hs : s.Nodup) (x : X) (hx : x ∈ s)
    (y : Y) (b : Basis (Fin (n+1)) ℚ (Vec n)) (i : Fin (n+1)) (e : b i = v y)
    (L : Set X → Family Y p) (R : Set X → Family Y q) (S : Set X → Family Y (p+q))
    (hl : Monotone L) (hr : Monotone R) (hu : Monotone S) (hn : p+q ≤ n)
    (glue : ∀ U V : Set X, Disjoint U V → ∀ a c, L U a → R V c →
      Function.Injective (Fin.append a c) → S (U ∪ V) (Fin.append a c)) :
    (∑ l : OrderWord s, score v y (S (before l.val x))) ≤
      (∑ l : OrderWord s, score v y (L (before l.val x))) +
      ∑ l : OrderWord s, score v y (R (before l.val x)) := by
  have hm (k) : prepend (v y) k = mark b k i := e ▸ prepend_basis b i
  unfold score marked
  rw [hm (p+q), hm p, hm q]
  exact rank_split_orders b i s hs x hx (fun U => space ℚ v (L U)) (fun U => space ℚ v (R U))
    (fun U => space ℚ v (S U)) (fun _ _ h => space_mono _ (hl h))
    (fun _ _ h => space_mono _ (hr h)) (fun _ _ h => space_mono _ (hu h)) hn
    (fun U V h => space_glue _ (glue U V h))

lemma mark_twice (b : Basis (Fin (n+1)) ℚ (Vec n)) (i : Fin (n+1))
    (x : ⋀[ℚ]^p (Vec n)) : mark b (1+p) i (mark b p i x) = 0 := by
  have h := wedge_apply_of_not_disjoint b (I := point i) (J := point i)
    (by simp [point])
  let z := (b.exteriorPower 1 (point i)).val
  have hz : z * z = 0 := congrArg Subtype.val h
  apply Subtype.ext
  change z * (z * x.val) = 0
  rw [← mul_assoc,hz,zero_mul]

lemma attach_span (y : Y) {P : Family Y p} {R : Family Y (1+p)}
    (h : ∀ a, P a → R (Fin.append (fun _ : Fin 1 => y) a)) :
    marked v y P ≤ space ℚ v R := by
  rintro _ ⟨x,hx,rfl⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha,rfl⟩ := hx
    rw [show prepend (v y) p (ιMulti ℚ p (v ∘ a)) = _ from
      append_wedge (F := ℚ) v (fun _ : Fin 1 => y) a]
    exact generator _ (h a ha)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

lemma score_empty_tuple (y : Y) (P : Family Y 0) (h : ∀ a, P a)
    (b : Basis (Fin (n+1)) ℚ (Vec n)) (i : Fin (n+1)) (e : b i = v y) :
    score v y P = 0 := by
  classical
  have hz : ιMulti ℚ 0 (v ∘ (fun _ : Fin 0 => y)) = b.exteriorPower 0
      (⟨∅,rfl⟩ : powersetCard (Fin (n+1)) 0) := by
    rw [basis_apply]
    unfold ιMulti_family
    exact congrArg _ (funext fun j => Fin.elim0 j)
  have hg := generator (F := ℚ) v (h (fun _ : Fin 0 => y))
  rw [hz] at hg
  have r : marked v y P ≠ ⊥ := by
    intro hr
    have hm : prepend (v y) 0 = mark b 0 i := e ▸ prepend_basis b i
    have hx := Submodule.mem_map_of_mem (f := prepend (v y) 0) hg
    change _ ∈ marked v y P at hx
    rw [hr,Submodule.mem_bot,hm] at hx
    obtain ⟨c,hc,eq⟩ := basis_wedge b (I := point i)
      (J := (⟨∅,rfl⟩ : powersetCard (Fin (n+1)) 0)) (by simp)
    unfold mark at hx
    rw [eq] at hx
    exact (smul_ne_zero hc ((b.exteriorPower _).ne_zero _)) hx
  let _ : Module.Finite ℚ (⋀[ℚ]^(1+0) (Vec n)) :=
    Module.Finite.of_basis (b.exteriorPower _)
  have hpos : 1 ≤ finrank ℚ (marked v y P) := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp r)
  have hnon := score_nonneg v y P b i e
  unfold score loss at hnon ⊢
  simp only [Nat.choose_zero_right,Nat.cast_one,div_one] at hnon ⊢
  exact sub_eq_zero.mpr (le_antisymm (by exact_mod_cast hpos) (sub_nonneg.mp hnon))

end Shore
