module
public import JDefs
@[expose] public section
namespace Joint
open KS KSRandom Finset KSAttachment Pin Par
noncomputable section
open scoped Classical
variable {n : ℕ} {s : Board n} {p : ℝ}

private def triples (T : Finset (Fin n)) :=
  (T ×ˢ T ×ˢ T).filter fun e => e.1 < e.2.1 ∧ e.2.1 < e.2.2

private theorem triple_mem {y z w : Fin n} {T : Finset (Fin n)} :
    (y,z,w) ∈ triples T ↔ y ∈ T ∧ z ∈ T ∧ w ∈ T ∧ y < z ∧ z < w := by
  simp [triples,and_assoc]

private theorem triple_count (T : Finset (Fin n)) :
    ((triples T).card:ℝ) = T.card*((T.card:ℝ)-1)*(T.card-2)/6 := by
  induction T using Finset.induction_on_min with
  | empty => simp [triples]
  | insert a T l ih =>
    let P := (T ×ˢ T).filter (fun e => e.1 < e.2)
    have nm : a ∉ T := fun h => (l a h).false
    have eq : triples (insert a T) = triples T ∪ ({a} ×ˢ P) := by
      ext ⟨y,z,w⟩
      rw [triple_mem,mem_union,triple_mem]
      simp only [P,mem_product,mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨h1,h2,h3,b,c⟩
        have d : z ∈ T := h2.resolve_left (fun e => by
          subst z
          rcases h1 with rfl|h
          · exact b.false
          · exact (l y h).not_ge b.le)
        have e : w ∈ T := h3.resolve_left (fun e => by
          subst w; exact (l z d).not_ge c.le)
        rcases h1 with rfl|h
        · exact .inr ⟨rfl,⟨d,e⟩,c⟩
        · exact .inl ⟨h,d,e,b,c⟩
      · rintro (⟨h,d,e,b,c⟩|⟨rfl,⟨d,e⟩,c⟩)
        · exact ⟨.inr h,.inr d,.inr e,b,c⟩
        · exact ⟨.inl rfl,.inr d,.inr e,l z d,c⟩
    have dj : Disjoint (triples T) ({a} ×ˢ P) := by
      rw [disjoint_left]
      rintro ⟨y,z,w⟩ hy hz
      have eq : y = a := mem_singleton.mp (mem_product.mp hz).1
      exact nm (eq ▸ (triple_mem.mp hy).1)
    rw [eq,card_union_of_disjoint dj,card_product,card_singleton,one_mul,card_insert_of_notMem nm,
      Nat.cast_add,Nat.cast_add,Nat.cast_one,ih]
    unfold P
    rw [card_product_filter_lt,Nat.cast_choose_two]
    ring

theorem count_choices (s : Board n) (T : Finset (Fin n)) :
    ((choices s T).card:ℝ) =
    (isoV (U.net s)).card * (T.card*((T.card:ℝ)-1)*(T.card-2)/6) := by
  rw [choices,card_product,Nat.cast_mul]
  exact congrArg ((isoV (U.net s)).card * · : ℝ → ℝ) (triple_count T)

def bin3 (u : ℝ) := u*(u-1)*(u-2)/6

theorem bin3_nonneg (T : Finset (Fin n)) : 0 ≤ bin3 T.card := by
  unfold bin3
  rw [← triple_count]
  positivity

theorem bin3_diff (hn : 1 ≤ (n:ℝ)) {u t : ℝ} (ht : 0 ≤ t) (hle : t ≤ u) (hu : u ≤ n) :
    bin3 u - bin3 t ≤ (u - t) * (n:ℝ)^2 := by
  have hz : 0 ≤ (n:ℝ) := by linarith
  have up := ht.trans hle
  have tn := hle.trans hu
  rw [show bin3 u - bin3 t = (u-t)*((u^2+u*t+t^2-3*(u+t)+2)/6) by unfold bin3; ring]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hle)
  nlinarith [mul_le_mul hu tn ht hz]

theorem bin3_le (T : Finset (Fin n)) (hn : 1 ≤ (n:ℝ)) : bin3 T.card ≤ (n:ℝ)^3 := by
  have h := bin3_diff hn (le_refl 0) (Nat.cast_nonneg _) (order_bound T)
  rw [show bin3 0 = 0 by simp [bin3],sub_zero,sub_zero] at h
  exact h.trans ((mul_le_mul_of_nonneg_right (order_bound T) (sq_nonneg _)).trans
    (le_of_eq (by ring)))

theorem bin3_step {u : ℝ} (hu : 1 ≤ u) (ub : u ≤ n) :
    bin3 u ≤ bin3 (u+1) ∧ bin3 (u+1) - bin3 u ≤ (n:ℝ)^2 := by
  have eq : bin3 (u+1) - bin3 u = u*(u-1)/2 := by unfold bin3; ring
  rw [← sub_nonneg,eq]
  constructor
  · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  nlinarith
