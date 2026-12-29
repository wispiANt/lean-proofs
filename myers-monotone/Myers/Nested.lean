module

public import Myers.Initial

@[expose] public section

open Finset
namespace Myers.Three
variable {n : ℕ} (π : Equiv.Perm (Fin n))
variable (U : ℕ → Finset (Fin n)) (q : ℕ)

def depth (v : Fin n) := (range q).filter (fun m => v ∈ U m)
def key (v : Fin n) := toLex (OrderDual.toDual #(depth U q v), v)
def prior (u v : Fin n) :=
  (Blue π u v ∨ Blue π v u) ∧ key U q u < key U q v

instance : DecidableRel (prior π U q) := fun u v => by unfold prior; infer_instance

theorem prior_acyclic : Acyclic (prior π U q) := by
  intro W hw
  obtain ⟨u,hu,h⟩ := exists_min_image W (key U q) hw
  exact ⟨u,hu,fun v hv he => (h v hv).not_gt he.2⟩

theorem prior_earlier (h : Antitone U) {m : ℕ} (hm : m < q) {v u : Fin n}
    (hv : v ∈ U m) (he : prior π U q u v) : u ∈ U m := by
  by_contra hu
  have ht : depth U q u ⊂ depth U q v := by
    refine (ssubset_iff_of_subset ?_).mpr ?_
    · intro l hl
      obtain ⟨hl,hul⟩ := mem_filter.mp hl
      have hlt : l < m := lt_of_not_ge (fun hh => hu (h hh hul))
      exact mem_filter.mpr ⟨hl,h hlt.le hv⟩
    exact ⟨m,mem_filter.mpr ⟨mem_range.mpr hm,hv⟩,fun h => hu (mem_filter.mp h).2⟩
  exact he.2.not_gt (Prod.Lex.left _ _ (card_lt_card ht))

theorem prior_or (u v : Fin n) :
    prior π U q u v ∨ prior π U q v u ↔ Blue π u v ∨ Blue π v u := by
  unfold prior
  by_cases h : u = v
  · subst v; simp [Blue]
  have hne : key U q u ≠ key U q v := fun hh =>
    h (congrArg (fun p => (ofLex p).2) hh)
  rcases lt_or_gt_of_ne hne with hl|hl <;> simp [hl,hl.asymm,or_comm]

theorem prior_free (Y : Finset (Fin n)) :
    free (prior π U q) 4 Y = free (Blue π) 4 Y := by
  ext s
  simp only [free,mem_filter]
  have := prior_or π U q
  grind

private theorem double (r : Fin n → Fin n → Prop) [DecidableRel r] (W : Finset (Fin n)) :
    2*(∑ v ∈ W, deg r W v) =
      ∑ v ∈ W, ∑ u ∈ W, ((if r u v then 1 else 0) + (if r v u then 1 else 0)) := by
  simp only [deg, card_filter, two_mul, sum_add_distrib]
  congr 1
  exact sum_comm

theorem count_prior (W : Finset (Fin n)) :
    ∑ v ∈ W, deg (prior π U q) W v = ∑ v ∈ W, deg (Blue π) W v := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [double, double]
  refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
  have := prior_or π U q u v
  unfold prior Blue at *
  split_ifs <;> grind

theorem prefix_deg (Y : Finset (Fin n)) (h : Antitone U) (hm : ∀ i, U i ⊆ Y)
    {m : ℕ} (hlt : m < q) :
    ∑ v ∈ U m, deg (prior π U q) Y v = ∑ v ∈ U m, deg (Blue π) (U m) v := by
  rw [← count_prior π U q]
  refine sum_congr rfl fun v hv => congrArg Finset.card ?_
  ext u
  simp only [mem_filter]
  exact ⟨fun hh => ⟨prior_earlier π U q h hlt hv hh.2, hh.2⟩,
    fun hh => ⟨hm m hh.1, hh.2⟩⟩
end Myers.Three
