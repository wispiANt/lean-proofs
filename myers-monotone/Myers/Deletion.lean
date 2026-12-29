module

public import Myers.Families
public import Myers.Failure
public import Myers.Two

@[expose] public section

namespace Myers.Three
open Finset
variable {n : ℕ} (π : Equiv.Perm (Fin n))

def First : Prop := monoCount π 4 < F 3 n ∧
  ∀ (m : ℕ), m < n → ∀ σ : Equiv.Perm (Fin m), F 3 m ≤ monoCount σ 4

theorem First.deletion (hf : First π) (v : Fin n) :
    F 3 (n-1) ≤ mono π 3 (univ.erase v) := by
  obtain ⟨σ,h⟩ := exists_mono_perm π (univ.erase v)
  rw [h, mono_eq σ 3 (by decide)]
  have hc : #(univ.erase v) = n-1 := by simp
  exact (congrArg (F 3) hc.symm).le.trans (hf.2 _ (by have := v.isLt; omega) σ)

theorem First.nonzero (hf : First π) (hn : 4 < n) : n%3 ≠ 0 := by
  intro he
  have h := sum_le_sum (s := univ) (fun v _ => hf.deletion π v)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mono, sum_add_distrib,
    delete_sum (Red π) (fun _ _ h => h.1), delete_sum (Blue π) (fun _ _ h => h.1)] at h
  rw [← mul_add] at h
  have hlt := hf.1
  rw [← mono_eq π 3 (by decide), mono] at hlt
  have hbad := h.trans_lt (Nat.mul_lt_mul_of_pos_left hlt (by omega))
  let q := (n-1)/3
  have e1 : n = 3*(q+1) := by unfold q; omega
  have e2 : n/3 = q+1 := by omega
  have e3 : (n-1)%3 = 2 := by omega
  have h4 := Nat.add_one_mul_choose_eq q 3
  simp only [F, he, e2, e3, zero_mul, add_zero, Nat.sub_zero, Nat.reduceSub, one_mul] at hbad
  rw [Nat.sub_mul] at hbad
  have hb := Nat.add_lt_of_lt_sub hbad
  rw [e1, show (3*(q+1)-1)/3 = q by omega] at hb
  change 3*(q+1)*(q.choose 4+2*(q+1).choose 4) + 4*(3*(q+1).choose 4) <
    3*(q+1)*(3*(q+1).choose 4) at hb
  rw [show (q+1).choose 4 = q.choose 3 + q.choose 4 by exact Nat.choose_succ_succ' q 3] at hb h4
  linarith

theorem step (hn : 0 < n) (hr : n%3 ≠ 0) :
    F 3 n = F 3 (n-1) + (n/3).choose 3 := by
  have e := F_contact 3 n (by decide)
  have e' := F_contact 3 (n-1) (by decide)
  rw [show (n-1)/3 = n/3 by omega] at e'
  rw [show n * (n/3).choose 3 = (n-1+1) * (n/3).choose 3 by rw [Nat.sub_add_cancel hn],
    add_mul, one_mul] at e
  omega

def through (v : Fin n) := #{s ∈ fam (Red π) 3 | v ∈ s} + #{s ∈ fam (Blue π) 3 | v ∈ s}

theorem First.incidence (hf : First π) (hn : 4 < n) (v : Fin n) :
    through π v < (n/3).choose 3 := by
  have hd := hf.deletion π v
  have h := hf.1
  rw [step (by omega) (hf.nonzero π hn), ← mono_eq π 3 (by decide), mono,
    tot_card (Red π) (fun _ _ h => h.1), tot_card (Blue π) (fun _ _ h => h.1)] at h
  change #(fam (Red π) 3) + #(fam (Blue π) 3) < _ at h
  rw [mono, tot_on (Red π) (fun _ _ h => h.1), tot_on (Blue π) (fun _ _ h => h.1)] at hd
  simp only [subset_iff, mem_erase, mem_univ, and_true] at hd
  have eq (s : Finset (Fin n)) : (∀ x ∈ s, x ≠ v) ↔ v ∉ s := by simp
  simp only [eq] at hd
  unfold through
  have ra := card_filter_add_card_filter_not (s := fam (Red π) 3) (fun s => v ∈ s)
  have rb := card_filter_add_card_filter_not (s := fam (Blue π) 3) (fun s => v ∈ s)
  omega

theorem First.width (hf : First π) (hn : 4 < n) (W : Finset (Fin n))
    (hw : ∀ x ∈ W, ∀ y ∈ W, ¬ Blue π x y) : #W ≤ n/3 := by
  by_contra! h
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #W by omega)
  apply (hf.incidence π hn v).not_ge
  apply le_trans (Nat.choose_le_choose 3 (show n/3 ≤ #(W.erase v) by
    rw [card_erase_of_mem hv]; omega))
  rw [← card_powersetCard]
  refine le_trans ?_ (Nat.le_add_right _ _)
  apply card_le_card_of_injOn (fun s => insert v s)
  · intro s hs
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hs
    have hvs : v ∉ s := fun h => (mem_erase.mp (hsub h)).1 rfl
    have ht : insert v s ⊆ W := insert_subset hv (hsub.trans (erase_subset _ _))
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _, by rw [card_insert_of_notMem hvs, hc]⟩, ?_⟩, mem_insert_self _ _⟩
    intro x hx y hy hxy
    have := hw x (ht hx) y (ht hy)
    have := π.injective.ne hxy.ne
    unfold Red Blue at *
    grind
  · intro s hs t ht he
    have ha : v ∉ s := fun h => (mem_erase.mp ((mem_powersetCard.mp hs).1 h)).1 rfl
    have hb : v ∉ t := fun h => (mem_erase.mp ((mem_powersetCard.mp ht).1 h)).1 rfl
    simpa [ha,hb] using congrArg (fun z : Finset (Fin n) => z.erase v) he
end Myers.Three
