module

public import GeneralPosition.Row

@[expose] public section

open Finset
namespace Cascade.Row
noncomputable section
variable {d : ℕ} {X : Finset (Point d)} {x : Point d} {S A L T : Finset (Point d)}
  (R : Row X x S)

include R in
theorem substitute (ha : A ⊆ X \ S) (hc : Input x S A)
    (y : Point d) (hy : y ∈ X \ S) :
    ∃ b ∈ A, (y ∈ A → b = y) ∧ Input x S (insert y (A.erase b)) := by
  by_cases h : y ∈ A
  · exact ⟨y,h,fun _ => rfl,by rwa [insert_erase h]⟩
  have hu : UniformRow (project x S) (insert y A) :=
    fun D hd => R.uniform D (hd.trans (insert_subset hy ha))
  obtain ⟨B,hB,hyB,hcB⟩ := hu.through (subset_insert _ _) hc y (mem_insert_self ..)
  have hcard : B.card = A.card := hcB.1.trans hc.1.symm
  obtain ⟨b,hb,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show B.card < (insert y A).card by rw [card_insert_of_notMem h,hcard]; omega)
  have hne : b ≠ y := fun he => hn (he.symm ▸ hyB)
  have hba := (mem_insert.mp hb).resolve_left hne
  have he : B = insert y (A.erase b) := by
    apply eq_of_subset_of_card_le
    · intro z hz
      rcases mem_insert.mp (hB hz) with rfl|ha
      · exact mem_insert_self ..
      exact mem_insert_of_mem (mem_erase.mpr ⟨fun he => hn (he ▸ hz),ha⟩)
    rw [card_insert_of_notMem (fun hh => h (mem_erase.mp hh).2),card_erase_of_mem hba,hcard]
    have := card_pos.mpr (show A.Nonempty from ⟨b,hba⟩)
    omega
  exact ⟨b,hba,fun hh => (h hh).elim,he ▸ hcB⟩

theorem group_bound (ha : A ⊆ L) (hl : L ⊆ X \ S) (hc : Input x S A) (ht : T ⊆ S)
    (h : ∀ y ∈ L, ∀ B ⊆ insert y A, Input x S B →
      ∃ E : R.Change B, E.drop ⊆ T ∧ rowRank (S : Set (Point d)) ≤
        rowRank (E.endpoint : Set (Point d))) :
    let s := rowRank (S : Set (Point d))
    let m := transverse X x
    s * L.card ≤ min (T.card * (T.card-1)) ((m-s)*(m-s+1)) := by
  classical
  let s := rowRank (S : Set (Point d))
  let m := transverse X x
  have hsize : A.card = s+1 := hc.1.trans (by rw [R.supp.rank])
  choose! b hb hby hB using fun y (hy : y ∈ L) =>
    R.substitute (ha.trans hl) hc y (hl hy)
  let B := fun y => insert y (A.erase (b y))
  have hsub (y) : B y ⊆ insert y A := insert_subset_insert y (erase_subset _ _)
  have hE : ∀ y ∈ L, ∃ D : Finset (Point d), ∃ E : R.Change (B y),
      D = E.drop ∧ D ⊆ T ∧ s+1 ≤ D.card := by
    intro y hy
    obtain ⟨E,he,hr⟩ := h y hy _ (hsub y) (hB y hy)
    exact ⟨_,E,rfl,he,by rw [E.drop_size];exact Nat.succ_le_succ hr⟩
  choose! D hD using hE
  let N := min (T.card * (T.card-1)) ((m-s)*(m-s+1))
  have hcap (a) (ha' : a ∈ A) :
      (s+1)*s*(L.filter fun y => b y = a).card ≤ N := by
    let I := L.filter fun y => b y = a
    have hI : I ⊆ L := filter_subset _ _
    have hh := pair_charges (R.profile X) T I D (s+1)
      (fun i hi => (hD i (hI hi)).choose_spec.2.1)
      (fun i hi => (hD i (hI hi)).choose_spec.2.2)
      (by
        intro i hi
        obtain ⟨E,he,_⟩ := hD i (hI hi)
        rw [he]
        exact fun _ hx _ hy => E.tied hx hy)
      (by
        intro i hi j hj u hu v hv hne hu' hv'
        obtain ⟨E,he,_⟩ := hD i (hI hi)
        obtain ⟨F,hf,_⟩ := hD j (hI hj)
        rw [he] at hu hv
        rw [hf] at hu' hv'
        have heq : B i = B j := by
          apply E.separate F _ hu hv hu' hv' hne
          have hsub' : B i ∪ B j ⊆ insert i (insert j (A.erase a)) := by
            simp only [B,(mem_filter.mp hi).2,(mem_filter.mp hj).2]
            intro z hz
            simp at hz ⊢; tauto
          apply (card_le_card hsub').trans
          have := card_insert_le i (insert j (A.erase a))
          have hh := card_insert_le j (A.erase a)
          rw [card_erase_of_mem ha',hsize] at hh
          change _ ≤ s+2
          omega
        have hii : i ∈ B j := heq ▸ mem_insert_self ..
        rcases mem_insert.mp hii with h|h
        · exact h
        obtain ⟨hne,ha⟩ := mem_erase.mp h
        exact (hne ((hby i (hI hi) ha).symm.trans
          ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))).elim)
    have hv : excess (R.profile X) T ≤ m-s := by
      apply (excess_mono _ ht).trans
      exact Nat.le_sub_of_add_le (R.profile_excess R.supp R.sub)
    exact hh.trans (min_le_min le_rfl (Nat.mul_le_mul hv (Nat.add_le_add_right hv _)))
  have he : ∑ a ∈ A, (L.filter fun y => b y = a).card = L.card := by
    simpa using sum_fiberwise_of_maps_to (g := b) (t := A) (s := L) hb (fun _ => 1 : Point d → ℕ)
  have hh := sum_le_sum hcap
  rw [← mul_sum,he,sum_const,hsize,smul_eq_mul,mul_assoc] at hh
  exact Nat.le_of_mul_le_mul_left hh (by omega)

end
end Cascade.Row
