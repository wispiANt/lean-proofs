module

public import GeneralPosition.Append

@[expose] public section

open Finset
namespace Cascade.Row
noncomputable section
variable {d : ℕ} {X S A P T : Finset (Point d)} {x : Point d}
    {R : Row X x S} {p : Point d → ℝ}

theorem Change.common (E : R.Change A) (ha : A ⊆ P) (hp : P ⊆ X \ S)
    (ht : T ⊆ S) (c : ℕ)
    (hf : ∀ B ⊆ P, ∀ F : R.Change B,
      F.drop ⊆ T ∧ c ≤ rowRank (F.endpoint : Set (Point d))) :
    let s := rowRank (S : Set (Point d))
    let m := transverse X x
    c*(c+1)*(P.card-s) ≤ min (T.card*(T.card-1)) ((m-s)*(m-s+1)) := by
  classical
  obtain ⟨p,hp',I,hi,hI⟩ := E.many ha hp
  have hex (B) (hb : B ∈ I) :
      ∃ D, ∃ F : R.Change B, D = F.drop ∧ F.Tight p ∧
        D ⊆ T ∧ c+1 ≤ D.card := by
    obtain ⟨hs,F,hF⟩ := hI B hb
    obtain ⟨ht,hr⟩ := hf B hs F
    exact ⟨_,F,rfl,hF,ht,by rw [F.drop_size];omega⟩
  choose! D hD using hex
  have h := pair_charges (R.profile X) T I D (c+1)
    (fun i hi => (hD i hi).choose_spec.2.2.1)
    (fun i hi => (hD i hi).choose_spec.2.2.2)
    (by
      intro i hi
      obtain ⟨F,rwF,_⟩ := hD i hi
      rw [rwF]
      exact fun _ ha _ hb => F.tied ha hb)
    (by
      intro i hi j hj a ha b hb hne ha' hb'
      obtain ⟨F,hf,htf,_⟩ := hD i hi
      obtain ⟨G,hg,htg,_⟩ := hD j hj
      rw [hf] at ha hb
      rw [hg] at ha' hb'
      exact hp'.unique_pair (hI i hi).1 (hI j hj).1 htf htg ha hb hne ha' hb')
  have hv := (excess_mono (R.profile X) ht).trans (Nat.le_sub_of_add_le
    (R.profile_excess R.supp R.sub))
  dsimp only
  rw [show P.card - rowRank (S : Set (Point d)) = I.card by omega,mul_comm c]
  exact h.trans (min_le_min le_rfl (Nat.mul_le_mul hv (Nat.add_le_add_right hv _)))

open Classical in
theorem Prices.old_pins (h : R.Prices P p) (hp : ∀ i ∈ T, R.Pinned P p i)
    (L : Finset (Point d)) (hl : Disjoint L P) (k : ℕ)
    (D : Point d → Finset (Point d))
    (he : ∀ y ∈ L, D y ⊆ T ∧ k ≤ (D y).card ∧
      ∃ q, R.Prices (insert y P) q ∧ (∀ z ∈ P, q z = p z) ∧
      ∃ B ⊆ insert y P, y ∈ B ∧ ∃ F : R.Change B, F.Tight q ∧ D y ⊆ F.drop) :
    k*(k-1)*L.card ≤ min (T.card*(T.card-1))
      (excess (R.profile X) T * (excess (R.profile X) T + 1)) := by
  classical
  apply pair_charges (R.profile X) T L D k (fun y hy => (he y hy).1)
    (fun y hy => (he y hy).2.1)
  · intro y hy i hi j hj
    obtain ⟨_,_,_,_,_,_,_,_,F,_,hf⟩ := he y hy
    exact F.tied (hf hi) (hf hj)
  intro y hy z hz i hi j hj hne hi' hj'
  obtain ⟨hs,_,q,hq,heq,B,hB,hyB,F,hF,hf⟩ := he y hy
  obtain ⟨_,_,q',hq',heq',C,hC,_,G,hG,hg⟩ := he z hz
  have heq := h.separate_pair (subset_insert _ _) (subset_insert _ _) heq heq' hq hq'
    hB hC hF hG (hp i (hs hi)) (hp j (hs hj)) (hf hi) (hf hj) hne (hg hi') (hg hj')
  exact (mem_insert.mp (hC (heq ▸ hyB))).resolve_right (disjoint_left.mp hl hy)

end
end Cascade.Row
