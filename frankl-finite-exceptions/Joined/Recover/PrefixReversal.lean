module

public import Mathlib.Data.Fin.Rev
public import Joined.Recover.RankSplit

@[expose] public section

open Finset

namespace Window.Recover

/-- Reverse a local population, preserving the uniform slice law. -/
def reverseLocal {n : ℕ} (A : Row n) : Row n :=
  A.map (Fin.revPerm : Equiv.Perm (Fin n)).toEmbedding

theorem reverse_local_prefix {n : ℕ} (A : Row n) {v : ℕ} (hv : v ≤ n) :
    prefixCount v (reverseLocal A) + prefixCount (n-v) A = A.card := by
  classical
  have hseg : ((initialSegment n (n-v))ᶜ : Row n).map (Fin.revPerm : Equiv.Perm (Fin n)).toEmbedding =
      initialSegment n v := by
    ext x
    simp only [mem_map,mem_compl,mem_initialSegment]
    constructor
    · rintro ⟨y,hy,rfl⟩
      change y.rev.val < v
      rw [Fin.val_rev]
      have := y.isLt
      omega
    · intro hx
      refine ⟨x.rev,?_,Fin.rev_rev x⟩
      rw [Fin.val_rev]
      have := x.isLt
      omega
  have he : A ∩ (initialSegment n (n-v))ᶜ = A \ initialSegment n (n-v) := by
    ext x
    simp
  unfold prefixCount reverseLocal
  rw [← hseg, ← map_inter, card_map, he, card_sdiff_add_card_inter]

theorem reverse_local_centered {n k : ℕ} (hn : 0 < n) {A : Row n} (hA : A.card=k)
    {v : ℕ} (hv : v ≤ n) :
    centeredCount k v (reverseLocal A) = -centeredCount k (n-v) A := by
  have h := reverse_local_prefix A hv
  rw [hA] at h
  have he : (prefixCount v (reverseLocal A) : ℝ)+prefixCount (n-v) A=k := by exact_mod_cast h
  have hnp : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold centeredCount
  rw [Nat.cast_sub hv]
  field_simp [hnp]
  nlinarith only [congrArg (fun x : ℝ => x * n) he]

theorem reverse_local_density {n k : ℕ} (P : Row n → Prop) [DecidablePred P] :
    density (slice n k) (fun A => P (reverseLocal A)) = density (slice n k) P := by
  classical
  have hinv (A : Row n) : reverseLocal (reverseLocal A) = A := by
    unfold reverseLocal
    rw [map_map]
    have he : (Fin.revPerm : Equiv.Perm (Fin n)).toEmbedding.trans
        (Fin.revPerm : Equiv.Perm (Fin n)).toEmbedding = Function.Embedding.refl _ := by
      ext x
      exact congrArg Fin.val (Fin.rev_rev x)
    rw [he,map_refl]
  have hcard (A : Row n) : (reverseLocal A).card = A.card := card_map _
  unfold density
  congr 2
  apply card_bij (fun A _ => reverseLocal A)
  · intro A hA
    obtain ⟨hA,hP⟩ := mem_filter.mp hA
    exact mem_filter.mpr ⟨mem_slice.mpr ((hcard A).trans (mem_slice.mp hA)),hP⟩
  · intro A _ B _ h
    rw [← hinv A,← hinv B,h]
  · intro A hA
    obtain ⟨hA,hP⟩ := mem_filter.mp hA
    exact ⟨reverseLocal A,mem_filter.mpr
      ⟨mem_slice.mpr ((hcard A).trans (mem_slice.mp hA)),by rwa [hinv A]⟩,hinv A⟩

end Window.Recover
