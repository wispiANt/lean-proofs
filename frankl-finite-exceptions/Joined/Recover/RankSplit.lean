module

public import Mathlib.Data.Fin.Embedding
public import Joined.Recover.PrefixDrift
public import Joined.Window.Ranks

@[expose] public section

open Finset

namespace Window.Recover

/-- The two order-preserving embeddings at a cut. -/
def suffixEmbedding {m n : ℕ} (hm : m ≤ n) : Fin (n-m) ↪ Fin n where
  toFun i := ⟨m+i.val, by have := i.isLt; omega⟩
  inj' := by
    intro i j h
    have he := congrArg Fin.val h
    apply Fin.ext
    change m+i.val=m+j.val at he
    omega

theorem map_left_univ {m n : ℕ} (hm : m ≤ n) :
    univ.map (Fin.castLEEmb hm) = initialSegment n m := by
  ext x
  simp only [mem_map,mem_univ,true_and,mem_initialSegment]
  constructor
  · rintro ⟨y,rfl⟩
    exact y.isLt
  · intro h
    exact ⟨⟨x.val,h⟩,Fin.ext rfl⟩

theorem map_right_univ {m n : ℕ} (hm : m ≤ n) :
    univ.map (suffixEmbedding hm) = (initialSegment n m)ᶜ := by
  ext x
  simp only [mem_map,mem_univ,true_and,mem_compl,mem_initialSegment,not_lt]
  constructor
  · rintro ⟨y,rfl⟩
    change m ≤ m+y.val
    omega
  · intro h
    have he : x.val-m<n-m := by have := x.isLt; omega
    exact ⟨⟨x.val-m,he⟩,Fin.ext (by change m+(x.val-m)=x.val; omega)⟩

/-- Assemble a rank row from the two separate finite populations. -/
def splitRow {n m : ℕ} (hm : m ≤ n) (A : Row m) (B : Row (n-m)) : Row n :=
  A.map (Fin.castLEEmb hm) ∪ B.map (suffixEmbedding hm)

private theorem left_prefix_map {n m : ℕ} (hm : m ≤ n) (A : Row m) (v : ℕ) :
    A.map (Fin.castLEEmb hm) ∩ initialSegment n v =
      (A ∩ initialSegment m v).map (Fin.castLEEmb hm) := by
  ext x
  simp only [mem_inter,mem_map,mem_initialSegment]
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,hy'⟩
    exact ⟨y,⟨hy,hy'⟩,rfl⟩
  · rintro ⟨y,⟨hy,hy'⟩,rfl⟩
    exact ⟨⟨y,hy,rfl⟩,hy'⟩

private theorem right_prefix_map {n m : ℕ} (hm : m ≤ n) (B : Row (n-m)) (v : ℕ) (hmv : m ≤ v) :
    B.map (suffixEmbedding hm) ∩ initialSegment n v =
      (B ∩ initialSegment (n-m) (v-m)).map (suffixEmbedding hm) := by
  ext x
  simp only [mem_inter,mem_map,mem_initialSegment]
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,hy'⟩
    change m+y.val < v at hy'
    exact ⟨y,⟨hy,by omega⟩,rfl⟩
  · rintro ⟨y,⟨hy,hy'⟩,rfl⟩
    refine ⟨⟨y,hy,rfl⟩,?_⟩
    change m+y.val < v
    omega

theorem split_prefix_left {n m : ℕ} (hm : m ≤ n) (A : Row m) (B : Row (n-m)) {v : ℕ}
    (hv : v ≤ m) :
    prefixCount v (splitRow hm A B) = prefixCount v A := by
  have hB : B.map (suffixEmbedding hm) ∩ initialSegment n v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨⟨y,_,rfl⟩,hxv⟩ := mem_inter.mp hx |>.imp_left mem_map.mp
    have hh := mem_initialSegment.mp hxv
    change m+y.val < v at hh
    omega
  unfold prefixCount splitRow
  rw [union_inter_distrib_right,hB,union_empty,left_prefix_map,card_map]

theorem split_prefix_right {n m : ℕ} (hm : m ≤ n) (A : Row m) (B : Row (n-m)) {v : ℕ}
    (hv : m ≤ v) :
    prefixCount v (splitRow hm A B) = A.card + prefixCount (v-m) B := by
  have hA : A.map (Fin.castLEEmb hm) ⊆ initialSegment n v := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact mem_initialSegment.mpr (y.isLt.trans_le hv)
  have hAB : Disjoint (A.map (Fin.castLEEmb hm)) (B.map (suffixEmbedding hm)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,_,hu⟩ := mem_map.mp hx
    obtain ⟨v,_,hv⟩ := mem_map.mp hy
    have h₁ := congrArg Fin.val hu
    have h₂ := congrArg Fin.val hv
    change u.val=x.val at h₁
    change m+v.val=x.val at h₂
    have := u.isLt
    omega
  unfold prefixCount splitRow
  rw [union_inter_distrib_right,inter_eq_left.mpr hA,
    card_union_of_disjoint (hAB.mono_right inter_subset_left),right_prefix_map hm B v hv,
    card_map,card_map]

theorem prefixCount_full {n : ℕ} (A : Row n) : prefixCount n A = A.card := by
  unfold prefixCount
  have h : initialSegment n n = univ := by
    ext x
    simp only [mem_initialSegment,mem_univ,iff_true]
    exact x.isLt
  rw [h,inter_univ]

/-- Uniform rank sums in the labels local to each of the two sides. -/
theorem rank_local_sum {a : Parameters} (b : Split a) (hm : b.m ≤ a.n) (k l : ℕ) (hd : k+l=a.d)
    {M : Type*} [AddCommMonoid M] (f : Row a.n → M) :
    ∑ X ∈ b.rank ((k : ℤ)-b.K), f X =
      ∑ A ∈ slice b.m k, ∑ B ∈ slice b.N l, f (splitRow hm A B) := by
  rw [sum_rank b k l hd, sum_product]
  unfold Split.N
  rw [← map_right_univ hm,← map_left_univ hm,powersetCard_map,powersetCard_map,sum_map]
  simp_rw [sum_map]
  rfl

end Window.Recover
