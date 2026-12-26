module

public import CrossUniform.Shift
public import CrossUniform.Exchange

@[expose] public section

open Finset
namespace CrossUniform
variable {n k t r : ℕ} {i j : Fin n} {A B : Family n} {S X : Point n}

-- Adapted from the author’s weighted-family proof.
theorem swap_reflect (ha : X ∈ shift i j A) (hb : swapPt i j X ∈ shift i j A) : X ∈ A := by
  by_contra hn
  obtain ⟨_,hj,_⟩ := new_mem ha hn
  rw [shift_mem, ite_eq_right (by simp [hj]),swap_swap] at hb
  exact hn hb.2

theorem swap_insert (hi : i ∉ X) (hj : j ∉ X) :
    swapPt i j (insert i X) = insert j X := by
  rw [swapPt,map_insert]
  have ef : swapPt i j X = X := swap_fixed (by simp [hi,hj])
  simp only [Equiv.coe_toEmbedding,Equiv.swap_apply_left]
  exact congrArg (fun s => insert j s) ef

def base (J E F : Point n) := (J \ E) ∪ F

structure Fiber (J K : Point n) (k t r : ℕ) (X : Point n) : Prop where
  parts : ∃ E F, Seed J r E ∧ Seed K (k-t-r) F ∧ X = base J E F

variable {J K E F : Point n}

theorem base_counts (hj : J.card+1 = t+2*r) (hd : Disjoint J K)
    (hr : t+r ≤ k) (ht : 1 ≤ t) (he : Seed J r E) (hf : Seed K (k-t-r) F) :
    (base J E F).card+1 = k ∧ (base J E F ∩ J).card+1 = t+r := by
  have hd' := Disjoint.mono_right hf.1 hd
  have hi : base J E F ∩ J = J \ E := by
    rw [base,union_inter_distrib_right,inter_eq_left.mpr sdiff_subset,
      disjoint_iff_inter_eq_empty.mp hd'.symm,union_empty]
  rw [hi,base,card_union_of_disjoint (Disjoint.mono_left sdiff_subset hd'),
    card_sdiff_of_subset he.1,he.2,hf.2]
  omega

theorem outside_base {x : Fin n} (hx : x ∉ J) (hx' : x ∉ K)
    (hf : Seed K (k-t-r) F) : x ∉ base J E F := by
  intro h
  rcases mem_union.mp h with h | h
  · exact hx (mem_sdiff.mp h).1
  · exact hx' (hf.1 h)

theorem base_choice (hi : i ∉ J) (hi' : i ∉ K) (hj : j ∉ J) (hj' : j ∉ K)
    (hc : J.card+1 = t+2*r) (hd : Disjoint J K) (hr : t+r ≤ k) (ht : 1 ≤ t)
    (hs : shift i j A = model k t r (insert i J))
    (he : Seed J r E) (hf : Seed K (k-t-r) F) :
    insert i (base J E F) ∈ A ∨ insert j (base J E F) ∈ A := by
  have hia : i ∉ base J E F := outside_base hi hi' hf
  have hja : j ∉ base J E F := outside_base hj hj' hf
  obtain ⟨hl,hm⟩ := base_counts hc hd hr ht he hf
  have mem : insert i (base J E F) ∈ shift i j A := by
    rw [hs,model,mem_filter,mem_layer,← insert_inter_distrib,
      card_insert_of_notMem hia,card_insert_of_notMem (by simp [hia])]
    exact ⟨hl,hm.ge⟩
  rwa [shift_mem,ite_eq_left (mem_insert_self _ _),swap_insert hia hja] at mem

theorem base_meet {E' F' : Point n} (hc : J.card+1 = t+2*r)
    (hd : Disjoint J K) (he : Seed J r E) (he' : Seed J r E')
    (hf : Seed K (k-t-r) F) (hf' : Seed K (k-t-r) F')
    (de : Disjoint E E') (df : Disjoint F F') :
    (base J E F ∩ base J E' F').card < t := by
  have hs : base J E F ∩ base J E' F' ⊆ J \ (E ∪ E') := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_inter.mp hx
    rcases mem_union.mp h1 with h1 | h1 <;> rcases mem_union.mp h2 with h2 | h2
    · simp only [mem_sdiff] at h1 h2
      simp [h1,h2]
    · exact (disjoint_left.mp hd (mem_sdiff.mp h1).1 (hf'.1 h2)).elim
    · exact (disjoint_left.mp hd (mem_sdiff.mp h2).1 (hf.1 h1)).elim
    · exact (disjoint_left.mp df h1 h2).elim
  have h := card_le_card hs
  rw [card_sdiff_of_subset (union_subset he.1 he'.1),card_union_of_disjoint de,
    he.2,he'.2] at h
  have hh := card_le_card (union_subset he.1 he'.1)
  rw [card_union_of_disjoint de, he.2, he'.2] at hh
  omega

theorem ambiguous (hc : S.card = t+2*r)
    (ha : X ∈ model k t r S) (hx : swapPt i j X ∉ model k t r S) :
    i ∈ X → j ∉ X → i ∈ S ∧ j ∉ S ∧
      Fiber (S.erase i) ((univ \ S).erase j) k t r (X.erase i) := by
  intro hi hj
  obtain ⟨hk,hl⟩ := mem_filter.mp ha
  rw [mem_layer] at hk
  have hi' : i ∉ X.erase i := by simp
  have hj' : j ∉ X.erase i := by simp [hj]
  have sw : swapPt i j X = insert j (X.erase i) := by
    simpa only [insert_erase hi] using swap_insert hi' hj'
  have hh : ((insert j (X.erase i)) ∩ S).card < t+r := by
    by_contra! h
    exact hx (mem_filter.mpr ⟨mem_layer.mpr (by rw [swap_card,hk]),by rwa [sw]⟩)
  have lo : (X.erase i ∩ S).card < t+r :=
    lt_of_le_of_lt (card_le_card (inter_subset_inter (subset_insert _ _) Subset.rfl)) hh
  have ins : i ∈ S := by
    by_contra h
    have eq : X.erase i ∩ S = X ∩ S := by
      ext x; by_cases e : x = i <;> simp [e,h]
    rw [eq] at lo
    exact lo.not_ge hl
  have eq : X.erase i ∩ S = (X ∩ S).erase i := by ext; simp
  have eqc := card_erase_of_mem (mem_inter.mpr ⟨hi,ins⟩)
  have he : (X.erase i ∩ S).card+1 = t+r := by
    rw [eq] at lo ⊢
    have hp := card_pos.mpr (show (X ∩ S).Nonempty from ⟨_,mem_inter.mpr ⟨hi,ins⟩⟩)
    omega
  have outs : j ∉ S := by
    intro h
    have eq' : insert j (X.erase i) ∩ S = insert j (X.erase i ∩ S) := by
      ext x; by_cases e : x = j <;> simp [e,h]
    rw [eq',card_insert_of_notMem (by simp [hj])] at hh
    omega
  refine ⟨ins,outs,⟨S.erase i \ X.erase i, X.erase i \ S, ⟨sdiff_subset,?_⟩, ⟨?_,?_⟩,?_⟩⟩
  · have h : X.erase i ∩ S.erase i = X.erase i ∩ S := by
      ext x; by_cases e : x = i <;> simp [e]
    rw [card_sdiff,h,card_erase_of_mem ins]
    omega
  · intro x h
    obtain ⟨hx,hs⟩ := mem_sdiff.mp h
    exact mem_erase.mpr ⟨fun e => hj' (e ▸ hx),mem_sdiff.mpr ⟨mem_univ _,hs⟩⟩
  · rw [card_sdiff,inter_comm S,card_erase_of_mem hi]
    omega
  · ext x
    simp [base]
    grind

theorem same_choice (hi : i ∉ J) (hi' : i ∉ K) (hj : j ∉ J) (hj' : j ∉ K)
    (hij : i ≠ j) (hc : J.card+1 = t+2*r) (hd : Disjoint J K)
    (hr : t+r ≤ k) (ht : 1 ≤ t)
    (hs : shift i j A = model k t r (insert i J))
    (hs' : shift i j B = model k t r (insert i J)) (cross : Cross t A B)
    (hJ : r = 0 ∨ 2*r < J.card) (hK : k-t-r = 0 ∨ 2*(k-t-r) < K.card) :
    ∃ u, (u = i ∨ u = j) ∧ ∀ X, Fiber J K k t r X → insert u X ∈ A ∧ insert u X ∈ B := by
  obtain ⟨v,hv⟩ := choices_constant
    (fun E F => insert i (base J E F) ∈ A) (fun E F => insert i (base J E F) ∈ B)
    hJ hK (by
      intro E F G H he hf hg hh de df
      have hlt := base_meet hc hd he hg hf hh de df
      have ia : i ∉ base J E F := outside_base hi hi' hf
      have ja : j ∉ base J E F := outside_base hj hj' hf
      have ib : i ∉ base J G H := outside_base hi hi' hh
      have jb : j ∉ base J G H := outside_base hj hj' hh
      apply propext
      constructor
      · intro h
        by_contra hn
        have hb := (base_choice hi hi' hj hj' hc hd hr ht hs' hg hh).resolve_left hn
        have := cross _ h _ hb
        rw [insert_inter_of_notMem (by simp [hij,ib]),inter_insert_of_notMem ja] at this
        exact hlt.not_ge this
      · intro h
        by_contra hn
        have ha := (base_choice hi hi' hj hj' hc hd hr ht hs he hf).resolve_left hn
        have := cross _ ha _ h
        rw [insert_inter_of_notMem (by simp [hij.symm,jb]),inter_insert_of_notMem ia] at this
        exact hlt.not_ge this)
  by_cases h : v
  · refine ⟨i,Or.inl rfl,?_⟩
    rintro _ ⟨E,F,he,hf,rfl⟩
    obtain ⟨a,b⟩ := hv E F he hf
    exact ⟨a.mpr h,b.mpr h⟩
  · refine ⟨j,Or.inr rfl,?_⟩
    rintro _ ⟨E,F,he,hf,rfl⟩
    obtain ⟨a,b⟩ := hv E F he hf
    exact ⟨(base_choice hi hi' hj hj' hc hd hr ht hs he hf).resolve_left (h ∘ a.mp),
      (base_choice hi hi' hj hj' hc hd hr ht hs' he hf).resolve_left (h ∘ b.mp)⟩

theorem restore (hc : S.card = t+2*r) (hs : shift i j A = model k t r S)
    {u : Fin n} (hu : u = i ∨ u = j)
    (choice : ∀ X, Fiber (S.erase i) ((univ \ S).erase j) k t r X → insert u X ∈ A) :
    A = model k t r (swapPt i u S) := by
  have eq : (model k t r S).image (swapPt i u) = model k t r (swapPt i u S) := by
    ext Y
    rw [mem_image]
    constructor
    · rintro ⟨X,hx,rfl⟩
      simpa only [model,mem_filter,mem_layer,swap_card,swap_inter] using hx
    · intro h
      refine ⟨swapPt i u Y,?_,swap_swap⟩
      rw [model,mem_filter,mem_layer,swap_card,← swap_inter i u (swapPt i u Y) S,swap_swap]
      exact ⟨mem_layer.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  rw [← eq]
  symm
  apply eq_of_subset_of_card_le
  · intro Y hy
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
    have hm : X ∈ shift i j A := by rwa [hs]
    by_cases h : swapPt i j X ∈ model k t r S
    · have hm' : swapPt i j X ∈ shift i j A := by rwa [hs]
      rcases hu with rfl | rfl
      · rw [swap_fixed (by rfl)]
        exact swap_reflect hm hm'
      · exact swap_reflect hm' (by rwa [swap_swap])
    have hi : i ∈ X := by
      by_contra hn
      rw [shift_mem,ite_eq_right hn] at hm
      apply h
      rw [← hs,shift_mem,swap_swap]
      split
      · exact Or.inl hm.2
      · exact ⟨hm.2,hm.1⟩
    have hj : j ∉ X := by
      intro he
      rw [swap_fixed (by simp [hi,he])] at h
      exact h hx
    have hch := choice _ (ambiguous hc hx h hi hj).2.2
    rcases hu with rfl | rfl
    · rw [swap_fixed (by rfl)]
      rwa [insert_erase hi] at hch
    · have hh := swap_insert (show i ∉ X.erase i by simp) (show u ∉ X.erase i by simp [hj])
      rw [insert_erase hi] at hh
      rwa [hh]
  · rw [card_image_of_injective _ (Function.LeftInverse.injective
      (show Function.LeftInverse (swapPt i u) (swapPt i u) from fun _ => swap_swap)),
      ← hs,shift_card]

theorem reverse_shift (ht : 1 ≤ t) (htk : t ≤ k) (hn : 2*k < n+t)
    (hx : ¬(t = 1 ∧ n = 2*k)) (ho : optimal n k t r) (hc : S.card = t+2*r)
    (hij : i < j) (hs : shift i j A = model k t r S)
    (hs' : shift i j B = model k t r S) (cross : Cross t A B) :
    ∃ T : Point n, T.card = t+2*r ∧ A = model k t r T ∧ B = model k t r T := by
  by_cases h : i ∈ S ∧ j ∉ S
  · obtain ⟨hi,hj⟩ := h
    let J := S.erase i
    let K := (univ \ S).erase j
    have ji : i ∉ J := by simp [J]
    have jj : j ∉ J := by simp [J,hj]
    have ki : i ∉ K := by simp [K,hi]
    have kj : j ∉ K := by simp [K]
    have jc : J.card+1 = t+2*r := by unfold J; rw [card_erase_of_mem hi]; omega
    have kc : K.card+1+t+2*r = n := by
      have hj' : j ∈ univ \ S := by simp [hj]
      have hh := card_pos.mpr (show (univ \ S).Nonempty from ⟨j,hj'⟩)
      unfold K
      rw [card_erase_of_mem hj',card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin]
      rw [card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin] at hh
      omega
    have hd : Disjoint J K := by
      refine disjoint_left.mpr (fun x hx hy => ?_)
      exact (mem_sdiff.mp (mem_erase.mp hy).2).2 (mem_erase.mp hx).2
    obtain ⟨hr,h1,h2⟩ := ho
    have hJ : r = 0 ∨ 2*r < J.card := by
      by_cases e : t = 1
      · subst t
        have hp : 0 < 1+(n+1-2*k)-2 := by omega
        left
        by_contra hn
        have hm := Nat.mul_pos (Nat.pos_of_ne_zero hn) hp
        simp only [Nat.sub_self,Nat.zero_mul] at h1
        omega
      · omega
    have hK : k-t-r = 0 ∨ 2*(k-t-r) < K.card := by
      by_cases e : n+t-2*k = 1
      · rw [e,show t+1-2 = t-1 by omega,mul_comm (r+1)] at h2
        have hh := Nat.le_of_mul_le_mul_left h2 (show 0 < t-1 by omega)
        omega
      · omega
    have eq : insert i J = S := insert_erase hi
    obtain ⟨u,hu,hch⟩ := same_choice ji ki jj kj hij.ne jc hd (by omega) ht
      (by rwa [eq] : shift i j A = model k t r (insert i J))
      (by rwa [eq] : shift i j B = model k t r (insert i J)) cross hJ hK
    exact ⟨_,by rw [swap_card,hc],restore hc hs hu (fun X h => (hch X h).1),
      restore hc hs' hu (fun X h => (hch X h).2)⟩
  · have fixed (D : Family n) (he : shift i j D = model k t r S) : D = model k t r S := by
      symm
      apply eq_of_subset_of_card_le _ (by rw [← he,shift_card])
      intro X hX
      by_contra hn
      have hm : X ∈ shift i j D := by rwa [he]
      obtain ⟨hi,hj,_⟩ := new_mem hm hn
      have hh : swapPt i j X ∉ model k t r S :=
        fun h' => hn (swap_reflect hm (by rwa [he]))
      obtain ⟨hi',hj',_⟩ := ambiguous hc hX hh hi hj
      exact h ⟨hi',hj'⟩
    exact ⟨S,hc,fixed A hs,fixed B hs'⟩

end CrossUniform
