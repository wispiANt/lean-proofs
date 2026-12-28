module

-- Adapted from erdos-frankl-cross EF.Prefix (Apache-2.0). Local dependency.
public import FixedProof.Many.Union

@[expose] public section

/-! Greedy suffix argument generalized from ThreeWise.Prefix and
ThreeWise.Reflection. The proof only needs right shifts. -/
open Finset
namespace MEF
variable {r n u : ℕ} {X : Fin r → PointSet n}
def Right (G : Family n) : Prop :=
  ∀ A ∈ G, ∀ i ∈ A, ∀ j : Fin n, i < j → j ∉ A → insert j (A.erase i) ∈ G

def suffix (n h : ℕ) : Finset (Fin n) := univ.filter fun i => n ≤ i.val + h

@[simp] theorem mem_suffix {h : ℕ} {i : Fin n} : i ∈ suffix n h ↔ n ≤ i.val + h := by
  simp [suffix]

theorem suffix_mono {i h : ℕ} (le : i ≤ h) : suffix n i ⊆ suffix n h := by
  intro x hx
  rw [mem_suffix] at hx ⊢
  omega

theorem card_suffix {h : ℕ} (hh : h ≤ n) : (suffix n h).card = h := by
  conv_rhs => rw [← card_range h]
  apply card_bij (fun i _ => n-1-i.val)
  · intro i hi
    rw [mem_suffix] at hi
    rw [mem_range]
    omega
  · intro i _ j _ he
    apply Fin.ext
    omega
  · intro i hi
    rw [mem_range] at hi
    refine ⟨⟨n-1-i,by omega⟩,mem_suffix.mpr ?_,?_⟩ <;> simp only <;> omega

def Sparse (d : ℕ) (X : Finset (Fin n)) : Prop :=
  ∀ h, 0 < h → h ≤ n → d*(X ∩ suffix n h).card < h

private theorem cut (X : Finset (Fin n)) {h r : ℕ} (le : h ≤ r) :
    (X \ suffix n h).card =
      (X \ suffix n r).card + (X ∩ (suffix n r \ suffix n h)).card := by
  have sub : suffix n h ⊆ suffix n r := suffix_mono le
  have e : X \ suffix n h = (X \ suffix n r) ∪ (X ∩ (suffix n r \ suffix n h)) := by
    ext i
    have : i ∈ suffix n h → i ∈ suffix n r := fun hi => sub hi
    simp only [mem_sdiff,mem_union,mem_inter]
    grind
  rw [e,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2
    (mem_sdiff.mp (mem_inter.mp hy).2).1

def Cost (u : ℕ) (X : Fin r → PointSet n) :=
  ∃ h ≤ n, h + ∑ i, (X i \ suffix n h).card ≤ u

private theorem extend_cut {h k : ℕ} (hle : h ≤ k) (hk : k ≤ n)
    (hs : suffix n k \ suffix n h ⊆ univ.biUnion X)
    (hc : h + ∑ i, (X i \ suffix n h).card ≤ u) :
    k + ∑ i, (X i \ suffix n k).card ≤ u := by
  let W := suffix n k \ suffix n h
  have hw : W.card = k-h := by
    unfold W
    rw [card_sdiff_of_subset (suffix_mono hle),card_suffix hk,
      card_suffix (hle.trans hk)]
  have sub : W ⊆ univ.biUnion fun i => X i ∩ W := by
    intro x hx
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp (hs hx)
    exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨he,hx⟩⟩
  have hcount := (card_le_card sub).trans card_biUnion_le
  simp_rw [fun i => cut (X i) hle,sum_add_distrib] at hc
  change h + ((∑ i, (X i \ suffix n k).card) + ∑ i, (X i ∩ W).card) ≤ u at hc
  omega

private theorem improve (i j : Fin r) (hne : i ≠ j) (x p : Fin n)
    (hxi : x ∈ X i) (hxj : x ∈ X j) (hxp : x < p) (hp : p ∉ univ.biUnion X)
    (ih : ∀ y : Fin n, x < y → y ∉ X i →
      (univ.biUnion X).card < (univ.biUnion (Function.update X i (insert y ((X i).erase x)))).card →
      Cost u (Function.update X i (insert y ((X i).erase x)))) : Cost u X := by
  let U := univ.biUnion X
  obtain ⟨y,hy,hmin⟩ := exists_min_image (Uᶜ.filter fun z => x < z) id
    ⟨p,mem_filter.mpr ⟨mem_compl.mpr hp,hxp⟩⟩
  obtain ⟨hy,hxy⟩ := mem_filter.mp hy
  have hy' := mem_compl.mp hy
  have hnot : y ∉ X i := fun h => hy' (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
  let A := insert y ((X i).erase x)
  let Y := Function.update X i A
  have he : univ.biUnion Y = insert y U := by
    ext z
    simp only [U,mem_biUnion,mem_univ,true_and,mem_insert]
    constructor
    · rintro ⟨k,hk⟩
      by_cases hi : k = i
      · subst k
        simp only [Y,Function.update_self,A,mem_insert,mem_erase] at hk
        exact hk.imp_right fun h => ⟨i,h.2⟩
      exact Or.inr ⟨k,by simpa [Y,hi] using hk⟩
    · rintro (rfl|⟨k,hk⟩)
      · exact ⟨i,by simp [Y,A]⟩
      by_cases hi : k = i
      · subst k
        by_cases hz : z = x
        · subst z; exact ⟨j,by simpa [Y,hne.symm] using hxj⟩
        exact ⟨i,by simp [Y,A,hz,hk]⟩
      exact ⟨k,by simpa [Y,hi] using hk⟩
  obtain ⟨h,hn,hc⟩ := ih y hxy hnot (by
    change U.card < (univ.biUnion Y).card
    rw [he,card_insert_of_notMem hy'];omega)
  change h + ∑ k, (Y k \ suffix n h).card ≤ u at hc
  have back (d : ℕ) (hd : d ≤ n) (hdc : d + ∑ k, (Y k \ suffix n d).card ≤ u)
      (eq : (X i \ suffix n d).card = (A \ suffix n d).card) : Cost u X := by
    refine ⟨d,hd,?_⟩
    have hh : (∑ k, (X k \ suffix n d).card) = ∑ k, (Y k \ suffix n d).card := by
      apply sum_congr rfl
      intro k _
      by_cases hi : k = i
      · subst k; simpa [Y] using eq
      simp [Y,hi]
    rwa [hh]
  have both (d : ℕ) (hd : n ≤ x.val+d) : X i \ suffix n d = A \ suffix n d := by
    ext z
    simp only [A,mem_insert,mem_sdiff,mem_erase,mem_suffix]
    grind
  by_cases h1 : n ≤ x.val+h
  · exact back h hn hc (congrArg card (both h h1))
  by_cases h2 : n ≤ y.val+h
  · have sub : suffix n (n-x.val) \ suffix n h ⊆ univ.biUnion Y := by
      intro z hz
      rw [he,mem_insert]
      right
      rw [mem_sdiff,mem_suffix,mem_suffix] at hz
      by_contra hv
      have hl : x < z := by
        have ne : z ≠ x := by
          rintro rfl
          exact hv (mem_biUnion.mpr ⟨i,mem_univ _,hxi⟩)
        omega
      have hyz : y ≤ z := hmin z (mem_filter.mpr ⟨mem_compl.mpr hv,hl⟩)
      omega
    exact back _ (by omega) (extend_cut (by omega) (by omega) sub hc)
      (congrArg card (both _ (by omega)))
  · apply back h hn hc
    have eq : A \ suffix n h = insert y (((X i) \ suffix n h).erase x) := by
      ext z
      simp only [A,mem_insert,mem_sdiff,mem_erase,mem_suffix]
      grind
    have hit := mem_sdiff.mpr ⟨hxi,mt mem_suffix.mp h1⟩
    rw [eq,card_insert_of_notMem (fun h => hnot (mem_sdiff.mp (mem_erase.mp h).2).1),
      card_erase_of_mem hit,Nat.sub_add_cancel (card_pos.mpr ⟨_,hit⟩)]

theorem prefix_of_right {G : Fin r → Family n} (hr : ∀ i, Right (G i))
    (hc : UnionBound u G) (X : Fin r → PointSet n) (hx : ∀ i, X i ∈ G i) : Cost u X := by
  suffices ∀ m : ℕ, ∀ Y : Fin r → PointSet n, (∀ i, Y i ∈ G i) →
      u < (univ.biUnion Y).card + m → Cost u Y from this (u+1) X hx (by omega)
  intro m
  induction m with
  | zero =>
    intro Y hy lt
    have := hc Y hy
    omega
  | succ m ih =>
    intro Y hy lt
    let U := univ.biUnion Y
    have hub : U.card ≤ u := hc Y hy
    by_cases full : Uᶜ = ∅
    · have he : U = univ := by simpa using congrArg (fun A : PointSet n => Aᶜ) full
      rw [he,card_univ,Fintype.card_fin] at hub
      have hall : suffix n n = univ := by ext; simp
      exact ⟨n,le_rfl,by simpa [hall,Finset.sdiff_eq_inter_compl] using hub⟩
    obtain ⟨p,hp,hmax⟩ := exists_max_image Uᶜ id (nonempty_iff_ne_empty.mpr full)
    have hp' := mem_compl.mp hp
    let d := n-1-p.val
    let W := suffix n d
    have sub : W ⊆ U := by
      intro x h
      by_contra hn
      have : x ≤ p := hmax x (mem_compl.mpr hn)
      change x ∈ suffix n (n-1-p.val) at h
      rw [mem_suffix] at h
      omega
    by_cases pair : ∃ i j, i ≠ j ∧ ∃ x, x ∈ Y i ∧ x ∈ Y j ∧ x ∉ W
    · obtain ⟨i,j,hne,x,hi,hj,hw⟩ := pair
      have hxp : x < p := by
        have ne : x ≠ p := by rintro rfl; exact hp' (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)
        change x ∉ suffix n (n-1-p.val) at hw
        rw [mem_suffix] at hw
        omega
      refine improve i j hne x p hi hj hxp hp' ?_
      intro y hxy hn hg
      apply ih
      · intro k
        by_cases hki : k = i
        · subst k; rw [Function.update_self]; exact hr i _ (hy i) x hi y hxy hn
        simpa [hki] using hy k
      · omega
    refine ⟨d,by unfold d;omega,?_⟩
    have dis : Set.PairwiseDisjoint (↑(univ : Finset (Fin r))) (fun i => Y i \ W) := by
      intro i _ j _ hne
      exact disjoint_left.mpr fun x hi hj => pair
        ⟨i,j,hne,x,(mem_sdiff.mp hi).1,(mem_sdiff.mp hj).1,(mem_sdiff.mp hi).2⟩
    have he : (univ.biUnion fun i => Y i \ W) = U \ W := by
      ext x
      simp [U,mem_sdiff,exists_and_right]
    change d + (∑ i, (Y i \ W).card) ≤ u
    rw [← card_biUnion dis,he,card_sdiff_of_subset sub]
    have hw : W.card = d := card_suffix (by unfold d; omega)
    have := card_le_card sub
    omega

theorem sparse_budget {G : Fin r → Family n} (hr : ∀ i, Right (G i))
    (hc : UnionBound u G) (X : Fin r → PointSet n) (hx : ∀ i, X i ∈ G i)
    {b : ℕ} (hb : r ≤ b) (hp : 0 < b) (hs : ∀ i, Sparse b (X i)) :
    (∑ i, (X i).card) ≤ u := by
  obtain ⟨h,hn,hh⟩ := prefix_of_right hr hc X hx
  have hsum : (∑ i, (X i ∩ suffix n h).card) ≤ h := by
    by_cases hz : h = 0
    · subst h
      have he : suffix n 0 = ∅ := card_eq_zero.mp (card_suffix (Nat.zero_le n))
      simp [he]
    apply le_of_mul_le_mul_left _ hp
    rw [mul_sum]
    calc
      _ ≤ ∑ _i : Fin r, h := sum_le_sum fun i _ => (hs i h (by omega) hn).le
      _ = r*h := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hb
  have eq (i) : (X i).card = (X i ∩ suffix n h).card + (X i \ suffix n h).card :=
    (card_inter_add_card_sdiff _ _).symm
  simp_rw [eq,sum_add_distrib]
  omega
end MEF
