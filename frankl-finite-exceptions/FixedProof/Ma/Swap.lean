module

public import FixedProof.Ma.Critical
public import FixedProof.Ma.Ekr
public import FixedProof.Ma.Best

@[expose] public section

/-! Ma, arXiv:2612.29659, Section 3, proof of (3.3): if an exchange at the last point of a maximal family leads to a
model, then the family was this model already. -/
open Finset
namespace Ma
variable {n d m p r t s i : ℕ}

theorem lift_right {D : Family n} (hR : RightOn m D) {S : PointSet n} (hS : S ∈ lift d m D) {x y : Fin n} (hx : x ∈ S)
    (hxy : x < y) (hy : y.val < m) (hyS : y ∉ S) : insert y (S.erase x) ∈ lift d m D := by
  obtain ⟨h1, h2⟩ := mem_lift.mp hS
  refine mem_lift.mpr ⟨?_, ?_⟩
  · rw [card_insert_of_notMem fun h => hyS (mem_of_mem_erase h), card_erase_add_one hx, h1]
  · have hxs : x ∈ seg n m := mem_seg.mpr ((Fin.lt_def.mp hxy).trans hy)
    have := hR _ h2 x (mem_inter.mpr ⟨hx, hxs⟩) y hxy hy fun h => hyS (mem_inter.mp h).1
    rwa [insert_inter_of_mem (mem_seg.mpr hy), erase_inter]

theorem lift_cov {D : Family n} (hD : UnionBound (m - t) (fun _ : Fin r => D)) (htm : t ≤ m) (hm : m ≤ n) :
    UnionBound (n - t) (fun _ : Fin r => lift d m D) := by
  intro X hX
  have h1 := hD (fun i => X i ∩ seg n m) fun i => (mem_lift.mp (hX i)).2
  have h2 : univ.biUnion X ⊆ (univ.biUnion fun i => X i ∩ seg n m) ∪ (seg n m)ᶜ := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_union'.mp hx
    by_cases h : x ∈ seg n m
    · exact mem_union_left _ (mem_union'.mpr ⟨i, mem_inter.mpr ⟨hi, h⟩⟩)
    · exact mem_union_right _ (mem_compl.mpr h)
  have h3 := (card_le_card h2).trans (card_union_le _ _)
  rw [card_compl, Fintype.card_fin, card_seg hm] at h3
  omega

/-- few bad members -/
theorem count_bad {e : Fin n} {M : PointSet n} {B H : Family n} {c : ℕ}
    (hB : ∀ S ∈ B, S ∩ M ∈ H ∧ (S \ M).card = c ∧ e ∉ S) : B.card ≤ H.card * (insert e M)ᶜ.card.choose c := by
  rw [← card_powersetCard, ← card_product]
  refine card_le_card_of_injOn (fun S => (S ∩ M, S \ M)) (fun S hS => ?_) (fun S _ S' _ hSS => ?_)
  · obtain ⟨a, b, he⟩ := hB S (mem_coe.mp hS)
    refine mem_coe.mpr (mem_product.mpr ⟨a, mem_powersetCard.mpr ⟨fun x hx => ?_, b⟩⟩)
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
    rw [mem_compl, mem_insert, not_or]
    exact ⟨fun h => he (h ▸ h1), h2⟩
  · have q1 : S ∩ M = S' ∩ M := congrArg Prod.fst hSS
    have q2 : S \ M = S' \ M := congrArg Prod.snd hSS
    rw [← sdiff_union_inter S M, ← sdiff_union_inter S' M, q1, q2]

/-- many missing members -/
theorem count_missing {e : Fin n} {M : PointSet n} {B K : Family n} {c : ℕ} (eM : e ∉ M) (hK : ∀ E ∈ K, E ⊆ M)
    (h : ∀ E Y, E ∈ K → Y ⊆ (insert e M)ᶜ → Y.card = c →
      (insert e (E ∪ Y) ∩ M = E ∧ (insert e (E ∪ Y)).card = E.card + c + 1) → insert e (E ∪ Y) ∈ B) :
    K.card * (insert e M)ᶜ.card.choose c ≤ B.card := by
  rw [← card_powersetCard, ← card_product]
  have back : ∀ z ∈ K ×ˢ (insert e M)ᶜ.powersetCard c, insert e (z.1 ∪ z.2) ∩ M = z.1 ∧
      (insert e (z.1 ∪ z.2) \ M).erase e = z.2 ∧ (insert e (z.1 ∪ z.2)).card = z.1.card + c + 1 := fun z hz => by
    obtain ⟨a, b⟩ := mem_product.mp hz
    obtain ⟨b1, b2⟩ := mem_powersetCard.mp b
    have f1 : ∀ x ∈ z.2, x ≠ e ∧ x ∉ M := fun x hx => by
      have := b1 hx; rwa [mem_compl, mem_insert, not_or] at this
    have f2 : ∀ x ∈ z.1, x ∈ M := fun x hx => hK _ a hx
    refine ⟨?_, ?_, ?_⟩
    · ext x; simp only [mem_inter, mem_insert, mem_union]
      constructor
      · rintro ⟨h3 | h3 | h3, h4⟩
        · exact absurd (h3 ▸ h4) eM
        · exact h3
        · exact absurd h4 (f1 x h3).2
      · exact fun h3 => ⟨Or.inr (Or.inl h3), f2 x h3⟩
    · ext x; simp only [mem_erase, mem_sdiff, mem_insert, mem_union]
      constructor
      · rintro ⟨h5, h3 | h3 | h3, h4⟩
        · exact absurd h3 h5
        · exact absurd (f2 x h3) h4
        · exact h3
      · exact fun h3 => ⟨(f1 x h3).1, Or.inr (Or.inr h3), (f1 x h3).2⟩
    · rw [card_insert_of_notMem, card_union_of_disjoint (disjoint_left.mpr fun x h3 h4 => (f1 x h4).2 (f2 x h3)), b2]
      rw [mem_union]; exact fun h3 => h3.elim (fun h3 => eM (f2 e h3)) fun h3 => (f1 e h3).1 rfl
  refine card_le_card_of_injOn (fun z => insert e (z.1 ∪ z.2)) (fun z hz => ?_) (fun z hz z' hz' hzz => ?_)
  · obtain ⟨b1, -, b3⟩ := back z (mem_coe.mp hz)
    obtain ⟨a, b⟩ := mem_product.mp (mem_coe.mp hz)
    obtain ⟨c1, c2⟩ := mem_powersetCard.mp b
    exact h z.1 z.2 a c1 c2 ⟨b1, b3⟩
  · obtain ⟨b1, b2, -⟩ := back z (mem_coe.mp hz)
    obtain ⟨c1, c2, -⟩ := back z' (mem_coe.mp hz')
    have hzz : insert e (z.1 ∪ z.2) = insert e (z'.1 ∪ z'.2) := hzz
    exact Prod.ext (by rw [← b1, hzz, c1]) (by rw [← b2, hzz, c2])

theorem swap_model (h : Par r t n d) {e : Fin n} {D E : Family n} (G : Good r t m e D) {M : PointSet n} (hM : M ⊆ seg n m)
    (cM : M.card = t + r * i) (hE : lift d m E = modl d i M) (subE : ∀ A ∈ E, A ⊆ seg n m) (hW : W n d m D ≤ W n d m E)
    (hBW : bmax r t n d m ≤ W n d m D) (h1 : ∀ A ∈ E, e ∉ A → A ∈ D) (h2 : ∀ A ∈ D, e ∈ A → A ∈ E) :
    lift d m D = modl d i M := by
  have hr := h.hr
  have hmn := G.mn
  have em : e.val < m := by have := G.he; omega
  have es : e ∈ seg n m := mem_seg.mpr em
  have him : t + r * i ≤ m := by have := card_le_card hM; rwa [cM, card_seg hmn] at this
  have cE : (modl d i M).card = W n d m E := by rw [← hE, card_lift hmn subE]
  have cD : (lift d m D).card = W n d m D := card_lift hmn G.sub
  have cC : (modl d i M).card = bs r t n d i := by rw [card_modl, cM]; rfl
  have hbs := bs_le (r := r) (t := t) (n := n) (d := d) (by omega) him
  have hst := h.strict hmn him (by omega)
  have hse := h.second (him.trans hmn)
  have hid := h.arith (him.trans hmn)
  have L1 : ∀ S ∈ modl d i M, e ∉ S → S ∈ lift d m D := fun S hS he => by
    rw [← hE] at hS
    obtain ⟨a, b⟩ := mem_lift.mp hS
    exact mem_lift.mpr ⟨a, h1 _ b fun h => he (mem_inter.mp h).1⟩
  have L2 : ∀ S ∈ lift d m D, e ∈ S → S ∈ modl d i M := fun S hS he => by
    rw [← hE]
    obtain ⟨a, b⟩ := mem_lift.mp hS
    exact mem_lift.mpr ⟨a, h2 _ b (mem_inter.mpr ⟨he, es⟩)⟩
  have L4 := lift_cov (d := d) G.cov G.htm.le hmn
  -- a bad member and a point of its trace on the block
  have bad : ∀ S ∈ lift d m D, S ∉ modl d i M → e ∉ S ∧ i + 1 ≤ (S ∩ M).card ∧
      ∀ x ∈ S ∩ M, insert e (S.erase x) ∈ lift d m D ∧ insert e (S.erase x) ∈ modl d i M := fun S hS hC => by
    have he : e ∉ S := fun he => hC (L2 S hS he)
    have hc : i + 1 ≤ (S ∩ M).card := by
      by_contra hn; exact hC (mem_modl.mpr ⟨(mem_lift.mp hS).1, by omega⟩)
    refine ⟨he, hc, fun x hx => ?_⟩
    obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
    have hxe : x ≠ e := fun h => he (h ▸ hx1)
    have hlt : x < e := G.lt_e (mem_lift.mp hS).2 (mem_inter.mpr ⟨hx1, hM hx2⟩) hxe
    have := lift_right G.right hS hx1 hlt em he
    exact ⟨this, L2 _ this (mem_insert_self _ _)⟩
  suffices hsub : lift d m D ⊆ modl d i M from eq_of_subset_of_card_le hsub (by omega)
  by_contra hns
  obtain ⟨A, hA, hAC⟩ := not_subset.mp hns
  obtain ⟨heA, hcA, hA'⟩ := bad A hA hAC
  have eM : e ∉ M := fun heM => by
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (A ∩ M).card by omega)
    have h3 := (mem_modl.mp (hA' x hx).2).2
    rw [insert_inter_of_mem heM, card_insert_of_notMem (by simp [heA]), erase_inter, card_erase_add_one hx] at h3
    omega
  have trace : ∀ S : PointSet n, ∀ x ∈ S ∩ M, insert e (S.erase x) ∩ M = (S ∩ M).erase x := fun S x hx => by
    rw [insert_inter_of_notMem eM, erase_inter]
  have bad1 : ∀ S ∈ lift d m D, S ∉ modl d i M → (S ∩ M).card = i + 1 := fun S hS hC => by
    obtain ⟨-, a, b⟩ := bad S hS hC
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (S ∩ M).card by omega)
    have h3 := (mem_modl.mp (b x hx).2).2
    rw [trace S x hx, card_erase_of_mem hx] at h3
    omega
  set H := (lift d m D \ modl d i M).image fun S => S ∩ M with hH
  have mH : ∀ {T}, T ∈ H ↔ ∃ S ∈ lift d m D, S ∉ modl d i M ∧ S ∩ M = T := fun {T} => by
    simp only [hH, mem_image, mem_sdiff, and_assoc]
  set K := (M.powersetCard i).filter fun E => ∃ A ∈ H, Disjoint A E with hK
  set U := (insert e M)ᶜ with hU
  have mU : ∀ {x}, x ∈ U ↔ x ≠ e ∧ x ∉ M := fun {x} => by rw [hU, mem_compl, mem_insert, not_or]
  have cU : U.card = n - (t + r * i) - 1 := by
    rw [hU, card_compl, Fintype.card_fin, card_insert_of_notMem eM, cM]; omega
  have ri : r * i = (r - 2) * i + 2 * i := by
    rw [← add_mul]; congr 1; omega
  have ri2 : i ≤ (r - 2) * i := Nat.le_mul_of_pos_left _ (by omega)
  -- no member with the last point has its trace in `K`
  have star : ∀ S ∈ lift d m D, e ∈ S → S ∩ M ∉ K := by
    intro S hS heS hSK
    obtain ⟨k1, T, hT, k2⟩ := mem_filter.mp hSK
    obtain ⟨k3, k4⟩ := mem_powersetCard.mp k1
    obtain ⟨B, hB, hBC, rfl⟩ := mH.mp hT
    have cB := bad1 B hB hBC
    have cu : ((S ∩ M) ∪ (B ∩ M)).card = 2 * i + 1 := by rw [card_union_of_disjoint k2.symm, k4, cB]; ring
    have cN : (M \ ((S ∩ M) ∪ (B ∩ M))).card = t + r * i - (2 * i + 1) := by
      rw [card_sdiff_of_subset (union_subset inter_subset_right inter_subset_right), cu, cM]
    have ht := h.ht
    obtain ⟨V, hV, cV⟩ := exists_subset_card_eq (show (r - 2) * i ≤ (M \ ((S ∩ M) ∪ (B ∩ M))).card by omega)
    obtain ⟨Z, z1, z2⟩ := cover (d := i) (W := M \ ((S ∩ M) ∪ (B ∩ M))) (by omega) (univ : Finset (Fin (r - 2))) V hV
      (by rw [card_univ, Fintype.card_fin, cV])
    have cS := (mem_lift.mp hS).1
    have cSU : (S \ M).card = d - i := by have := card_sdiff_add_card_inter S M; omega
    have hSU : (S \ M).erase e ⊆ U := fun x hx => by
      obtain ⟨a, b⟩ := mem_erase.mp hx; exact mU.mpr ⟨a, (mem_sdiff.mp b).2⟩
    have cUS : (U \ S).card ≤ (r - 2) * (d - i) := by
      have e1 : U \ S = U \ ((S \ M).erase e) := by
        ext x; simp only [mem_sdiff, mem_erase, mU]; tauto
      rw [e1, card_sdiff_of_subset hSU, card_erase_of_mem (mem_sdiff.mpr ⟨heS, eM⟩), cSU, cU]
      have : (r - 1) * (d - i) = (r - 2) * (d - i) + (d - i) := by
        rw [show r - 1 = (r - 2) + 1 by omega]; ring
      omega
    obtain ⟨Y, y1, y2⟩ := cover (d := d - i) (W := U) (by omega) (univ : Finset (Fin (r - 2))) (U \ S) sdiff_subset
      (by rw [card_univ, Fintype.card_fin]; exact cUS)
    have hX : ∀ j, Z j ∪ Y j ∈ lift d m D := fun j => by
      have dj : Disjoint (Z j) (Y j) := disjoint_left.mpr fun x hx hx' =>
        (mU.mp ((y1 j).1 hx')).2 (mem_sdiff.mp ((z1 j).1 hx)).1
      have hZM : Z j ⊆ M := (z1 j).1.trans sdiff_subset
      refine L1 _ (mem_modl.mpr ⟨?_, ?_⟩) fun he => ?_
      · rw [card_union_of_disjoint dj, (z1 j).2, (y1 j).2]; omega
      · rw [union_inter_distrib_right, inter_eq_left.mpr hZM, disjoint_iff_inter_eq_empty.mp
          (disjoint_left.mpr fun x hx => (mU.mp ((y1 j).1 hx)).2), union_empty, (z1 j).2]
      · rcases mem_union.mp he with he | he
        · exact eM (hZM he)
        · exact (mU.mp ((y1 j).1 he)).1 rfl
    obtain ⟨q, rfl⟩ : ∃ q, r = q + 2 := ⟨r - 2, by omega⟩
    rw [Nat.add_sub_cancel] at ri2 ri cV
    let X : Fin (q + 2) → PointSet n := Fin.cons S (Fin.cons B fun j => Z j ∪ Y j)
    have hXD : ∀ j, X j ∈ lift d m D := fun j => by
      refine Fin.cases ?_ (fun j => ?_) j
      · exact hS
      · refine Fin.cases ?_ (fun j => ?_) j
        · exact hB
        · exact hX j
    have hc := L4 X hXD
    have d0 : S ⊆ univ.biUnion X := subset_biUnion_of_mem X (mem_univ 0)
    have d1 : B ⊆ univ.biUnion X := subset_biUnion_of_mem X (mem_univ (Fin.succ 0))
    have d2 : ∀ j : Fin q, Z j ∪ Y j ⊆ univ.biUnion X := fun j => subset_biUnion_of_mem X (mem_univ (Fin.succ (Fin.succ j)))
    have hall : Mᶜ ∪ (((S ∩ M) ∪ (B ∩ M)) ∪ V) ⊆ univ.biUnion X := by
      intro x hx
      rcases mem_union.mp hx with hx | hx
      · by_cases hxS : x ∈ S
        · exact d0 hxS
        · have hxU : x ∈ U := mU.mpr ⟨fun h => hxS (h ▸ heS), mem_compl.mp hx⟩
          obtain ⟨(j : Fin q), _, hj⟩ := mem_biUnion.mp (y2 (mem_sdiff.mpr ⟨hxU, hxS⟩))
          exact d2 j (mem_union_right _ hj)
      · rcases mem_union.mp hx with hx | hx
        · rcases mem_union.mp hx with hx | hx
          · exact d0 (mem_inter.mp hx).1
          · exact d1 (mem_inter.mp hx).1
        · obtain ⟨(j : Fin q), _, hj⟩ := mem_biUnion.mp (z2 hx)
          exact d2 j (mem_union_left _ hj)
    have hc2 := card_le_card hall
    rw [card_union_of_disjoint (disjoint_left.mpr fun x hx hx' => mem_compl.mp hx (by
        rcases mem_union.mp hx' with hx' | hx'
        · exact union_subset inter_subset_right inter_subset_right hx'
        · exact (mem_sdiff.mp (hV hx')).1)),
      card_union_of_disjoint (disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp (hV hx')).2 hx), cu, cV, card_compl,
      Fintype.card_fin, cM] at hc2
    omega
  -- two members of `H` have two common points
  have hint : ∀ P ∈ H, ∀ Q ∈ H, 2 ≤ (P ∩ Q).card := by
    intro P hP Q hQ
    by_contra hn
    obtain ⟨B, hB, hBC, rfl⟩ := mH.mp hP
    have cB := bad1 B hB hBC
    obtain ⟨-, -, hB'⟩ := bad B hB hBC
    obtain ⟨x, hx, hx2⟩ : ∃ x ∈ B ∩ M, (B ∩ M) ∩ Q ⊆ {x} := by
      rcases Nat.lt_or_ge ((B ∩ M) ∩ Q).card 1 with h3 | h3
      · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (B ∩ M).card by omega)
        exact ⟨x, hx, by rw [card_eq_zero.mp (show ((B ∩ M) ∩ Q).card = 0 by omega)]; exact empty_subset _⟩
      · obtain ⟨x, hx⟩ := card_eq_one.mp (show ((B ∩ M) ∩ Q).card = 1 by omega)
        refine ⟨x, ?_, hx.subset⟩
        have : x ∈ (B ∩ M) ∩ Q := by rw [hx]; exact mem_singleton_self x
        exact (mem_inter.mp this).1
    refine star _ (hB' x hx).1 (mem_insert_self _ _) ?_
    rw [trace B x hx]
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans inter_subset_right, by
      rw [card_erase_of_mem hx]; omega⟩, Q, hQ, disjoint_left.mpr fun y hy hy' => ?_⟩
    obtain ⟨a, b⟩ := mem_erase.mp hy'
    exact a (mem_singleton.mp (hx2 (mem_inter.mpr ⟨b, hy⟩)))
  have hlt : H.card < K.card := shadow_lt (fun P hP => by
      obtain ⟨B, hB, hBC, rfl⟩ := mH.mp hP
      exact ⟨inter_subset_right, bad1 B hB hBC⟩) hint (by rw [cM]; have := h.ht; omega) ⟨_, mH.mpr ⟨A, hA, hAC, rfl⟩⟩
  have few : (lift d m D \ modl d i M).card ≤ H.card * U.card.choose (d - i - 1) := by
    refine count_bad (e := e) (M := M) fun S hS => ?_
    obtain ⟨a, b⟩ := mem_sdiff.mp hS
    refine ⟨mH.mpr ⟨S, a, b, rfl⟩, ?_, (bad S a b).1⟩
    have := card_sdiff_add_card_inter S M; have := bad1 S a b; have := (mem_lift.mp a).1
    omega
  have many : K.card * U.card.choose (d - i - 1) ≤ (modl d i M \ lift d m D).card := by
    refine count_missing (e := e) (M := M) eM (fun E hE => (mem_powersetCard.mp (mem_filter.mp hE).1).1) fun E Y hE hY cY tr => ?_
    have cE := (mem_powersetCard.mp (mem_filter.mp hE).1).2
    refine mem_sdiff.mpr ⟨mem_modl.mpr ⟨by rw [tr.2]; omega, by rw [tr.1]; omega⟩, fun h3 => ?_⟩
    exact star _ h3 (mem_insert_self _ _) (by rw [tr.1]; exact hE)
  have pos : 0 < U.card.choose (d - i - 1) := Nat.choose_pos (by omega)
  have h5 := Nat.mul_lt_mul_of_pos_right hlt pos
  have e1 := card_sdiff_add_card_inter (lift d m D) (modl d i M)
  have e2 := card_sdiff_add_card_inter (modl d i M) (lift d m D)
  rw [inter_comm] at e2
  omega
end Ma
