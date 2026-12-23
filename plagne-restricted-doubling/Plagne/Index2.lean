module

public import Plagne.TwoGroup
public import Plagne.Fibre
public import Plagne.Torsion
public import Plagne.Accounting

@[expose] public section


/-! # The index-two step (informal-proof.md, sections 4 and 5) -/

open Finset
open scoped Pointwise Classical

namespace Plagne

variable {G : Type*} [AddCommGroup G]

lemma sum_tsub_add {ι : Type*} {s : Finset ι} {f : ι → ℕ} {k : ℕ} (h : ∀ x ∈ s, f x ≤ k) :
    ∑ x ∈ s, (k - f x) + ∑ x ∈ s, f x = #s * k := by
  rw [← sum_add_distrib]
  exact sum_const_nat (fun x hx => tsub_add_cancel_of_le (h x hx))

/-- The index-two step when the larger part of `A` lies in the subgroup `G₀`. -/
theorem core [Finite G] {G₀ : AddSubgroup G} (h2 : G₀.index = 2) {N : ℕ}
    (hN : Nat.card G₀ = N) (hG : Nat.card G = 2 * N)
    (hsub : ∀ H : AddSubgroup G, Nat.card H < Nat.card G → P H)
    (hquo : ∀ (K : AddSubgroup G) (H : AddSubgroup (G ⧸ K)), Nat.card H < Nat.card G → P H)
    (A : Finset G) (hU : (A.filter (· ∈ G₀)).Nonempty) (hV : (A.filter (· ∉ G₀)).Nonempty)
    (hUV : #(A.filter (· ∉ G₀)) ≤ #(A.filter (· ∈ G₀))) :
    u (2 * N) #A ≤ #(rs A) + 2 := by
  set U := A.filter (· ∈ G₀) with hUdef
  set V := A.filter (· ∉ G₀) with hVdef
  set m := #A with hmdef
  have hm : #U + #V = m := card_filter_add_card_filter_not _
  have Npos : 0 < N := by have := (Nat.card_pos : 0 < Nat.card G₀); omega
  have hcross : #(rs U) + #(U + V) ≤ #(rs A) := by
    rw [← card_union_of_disjoint]
    · apply card_le_card
      apply union_subset (rs_mono (filter_subset _ _))
      intro z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
      exact mem_rs.mpr ⟨a, (mem_filter.mp ha).1, b, (mem_filter.mp hb).1,
        fun e => (mem_filter.mp hb).2 (e ▸ (mem_filter.mp ha).2), rfl⟩
    · rw [disjoint_left]
      intro z hz hz'
      obtain ⟨a, ha, b, hb, -, rfl⟩ := mem_rs.mp hz
      obtain ⟨c, hc, d, hd, e⟩ := mem_add.mp hz'
      exact index_two_add_not h2 (mem_filter.mp hc).2 (mem_filter.mp hd).2
        (e ▸ G₀.add_mem (mem_filter.mp ha).2 (mem_filter.mp hb).2)
  have hPU : u N #U ≤ #(rs U) + 2 := by
    have := P_sub (hsub G₀ (by omega)) (x := 0)
      (fun y hy => by simpa using (mem_filter.mp hy).2) hU
    rwa [hN] at this
  by_cases case1 : u (2 * N) m ≤ u N #U + #(U + V)
  · omega
  push_neg at case1
  -- Kneser data
  set Z := U + V with hZdef
  have hZ : Z.Nonempty := hU.add hV
  set K := Z.addStabilizer with hKdef
  set H := AddAction.stabilizer G Z with hHdef
  have hK : ∀ g, g ∈ K ↔ g ∈ H := fun g => mem_addStabilizer_iff_mem_stabilizer hZ
  set k := #K with hkdef
  have kpos : 0 < k := card_stab_pos _ hZ
  have cH : Nat.card H = k := natCard_eq_card hK
  have Zout : ∀ z ∈ Z, z ∉ G₀ := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
    exact index_two_add_not h2 (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have HG₀ : H ≤ G₀ := by
    intro g hg
    obtain ⟨z, hz⟩ := id hZ
    have hgK := (hK g).mpr hg
    rw [mem_addStabilizer_iff hZ] at hgK
    have hz' := Finset.vadd_mem_vadd_finset (a := g) hz
    rw [hgK, vadd_eq_add] at hz'
    simpa using index_two_sub h2 (Zout _ hz') (Zout z hz)
  have kN : k ∣ N := by rw [← cH, ← hN]; exact AddSubgroup.card_dvd_of_le HG₀
  have kle : k ≤ N := Nat.le_of_dvd Npos kN
  have k2N : k ∣ 2 * N := kN.trans (Dvd.intro_left 2 rfl)
  set π := QuotientAddGroup.mk' H with hπ
  set Ub := U.image π with hUb
  set Vb := V.image π with hVb
  set α := #Ub with hα
  set β := #Vb with hβ
  set q := α + β with hq
  have αpos : 1 ≤ α := card_pos.mpr (hU.image _)
  have βpos : 1 ≤ β := card_pos.mpr (hV.image _)
  have hkn : α * k + β * k ≤ #Z + k := by
    have := card_add_stabilizer_add_le hU hV
    rw [card_add_stab_eq hZ U, card_add_stab_eq hZ V] at this
    exact this
  have hUk : #U ≤ α * k := by
    rw [← card_add_stab_eq hZ U]
    exact card_le_card (subset_add_left U (zero_mem_addStabilizer hZ))
  have hVk : #V ≤ β * k := by
    rw [← card_add_stab_eq hZ V]
    exact card_le_card (subset_add_left V (zero_mem_addStabilizer hZ))
  have eq1 : (q - 1) * k + k = α * k + β * k := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), add_mul]
  have kn : (q - 1) * k ≤ #Z := by omega
  set u2 := u (2 * N) m with hu2
  set uN := u N #U with huN
  have hF4 : u2 ≤ 2 * uN := u_two_mul Npos (card_pos.mpr hU) (by omega)
  have hσb : u2 ≤ 2 * m - 1 := u_le_two_mul _ (by have := card_pos.mpr hU; omega)
  have c1 : uN + #Z < u2 := case1
  have huNk : (q - 1) * k < uN := by omega
  have hmq : m ≤ q * k := by
    have : q * k = α * k + β * k := add_mul _ _ _
    omega
  have hU2 : u2 ≤ (2 * q - 1) * k := (u_le kpos k2N).trans (cost_le kpos (by omega) hmq)
  have he : (q - 1) * k < m := by
    by_contra hcon
    push_neg at hcon
    have q2 : 2 ≤ q := by omega
    have h3 := (u_le (n := 2 * N) (m := m) kpos k2N).trans
      (cost_le (c := q - 1) kpos (by omega) hcon)
    have e : (2 * (q - 1) - 1) * k + k = 2 * ((q - 1) * k) := by
      have : 2 * (q - 1) - 1 + 1 = 2 * (q - 1) := by omega
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, this, mul_assoc]
    omega
  -- The coset level.
  set Γ₀ := G₀.map π with hΓ₀
  have iΓ : Γ₀.index = 2 := by
    rw [AddSubgroup.index_map_eq G₀ (QuotientAddGroup.mk'_surjective H)
      (by rw [QuotientAddGroup.ker_mk']; exact HG₀), h2]
  have cΓ : Nat.card Γ₀ * k = N := by
    have a1 := Γ₀.card_mul_index
    have a2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
    rw [iΓ] at a1
    rw [cH, hG, ← a1] at a2
    have : 2 * N = 2 * (Nat.card Γ₀ * k) := by rw [a2]; ring
    omega
  have Γpos : 0 < Nat.card Γ₀ := Nat.card_pos
  have uΓ : q ≤ u (Nat.card Γ₀) α := by
    have f3 := u_mul kpos Γpos αpos
    rw [mul_comm k (Nat.card Γ₀), cΓ] at f3
    have h4 := u_mono N Npos hUk
    have : k * (q - 1) < k * u (Nat.card Γ₀) α := by
      have : k * (q - 1) = (q - 1) * k := mul_comm _ _
      omega
    have := Nat.lt_of_mul_lt_mul_left this
    omega
  have hPΓ : P Γ₀ := hquo H Γ₀ (by
    have : Nat.card Γ₀ ≤ N := by rw [← cΓ]; exact Nat.le_mul_of_pos_right _ kpos
    omega)
  have UbΓ : ∀ y ∈ Ub, y - 0 ∈ Γ₀ := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    rw [sub_zero]; exact AddSubgroup.mem_map_of_mem π (mem_filter.mp ha).2
  have hUb1 := kn_sub UbΓ (hU.image π)
  have hUb2 := P_sub hPΓ UbΓ (hU.image π)
  rw [← hα] at hUb1 hUb2
  set T := (Ub + Ub) ∪ (Vb + Vb) with hT
  set R := rs Ub ∪ rs Vb with hR
  have RT : R ⊆ T := union_subset_union (rs_subset_add _) (rs_subset_add _)
  set D := T \ R with hD
  have hTq : q ≤ #T := uΓ.trans (hUb1.trans (card_le_card subset_union_left))
  have hRq : q ≤ #R + 2 := by
    have : #(rs Ub) ≤ #R := card_le_card subset_union_left
    omega
  set Abar := A.image π with hAbar
  have UbA : Ub ⊆ Abar := image_subset_image (filter_subset _ _)
  have VbA : Vb ⊆ Abar := image_subset_image (filter_subset _ _)
  have AbarUV : Abar = Ub ∪ Vb := by
    rw [hAbar, hUb, hVb, ← image_union, filter_union_filter_not_eq]
  have disjUV : Disjoint Ub Vb := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, e⟩ := mem_image.mp hx'
    have h1 : b - a ∈ G₀ := HG₀ (mk_eq_iff.mp e.symm)
    have h2' := G₀.add_mem h1 (mem_filter.mp ha).2
    rw [sub_add_cancel] at h2'
    exact (mem_filter.mp hb).2 h2'
  have hAq : #Abar = q := by rw [AbarUV, card_union_of_disjoint disjUV]
  -- fibres
  set fib : (G ⧸ H) → Finset G := fun x => A.filter (fun g => π g = x) with hfib
  have fibπ : ∀ x, ∀ g ∈ fib x, π g = x := fun x g hg => (mem_filter.mp hg).2
  have hfk : ∀ x, #(fib x) ≤ k := fun x => fibre_le hK (fibπ x)
  have hsum : ∑ x ∈ Abar, #(fib x) = m := (card_eq_sum_card_image π A).symm
  have fibne : ∀ x ∈ Abar, (fib x).Nonempty := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
  have hE := sum_tsub_add (s := Abar) (f := fun x => #(fib x)) (k := k) (fun x _ => hfk x)
  rw [hsum, hAq] at hE
  have eq2 : q * k = (q - 1) * k + k := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have pairfull : ∀ x ∈ Abar, ∀ y ∈ Abar, x ≠ y → k < #(fib x) + #(fib y) := by
    intro x hx y hy hxy
    have := pair_le (f := fun z => k - #(fib z)) hx hy hxy
    have := hfk x; have := hfk y
    omega
  have rsπ : ∀ x, ∀ w ∈ rs (fib x), π w = x + x := by
    intro x w hw
    obtain ⟨a, ha, b, hb, -, rfl⟩ := mem_rs.mp hw
    rw [map_add, fibπ x a ha, fibπ x b hb]
  have Rfull : ∀ γ ∈ R, ∀ w : G, π w = γ → w ∈ rs A := by
    intro γ hγ w hw
    have : ∃ x ∈ Abar, ∃ y ∈ Abar, x ≠ y ∧ x + y = γ := by
      rcases mem_union.mp hγ with h | h
      · obtain ⟨x, hx, y, hy, ne, e⟩ := mem_rs.mp h; exact ⟨x, UbA hx, y, UbA hy, ne, e⟩
      · obtain ⟨x, hx, y, hy, ne, e⟩ := mem_rs.mp h; exact ⟨x, VbA hx, y, VbA hy, ne, e⟩
    obtain ⟨x, hx, y, hy, ne, rfl⟩ := this
    obtain ⟨a, ha, b, hb, e⟩ :=
      fibre_add_full hK (fibπ x) (fibπ y) (pairfull x hx y hy ne) hw
    refine mem_rs.mpr ⟨a, (mem_filter.mp ha).1, b, (mem_filter.mp hb).1, ?_, e⟩
    rintro rfl
    exact ne ((fibπ x a ha).symm.trans (fibπ y a hb))
  have TG₀ : ∀ w : G, π w ∈ T → w ∈ G₀ := by
    intro w hw
    obtain ⟨c, hc, e⟩ : ∃ c, c ∈ G₀ ∧ π c = π w := by
      rcases mem_union.mp hw with h | h
      · obtain ⟨x, hx, y, hy, e⟩ := mem_add.mp h
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
        exact ⟨a + b, G₀.add_mem (mem_filter.mp ha).2 (mem_filter.mp hb).2, by rw [map_add, e]⟩
      · obtain ⟨x, hx, y, hy, e⟩ := mem_add.mp h
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
        exact ⟨a + b, index_two_add h2 (mem_filter.mp ha).2 (mem_filter.mp hb).2,
          by rw [map_add, e]⟩
    have := G₀.add_mem (HG₀ (mk_eq_iff.mp e)) hc
    rwa [sub_add_cancel] at this
  -- roots of the diagonal cosets
  have hch : ∀ γ ∈ D, ∃ x ∈ Abar, x + x = γ := by
    intro γ hγ
    obtain ⟨hT', hR'⟩ := mem_sdiff.mp hγ
    rcases mem_union.mp hT' with h | h
    · obtain ⟨x, hx, y, hy, e⟩ := mem_add.mp h
      by_cases hxy : x = y
      · subst hxy; exact ⟨x, UbA hx, e⟩
      · exact absurd (mem_union_left _ (mem_rs.mpr ⟨x, hx, y, hy, hxy, e⟩)) hR'
    · obtain ⟨x, hx, y, hy, e⟩ := mem_add.mp h
      by_cases hxy : x = y
      · subst hxy; exact ⟨x, VbA hx, e⟩
      · exact absurd (mem_union_right _ (mem_rs.mpr ⟨x, hx, y, hy, hxy, e⟩)) hR'
  choose! f hf using hch
  set Xd := D.image f with hXd
  have finj : Set.InjOn f D := by
    intro γ hγ δ hδ e
    have h1 := (hf γ hγ).2
    have h2' := (hf δ hδ).2
    rw [e] at h1
    exact h1.symm.trans h2'
  have hXdcard : #Xd = #D := card_image_of_injOn finj
  have XdA : Xd ⊆ Abar := by
    intro x hx
    obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hx
    exact (hf γ hγ).1
  have XdD : ∀ x ∈ Xd, x + x ∈ D := by
    intro x hx
    obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hx
    rw [(hf γ hγ).2]; exact hγ
  have Xdinj : ∀ x ∈ Xd, ∀ y ∈ Xd, x + x = y + y → x = y := by
    intro x hx y hy e
    obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hx
    obtain ⟨δ, hδ, rfl⟩ := mem_image.mp hy
    rw [(hf γ hγ).2, (hf δ hδ).2] at e
    rw [e]
  have hDR : #D + #R = #T := card_sdiff_add_card_eq_card RT
  -- counting
  set E1 := (rs A).filter (fun w => π w ∈ R) with hE1
  set E2 := Xd.biUnion (fun x => rs (fib x)) with hE2
  have cE1 : #E1 = k * #R := by
    rw [card_eq_sum_card_fiberwise (s := E1) (f := π) (t := R) (fun w hw => (mem_filter.mp hw).2),
      sum_const_nat (m := k), mul_comm]
    intro γ hγ
    obtain ⟨g₀, rfl⟩ := QuotientAddGroup.mk'_surjective H γ
    have : E1.filter (fun w => π w = π g₀) = K.image (g₀ + ·) := by
      ext w
      rw [mem_coset hK g₀ w, mem_filter, mem_filter]
      constructor
      · exact fun h => h.2
      · intro e
        exact ⟨⟨Rfull _ hγ w e, by rw [e]; exact hγ⟩, e⟩
    rw [this, card_coset]
  have cE2 : #E2 = ∑ x ∈ Xd, #(rs (fib x)) := by
    apply card_biUnion
    intro x hx y hy hxy
    rw [Function.onFun, disjoint_left]
    intro w hw hw'
    exact hxy (Xdinj x hx y hy ((rsπ x w hw).symm.trans (rsπ y w hw')))
  have ZS : Z ⊆ rs A := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
    exact mem_rs.mpr ⟨a, (mem_filter.mp ha).1, b, (mem_filter.mp hb).1,
      fun e => (mem_filter.mp hb).2 (e ▸ (mem_filter.mp ha).2), rfl⟩
  have E2S : E2 ⊆ rs A := biUnion_subset.mpr fun x _ => rs_mono (filter_subset _ _)
  have E2T : ∀ w ∈ E2, ∃ x ∈ Xd, π w = x + x := by
    intro w hw
    obtain ⟨x, hx, hw'⟩ := mem_biUnion.mp hw
    exact ⟨x, hx, rsπ x w hw'⟩
  have disj1 : Disjoint Z E1 := by
    rw [disjoint_left]
    intro w hw hw'
    exact Zout w hw (TG₀ w (RT (mem_filter.mp hw').2))
  have disj2 : Disjoint Z E2 := by
    rw [disjoint_left]
    intro w hw hw'
    obtain ⟨x, hx, e⟩ := E2T w hw'
    exact Zout w hw (TG₀ w (e ▸ (mem_sdiff.mp (XdD x hx)).1))
  have disj3 : Disjoint E1 E2 := by
    rw [disjoint_left]
    intro w hw hw'
    obtain ⟨x, hx, e⟩ := E2T w hw'
    exact (mem_sdiff.mp (XdD x hx)).2 (e ▸ (mem_filter.mp hw).2)
  have hcount : #Z + #E1 + #E2 ≤ #(rs A) := by
    rw [← card_union_of_disjoint disj1,
      ← card_union_of_disjoint (disjoint_union_left.mpr ⟨disj2, disj3⟩)]
    exact card_le_card (union_subset (union_subset ZS (filter_subset _ _)) E2S)
  -- one fibre
  have hPH : P H := hsub H (by rw [cH, hG]; omega)
  have fibcoset : ∀ x ∈ Abar, ∃ a₀, ∀ y ∈ fib x, y - a₀ ∈ H := by
    intro x hx
    obtain ⟨a₀, ha₀⟩ := fibne x hx
    exact ⟨a₀, fun y hy => mk_eq_iff.mp ((fibπ x a₀ ha₀).trans (fibπ x y hy).symm)⟩
  have hw2 : ∀ x ∈ Abar, u k #(fib x) ≤ #(rs (fib x)) + 2 := by
    intro x hx
    obtain ⟨a₀, h⟩ := fibcoset x hx
    have := P_sub hPH h (fibne x hx)
    rwa [cH] at this
  have hrk : ∀ x ∈ Xd, #(rs (fib x)) ≤ k := fun x _ => fibre_le hK (rsπ x)
  have hσa : ∀ x ∈ Abar, u2 ≤ 2 * (q - 1) * k + u k #(fib x) := by
    intro x hx
    apply u_two_mul_add kpos kN (card_pos.mpr (fibne x hx))
    have h1 := sum_erase_add Abar (fun z => #(fib z)) hx
    have : ∑ z ∈ Abar.erase x, #(fib z) ≤ (q - 1) * k := by
      calc ∑ z ∈ Abar.erase x, #(fib z) ≤ ∑ z ∈ Abar.erase x, k := sum_le_sum (fun z _ => hfk z)
        _ = (q - 1) * k := by rw [sum_const_nat (fun _ _ => rfl), card_erase_of_mem hx, hAq]
    omega
  have half : ∀ x ∈ Abar, k < 2 * #(fib x) → u k #(fib x) = k :=
    fun x _ h => u_eq_of_half kpos h (hfk x)
  have hcase : (∀ x ∈ Xd, u k #(fib x) ≤ #(rs (fib x)) + 1 ∧
      (k < 2 * #(fib x) → k ≤ #(rs (fib x)) + 1)) ∨
      (1 ≤ #(K.filter fun g => g + g = 0) ∧ 3 * #(K.filter fun g => g + g = 0) ≤ k ∧
        (2 ∣ k → 2 ≤ #(K.filter fun g => g + g = 0)) ∧ ∀ x ∈ Xd,
        u k #(fib x) ≤ #(rs (fib x)) + 2 ∧ (k < 2 * #(fib x) → k ≤ #(rs (fib x)) + 2) ∧
        (#(rs (fib x)) < k → k ≤ #(K.filter fun g => g + g = 0) + 2 * (k - #(fib x)))) := by
    by_cases hk2 : ∃ i, k = 2 ^ i
    · left
      obtain ⟨i, hi⟩ := hk2
      intro x hx
      have h1 : u k #(fib x) ≤ #(rs (fib x)) + 1 := by
        obtain ⟨a₀, h⟩ := fibcoset x (XdA hx)
        obtain ⟨X', e1, e2, -⟩ := sub_copy h
        have := two_group_u H (cH.trans hi) X'
          (card_pos.mp (e1 ▸ card_pos.mpr (fibne x (XdA hx))))
        rwa [e1, e2, cH] at this
      exact ⟨h1, fun h => (half x (XdA hx) h) ▸ h1⟩
    · right
      obtain ⟨t1, teven, t3⟩ := torsion_facts hK
      refine ⟨t1, t3 hk2, teven, fun x hx => ⟨hw2 x (XdA hx),
        fun h => (half x (XdA hx) h) ▸ hw2 x (XdA hx), fun hlt => ?_⟩⟩
      obtain ⟨g₀, hg₀⟩ := QuotientAddGroup.mk'_surjective H (x + x)
      have : ¬ (K.image (g₀ + ·) ⊆ rs (fib x)) := fun hs => by
        have := card_le_card hs
        rw [card_coset] at this
        omega
      obtain ⟨w, hw, hw'⟩ := not_subset.mp this
      have hπw := (mem_coset hK g₀ w).mp hw
      have := fibre_pairing hK (fibπ x) (z := w) (by rw [hπw, hg₀]) hw'
      have := hfk x
      omega
  have hXdj : #Xd ≤ (#T - q) + 2 := by omega
  have acc := accounting Abar Xd XdA (fun x => #(fib x)) (fun x => #(rs (fib x)))
    (fun x => u k #(fib x)) k q m (#T - q) #(K.filter fun g => g + g = 0) u2 kpos hAq
    (fun x _ => hfk x) hsum he hXdj hrk hU2 hσa hσb (fun _ _ => u_ge kpos) hcase
  have hsr := sum_tsub_add (s := Xd) (f := fun x => #(rs (fib x))) (k := k) hrk
  have e3 : k * #R + #Xd * k = (q - 1) * k + k + k * (#T - q) := by
    have : #R + #Xd = q + (#T - q) := by omega
    calc k * #R + #Xd * k = k * (#R + #Xd) := by ring
      _ = k * q + k * (#T - q) := by rw [this, mul_add]
      _ = (q - 1) * k + k + k * (#T - q) := by rw [mul_comm k q, eq2]
  have e4 : (2 * q - 1) * k = 2 * ((q - 1) * k) + k := by
    have : 2 * q - 1 = 2 * (q - 1) + 1 := by omega
    rw [this]; ring
  rw [cE1, cE2] at hcount
  omega

/-- For a group of even order, P follows from P for all smaller subgroups and all smaller subgroups of quotients. -/
theorem index_two_step [Finite G] (hev : 2 ∣ Nat.card G)
    (hsub : ∀ H : AddSubgroup G, Nat.card H < Nat.card G → P H)
    (hquo : ∀ (K : AddSubgroup G) (H : AddSubgroup (G ⧸ K)), Nat.card H < Nat.card G → P H) :
    P G := by
  obtain ⟨G₀, h2, hc⟩ := exists_index_two hev
  set N := Nat.card G₀ with hN
  have hG : Nat.card G = 2 * N := by omega
  have Npos : 0 < N := Nat.card_pos
  have hP0 : P G₀ := hsub G₀ (by omega)
  intro A hA
  rw [hG]
  by_cases hV : A.filter (· ∉ G₀) = ∅
  · have := P_sub hP0 (x := 0) (fun y hy => by
      by_contra h
      have : y ∈ A.filter (· ∉ G₀) := mem_filter.mpr ⟨hy, by simpa using h⟩
      rw [hV] at this; simp at this) hA
    exact (u_dvd Npos (Dvd.intro_left 2 rfl)).trans this
  obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.mpr hV
  have hvG : v ∉ G₀ := (mem_filter.mp hv).2
  by_cases hU : A.filter (· ∈ G₀) = ∅
  · have := P_sub hP0 (x := v) (fun y hy => by
      have : y ∉ G₀ := fun h => by
        have : y ∈ A.filter (· ∈ G₀) := mem_filter.mpr ⟨hy, h⟩
        rw [hU] at this; simp at this
      exact index_two_sub h2 this hvG) hA
    exact (u_dvd Npos (Dvd.intro_left 2 rfl)).trans this
  by_cases hle : #(A.filter (· ∉ G₀)) ≤ #(A.filter (· ∈ G₀))
  · exact core h2 rfl hG hsub hquo A (nonempty_iff_ne_empty.mpr hU) ⟨v, hv⟩ hle
  · set A' := A.image (· + -v) with hA'
    have key : ∀ a, a + -v ∈ G₀ ↔ a ∉ G₀ := by
      intro a
      rw [AddSubgroup.add_mem_iff_of_index_two h2, AddSubgroup.neg_mem_iff]
      tauto
    have inj : Function.Injective (· + -v : G → G) := add_left_injective _
    have cU' : #(A'.filter (· ∈ G₀)) = #(A.filter (· ∉ G₀)) := by
      rw [hA', filter_image, card_image_of_injective _ inj]
      congr 1; ext a; simp only [mem_filter, key]
    have cV' : #(A'.filter (· ∉ G₀)) = #(A.filter (· ∈ G₀)) := by
      rw [hA', filter_image, card_image_of_injective _ inj]
      congr 1; ext a; simp only [mem_filter, key, not_not]
    have ne1 : (A'.filter (· ∈ G₀)).Nonempty := card_pos.mp (cU' ▸ card_pos.mpr ⟨v, hv⟩)
    have ne2 : (A'.filter (· ∉ G₀)).Nonempty :=
      card_pos.mp (cV' ▸ card_pos.mpr (nonempty_iff_ne_empty.mpr hU))
    have := core h2 rfl hG hsub hquo A' ne1 ne2 (by omega)
    rwa [hA', card_image_of_injective _ inj, card_rs_translate] at this

end Plagne
