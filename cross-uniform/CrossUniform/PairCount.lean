module

public import CrossUniform.Reverse
public import CrossUniform.Witness

@[expose] public section

open Finset
namespace CrossUniform
open Orders

variable {n M N a b : ℕ} {P Q : ℕ → Fin n}

open Classical in
noncomputable def pairCount (J K : Point n) (a b : ℕ) (D : Point n → Point n → Prop) :=
  (((J.powersetCard a) ×ˢ (K.powersetCard b)).filter (fun p => D p.1 p.2)).card

theorem sum_hit (U : Family n) (D : Point n → Prop) [DecidablePred D] :
    ∑ X ∈ U, hit D X = ((U.filter D).card:ℚ) := by
  classical
  have he : ∀ X, hit D X = if D X then (1:ℚ) else 0 := by
    intro X
    unfold hit
    split <;> rfl
  simp only [he,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem mean_uniform (hl : Distinct M P) (ha : a ≤ M) (f : Point n → ℚ) :
    mean M (fun o => f (pref M P o a)) * M.choose a =
      ∑ X ∈ (ground M P).powersetCard a, f X := by
  classical
  let U := (ground M P).powersetCard a
  have he (o : Code M) (ho : o ∈ space M) :
      f (pref M P o a) = ∑ X ∈ U, f X * test M P (fun Y => Y = X) a o := by
    have hu : pref M P o a ∈ U := mem_powersetCard.mpr
      ⟨by rw [ground,← pref_full _ _ o ho];exact pref_mono o ho ha le_rfl,pref_card hl o ho a ha⟩
    simp [test,hit,hu]
  rw [mean_congr he]
  have aux (X : Point n) (hx : X ∈ U) :
      mean M (test M P (fun Y => Y = X) a) * M.choose a = 1 := by
    rw [mean_test hl _ _ ha,density_count hl]
    unfold count
    have aux (d : DecidablePred (fun Y => Y = X)) :
        ((@Finset.filter _ (fun Y => Y = X) d U).card:ℚ) = 1 := by
      have hh : @Finset.filter _ (fun Y => Y = X) d U = {X} := by ext; simp; grind
      rw [hh,card_singleton,Nat.cast_one]
    exact aux _
  have comm : mean M (fun o => ∑ X ∈ U, f X * test M P (fun Y => Y = X) a o) =
      ∑ X ∈ U, f X * mean M (test M P (fun Y => Y = X) a) := by
    simp only [mean,div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [sum_comm]
  rw [comm,Finset.sum_mul]
  exact sum_congr rfl fun X hx => by rw [mul_assoc,aux X hx,mul_one]

theorem pair_density (fr : Frame M N P Q) (ha : a ≤ M) (hb : b ≤ N)
    (D : Point n → Point n → Prop) :
    joint M N (fun o => test N Q (D (pref M P o a)) b) *
      (M.choose a * (N.choose b:ℚ)) = pairCount (ground M P) (ground N Q) a b D := by
  classical
  let f (X : Point n) := mean N (test N Q (D X) b)
  change mean M (fun o => f (pref M P o a)) * _ = _
  rw [← mul_assoc,mean_uniform fr.left ha f,Finset.sum_mul]
  have hh (X : Point n) : f X * N.choose b =
      ∑ Y ∈ (ground N Q).powersetCard b, hit (D X) Y := mean_uniform fr.right hb (hit (D X))
  simp only [hh]
  rw [← sum_product']
  unfold pairCount
  simp only [hit,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

variable {A B : Family n} {k t s r : ℕ}

def atRank (J : Point n) (A : Family n) (s : ℕ) (i : ℤ) :=
  A.filter fun F => ((J \ F).card : ℤ) = s+i

theorem Frame.decode (fr : Frame M N P Q) (F : Point n) :
    base (ground M P) (ground M P \ F) (F ∩ ground N Q) = F := by
  rw [base,Finset.sdiff_sdiff_self_left,inter_comm (ground M P),← inter_union_distrib_left,
    fr.cover,inter_univ]

theorem Frame.rank_count (fr : Frame M N P Q) (ha : Shifted A) (hu : A ⊆ layer n k)
    (hm : M = t+2*s) (hk : k = t+s+r) {i : ℤ}
    (hi : 0 ≤ (s:ℤ)+i) (hi' : 0 ≤ (r:ℤ)+i) :
    (atRank (ground M P) A s i).card =
      pairCount (ground M P) (ground N Q) (ask s i) (ask r i)
        (request (ground M P) (ground N Q) A) := by
  classical
  let J := ground M P
  let K := ground N Q
  unfold pairCount
  apply card_bij (fun F _ => (J \ F,F ∩ K))
  · intro F hf
    obtain ⟨hF,hc⟩ := mem_filter.mp hf
    have hb := fr.balance F
    rw [mem_layer.mp (hu hF)] at hb
    have he : (J \ F).card = ask s i := by unfold J ask; omega
    have he' : (F ∩ K).card = ask r i := by unfold K ask; omega
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset,he⟩,
      mem_powersetCard.mpr ⟨inter_subset_right,he'⟩⟩,F,hF,Subset.rfl,Subset.rfl⟩
  · intro F _ G _ he
    have hh := congrArg (fun p : Point n × Point n => base J p.1 p.2) he
    simpa only [J,K,fr.decode] using hh
  · rintro ⟨X,Y⟩ hh
    obtain ⟨hm',hreq⟩ := mem_filter.mp hh
    obtain ⟨hx,hy⟩ := mem_product.mp hm'
    have ex : X.card = ask s i := (mem_powersetCard.mp hx).2
    have ey : Y.card = ask r i := (mem_powersetCard.mp hy).2
    obtain ⟨F,hf,hx',hy'⟩ := fr.exact_request ha hu hreq (by
      change X.card+k = M+Y.card; unfold ask at *;omega)
    change X = _ at hx'
    change Y = _ at hy'
    refine ⟨F,mem_filter.mpr ⟨hf,?_⟩,Prod.ext hx'.symm hy'.symm⟩
    rw [← hx',ex]
    unfold ask;omega

def both (D : Point n → Point n → Prop) (a b : ℕ) (X Y : Point n) :=
  covered a (outer D b Y) X

theorem Frame.dual_count (fr : Frame M N P Q) (ha : Shifted A) (hc : admissible k t A B)
    (hm : M = t+2*s) (hk : k = t+s+r) {y : ℤ}
    (hi : 0 ≤ (s:ℤ)+y) (hi' : 0 ≤ (r:ℤ)+y)
    (hs : ask s y ≤ M) (hr : ask r y ≤ N) :
    (atRank (ground M P) B s y).card +
      pairCount (ground M P) (ground N Q) (M-ask s y) (N-ask r y)
        (both (request (ground M P) (ground N Q) A) (ask s (1-y)) (ask r (1-y))) ≤
      M.choose (ask s y) * N.choose (ask r y) := by
  classical
  let J := ground M P
  let K := ground N Q
  let D := request J K A
  let H := both D (ask s (1-y)) (ask r (1-y))
  let U := (J.powersetCard (M-ask s y)) ×ˢ (K.powersetCard (N-ask r y))
  let f (G : Point n) := (G ∩ J,K \ G)
  have inj : Function.Injective f := by
    intro G G' he
    have aux (F : Point n) : (f F).1 ∪ (K \ (f F).2) = F := by
      simp only [f,Finset.sdiff_sdiff_self_left,inter_comm K F,← inter_union_distrib_left,J,K,
        fr.cover,inter_univ]
    exact (aux G).symm.trans ((congrArg (fun p : Point n × Point n => p.1 ∪ (K \ p.2)) he).trans
      (aux G'))
  have hsub : (atRank J B s y).image f ⊆ U.filter (fun p => ¬ H p.1 p.2) := by
    intro p hp
    obtain ⟨G,hg,rfl⟩ := mem_image.mp hp
    obtain ⟨hG,he⟩ := mem_filter.mp hg
    have h1 := card_sdiff_add_card_inter J G
    rw [inter_comm,show J.card = M from ground_card fr.left] at h1
    have h2 := card_sdiff_add_card_inter K G
    rw [inter_comm,show K.card = N from ground_card fr.right] at h2
    have h3 : (G ∩ J).card + (G ∩ K).card = k := (fr.parts G).trans (mem_layer.mp (hc.2.1 hG))
    change ((J \ G).card : ℤ) = s+y at he
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,?_⟩,
      mem_powersetCard.mpr ⟨sdiff_subset,?_⟩⟩,?_⟩
    · change (G ∩ J).card = M-ask s y; unfold ask;omega
    · change (K \ G).card = N-ask r y; unfold ask;omega
    · rintro ⟨X,hx,hxc,Y,hy,hyc,hreq⟩
      exact fr.forbid ha hc hk hm hG y he hx hy hxc hyc hreq
  have hle := card_le_card hsub
  rw [card_image_of_injective _ inj] at hle
  have hh := card_filter_add_card_filter_not (s := U) (fun p => H p.1 p.2)
  have hu : U.card = M.choose (ask s y)*N.choose (ask r y) := by
    unfold U J K
    rw [card_product,card_powersetCard,card_powersetCard,ground_card fr.left,
      ground_card fr.right,Nat.choose_symm hs,Nat.choose_symm hr]
  change (atRank J B s y).card + (U.filter (fun p => H p.1 p.2)).card ≤ _
  rw [Nat.add_comm,← hu,← hh]
  exact Nat.add_le_add_left hle _

end CrossUniform
