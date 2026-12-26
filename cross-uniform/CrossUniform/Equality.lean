module

public import CrossUniform.Rate
public import CrossUniform.Product
public import CrossUniform.Main

@[expose] public section

open Finset
namespace CrossUniform
open Orders
variable {n M N s r k t u : ℕ} {P Q : ℕ → Fin n} {A : Family n}
    {I : Code M → Code N → ℤ} {X Y F : Point n}

theorem Frame.membership (fr : Frame M N P Q) (ha : Shifted A) (hu : A ⊆ layer n k)
    (hf : F.card = k) :
    request (ground M P) (ground N Q) A (ground M P \ F) (F ∩ ground N Q) ↔ F ∈ A := by
  refine ⟨fun h => ?_,fun h => ⟨_,h,Subset.rfl,Subset.rfl⟩⟩
  obtain ⟨G,hg,h1,h2⟩ := fr.exact_request ha hu h (by rw [← hf];exact fr.balance F)
  have he := fr.decode F
  rw [h1,h2,fr.decode] at he
  exact he ▸ hg

theorem Frame.extremes (fr : Frame M N P Q) (ha : Shifted A) (hu : A ⊆ layer n k)
    (hm : M = t+2*s) (hk : k = t+s+r)
    (hi : Last M N P Q s r (request (ground M P) (ground N Q) A) I)
    (htight : ∀ o ∈ space M, ∀ p ∈ space N, -1 ≤ I o p ∧ I o p ≤ 1) (hf : F.card = k) :
    ((ground M P \ F).card < s → F ∈ A) ∧ (F ∈ A → (ground M P \ F).card ≤ s+1) := by
  let X := ground M P \ F
  let Y := F ∩ ground N Q
  let i := (X.card:ℤ)-s
  obtain ⟨o,ho,hx,_⟩ := realize fr.left X X Subset.rfl sdiff_subset
  obtain ⟨p,hp,hy,_⟩ := realize fr.right Y Y Subset.rfl inter_subset_right
  have hg : Genuine M N s r i := fr.genuine hm hk hf
  have he := hi o ho p hp i
  have e1 : ask s i = X.card := by unfold ask i;omega
  have e2 : ask r i = Y.card := by
    have h : X.card+F.card = M+Y.card := fr.balance F
    unfold ask i;omega
  rw [passes,and_iff_right hg.hi,and_iff_right hg.hi',e1,e2,hx,hy] at he
  have eq : i ≤ I o p ↔ F ∈ A := he.trans (fr.membership ha hu hf)
  have := htight o ho p hp
  change (X.card < s → F ∈ A) ∧ (F ∈ A → X.card ≤ s+1)
  rw [← eq]
  unfold i
  omega

theorem Frame.independent (fr : Frame M N P Q)
    (strict : 0 < r → rate t u s r*(r*(r+1 : ℚ)) < ((N:ℚ)-r)*(N-r-1))
    {y : ℤ} (he : TightLayer M N s r P Q (rate t u s r) A y)
    (hx : Seed (ground M P) (ask s (1-y)) X) :
    ConstantOn N Q (request (ground M P) (ground N Q) A X) (ask r (1-y)) := by
  obtain ⟨o,ho,h,_⟩ := realize fr.left X X Subset.rfl hx.1
  rw [hx.2] at h
  by_contra hn
  rw [← h] at hn
  obtain ⟨hr,_,hr',_⟩ := he.1 o ho hn
  exact (strict hr).ne hr'

def Deletions (J K : Point n) (A : Family n) (r : ℕ) (X : Point n) :=
  ∃ Y, Seed K (r+1) Y ∧ request J K A X Y

theorem Frame.classify (fr : Frame M N P Q) (hn : N = u+2*r) (hu : 1 ≤ u)
    (strict : 0 < r → rate t u s r*(r*(r+1 : ℚ)) < ((N:ℚ)-r)*(N-r-1))
    (he : TightLayer M N s r P Q (rate t u s r) A 0) :
    TightForm M s P (rate t u s r) (s+1) (Deletions (ground M P) (ground N Q) A r) := by
  let E := Deletions (ground M P) (ground N Q) A r
  let D := request (ground M P) (ground N Q) A
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (space N).card by rw [space_size];exact Nat.factorial_pos _)
  let V := pref N Q p (N-r)
  have hv : V ⊆ ground N Q := by
    rw [ground,← pref_full _ _ p hp];exact pref_mono p hp (Nat.sub_le _ _) le_rfl
  have ev : V.card = N-r := pref_card fr.right p hp _ (Nat.sub_le _ _)
  have h0 := he.2 p hp
  have e1 : ask s (1-0) = s+1 := by unfold ask;omega
  have e2 : ask r (1-0) = r+1 := by unfold ask;omega
  rw [e1,e2,show ask r 0 = r by unfold ask;omega] at h0
  have iff' (X : Point n) (hx : Seed (ground M P) (s+1) X) :
      E X ↔ outer D (r+1) V X := by
    constructor
    · rintro ⟨Y,hY,h⟩
      obtain ⟨Z,hz,heq⟩ := exists_subset_card_eq (show r+1 ≤ V.card by omega)
      have hi := fr.independent strict he (X := X) (by rwa [e1])
      rw [e2] at hi
      exact ⟨Z,hz,heq,hi Y Z hY ⟨hz.trans hv,heq⟩ h⟩
    · rintro ⟨Y,hY,hc,h⟩
      exact ⟨Y,⟨hY.trans hv,hc⟩,h⟩
  intro hnc
  have hnc' : ¬ ConstantOn M P (outer D (r+1) V) (s+1) := by
    intro h
    apply hnc
    exact fun X Y hx hy he => (iff' Y hy).mpr (h X Y hx hy ((iff' X hx).mp he))
  obtain ⟨h1,h2,h3,h4⟩ := h0 hnc'
  refine ⟨h1,h2,h3,fun _ => ?_⟩
  rcases h4 rfl with h|h
  · exact Or.inl fun X hx => (iff' X hx).trans (h X hx)
  · exact Or.inr fun X hx => (iff' X hx).trans (h X hx)

theorem Frame.lift_deletions (fr : Frame M N P Q) (ha : Shifted A) (hu : A ⊆ layer n k)
    (hm : M = t+2*s) (hk : k = t+s+r)
    (strict : 0 < r → rate t u s r*(r*(r+1 : ℚ)) < ((N:ℚ)-r)*(N-r-1))
    (tight : ∀ y, Genuine M N s r y → TightLayer M N s r P Q (rate t u s r) A y)
    (ht : 1 ≤ t) (hn : u+2*r = N) (hu' : 1 ≤ u)
    (hf : F.card = k) (hx : s ≤ (ground M P \ F).card)
    (he : Seed (ground M P) (s+1) X) (hsub : ground M P \ F ⊆ X)
    (hd : Deletions (ground M P) (ground N Q) A r X) : F ∈ A := by
  obtain ⟨Y,hy,h⟩ := hd
  have hle := (card_le_card hsub).trans_eq he.2
  have hb := fr.balance F
  let i : ℤ := ((ground M P \ F).card : ℤ)-s
  have hi : 0 ≤ i ∧ i ≤ 1 := by unfold i;omega
  have hg : Genuine M N s r (1-i) := by
    constructor <;> try unfold ask
    all_goals omega
  have hxc : (ground M P \ F).card = ask s (1-(1-i)) := by unfold ask i;omega
  have hyc : (F ∩ ground N Q).card = ask r (1-(1-i)) := by unfold ask i;omega
  have ind := fr.independent strict (tight _ hg) (X := ground M P \ F) ⟨sdiff_subset,hxc⟩
  obtain ⟨V,hv,hvc⟩ := exists_subset_card_eq
    (show ask r (1-(1-i)) ≤ Y.card by rw [hy.2];unfold ask;omega)
  obtain ⟨G,hG,h1,h2⟩ := h
  apply (fr.membership ha hu hf).mp
  exact ind V _ ⟨hv.trans hy.1,hvc⟩ ⟨inter_subset_right,hyc⟩
    ⟨G,hG,hsub.trans h1,hv.trans h2⟩

theorem model_test {J : Point n} {j : ℕ} (hj : J.card = t+2*j) (hf : F.card = k) :
    F ∈ model k t j J ↔ (J \ F).card ≤ j := by
  rw [model,mem_filter,mem_layer,and_iff_right hf]
  have h := card_sdiff_add_card_inter J F
  rw [inter_comm] at h
  omega

theorem Frame.recover (fr : Frame M N P Q) (ha : Shifted A) (hu : A ⊆ layer n k)
    (hm : M = t+2*s) (hn : N = u+2*r) (sp : Split n k t s r u)
    (ht : 1 ≤ t) (htk : t ≤ k) (hpar : 2*k < n+t)
    (hx : ¬(t = 1 ∧ n = 2*k)) (he : A.card = C n k t)
    (hi : Last M N P Q s r (request (ground M P) (ground N Q) A) I)
    (htight : ∀ o ∈ space M, ∀ p ∈ space N, -1 ≤ I o p ∧ I o p ≤ 1)
    (tight : ∀ y, Genuine M N s r y → TightLayer M N s r P Q (rate t u s r) A y) :
    ∃ (j : ℕ) (S : Point n), optimal n k t j ∧ S.card = t+2*j ∧ A = model k t j S := by
  let J := ground M P
  let K := ground N Q
  let E := Deletions J K A r
  have hk := sp.rank
  have hJ : J.card = t+2*s := (ground_card fr.left).trans hm
  have opt := sp.opt ht
  have size := optimal_size ht htk hpar opt hJ
  have strict := (sp.blocks ht hx fr hm hn).2.2
  have hg : Genuine M N s r 0 := by
    constructor <;> try unfold ask
    all_goals omega
  have cls := fr.classify hn sp.pos strict (tight 0 hg)
  have extm := fun F => fr.extremes ha hu hm hk hi htight (F := F)
  have lift := fun F X => fr.lift_deletions ha hu hm hk strict tight ht hn.symm sp.pos (F := F) (X := X)
  by_cases eq : A = model k t s J
  · exact ⟨s,J,opt,hJ,eq⟩
  have notsub : ¬ A ⊆ model k t s J := fun h => eq (eq_of_subset_of_card_le h (by omega))
  obtain ⟨G,hG,hbad⟩ := not_subset.mp notsub
  have gc := mem_layer.mp (hu hG)
  have g1 : (J \ G).card = s+1 := by
    rw [model_test hJ gc] at hbad
    have upper : (J \ G).card ≤ s+1 := (extm G gc).2 hG
    omega
  have eg : E (J \ G) := by
    have bal : (J \ G).card + G.card = M + (G ∩ K).card := fr.balance G
    exact ⟨_,⟨inter_subset_right,by omega⟩,G,hG,Subset.rfl,Subset.rfl⟩
  have p0 : P 0 ∈ J := mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩
  have nostar : ¬ (∀ X, Seed J (s+1) X → P 0 ∈ X → E X) := by
    intro star
    apply eq
    symm
    apply eq_of_subset_of_card_le _ (by omega)
    intro F hf
    have fc := mem_layer.mp (mem_filter.mp hf).1
    have fl := (model_test hJ fc).mp hf
    by_cases low : (J \ F).card < s
    · exact (extm F fc).1 low
    obtain ⟨X,hx,hs,he⟩ := exists_subsuperset_card_eq (insert_subset p0 (show J \ F ⊆ J from sdiff_subset))
      (show (insert (P 0) (J \ F)).card ≤ s+1 by
        exact (card_insert_le _ _).trans (by omega)) (by omega)
    exact lift F X fc (Nat.le_of_not_lt low) ⟨hs,he⟩ ((subset_insert _ _).trans hx)
      (star _ ⟨hs,he⟩ (hx (mem_insert_self _ _)))
  have nc : ¬ ConstantOn M P E (s+1) := fun h => nostar
    (fun X hX _ => h _ X ⟨sdiff_subset,g1⟩ hX eg)
  obtain ⟨hs,_,hcrit,shape⟩ := cls nc
  rcases shape rfl with star|pair
  · exact (nostar fun X hX => (star X hX).mpr).elim
  let Z : Point n := {P 0,P 1}
  have p1 : P 1 ∈ J := mem_image.mpr ⟨1,mem_range.mpr (by omega),rfl⟩
  have hne : P 0 ≠ P 1 := fun h => by have := fr.left 0 (by omega) 1 (by omega) h;omega
  have zc : Z.card = 2 := by simp [Z,hne]
  have zs : Z ⊆ J := insert_subset p0 (singleton_subset_iff.mpr p1)
  have jc : (J \ Z).card = t+2*(s-1) := by rw [card_sdiff_of_subset zs];omega
  have ot := sp.tie ht hs hm hcrit
  refine ⟨s-1,J \ Z,ot,jc,?_⟩
  symm
  apply eq_of_subset_of_card_le _ (by rw [optimal_size ht htk hpar ot jc,he])
  intro F hf
  have fc := mem_layer.mp (mem_filter.mp hf).1
  have fl := (model_test jc fc).mp hf
  by_cases low : (J \ F).card < s
  · exact (extm F fc).1 low
  have es : (J \ Z) \ F = (J \ F) \ Z := by ext; simp;tauto
  rw [es] at fl
  have hu' := card_sdiff_add_card (J \ F) Z
  obtain ⟨X,hx,hs,he⟩ := exists_subsuperset_card_eq
    (union_subset (show J \ F ⊆ J from sdiff_subset) zs)
    (show ((J \ F) ∪ Z).card ≤ s+1 by omega) (by omega)
  have sub : Z ⊆ X := subset_union_right.trans hx
  exact lift F X fc (Nat.le_of_not_lt low) ⟨hs,he⟩ (subset_union_left.trans hx)
    ((pair X ⟨hs,he⟩).mpr ⟨sub (by simp [Z]),sub (by simp [Z])⟩)

end CrossUniform
