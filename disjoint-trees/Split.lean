module
public import Gluing
public import Indices
public import Insertion

@[expose] public noncomputable section
namespace Shore
open Set Module exteriorPower
attribute [local instance] words
variable {F V X : Type*} [Field F] [AddCommGroup V] [Module F V]
  {n p q : ℕ} (e : Basis (Fin (n+1)) F V) (i : Fin (n+1))

def pool (i : Fin (n+1)) (p : ℕ) := (Finset.univ.erase i).powersetCard p

lemma pool_card : (pool i p).card = n.choose p := by
  simp [pool,Finset.card_erase_of_mem]

def hit (W : Submodule F (⋀[F]^p V)) (s : Finset (Fin (n+1))) :=
  ∃ I ∈ good e i W, I.val = s

lemma hit_mono {L R : Submodule F (⋀[F]^p V)} (h : L ≤ R) (s : Finset (Fin (n+1))) :
    hit e i L s → hit e i R s := by
  rintro ⟨I,⟨hi,hk⟩,rfl⟩
  exact ⟨I,⟨pivots_mono _ _ (sup_le_sup h le_rfl) hi,hk⟩,rfl⟩

open Classical in
lemma hit_card (W : Submodule F (⋀[F]^p V)) :
    ((pool i p).filter (hit e i W)).card = finrank F (W.map (mark e p i)) := by
  rw [← good_rank e i W,Set.ncard_eq_toFinset_card']
  symm
  apply Finset.card_bij (fun I _ => I.val)
  · intro I hI
    have h := Set.mem_toFinset.mp hI
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_,I.property⟩,I,h,rfl⟩
    exact fun a ha => Finset.mem_erase.mpr
      ⟨fun he => good_avoids e i h (he ▸ ha),Finset.mem_univ _⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro s hs
    obtain ⟨I,hI,eI⟩ := (Finset.mem_filter.mp hs).2
    exact ⟨I,Set.mem_toFinset.mpr hI,eI⟩

variable [DecidableEq X]
def loss (n p r : ℕ) : ℚ := ((n.choose p : ℚ) - r) / n.choose p

open Classical in
lemma mean_loss (W : Submodule F (⋀[F]^p V)) :
    mean (pool i p) (fun s => if ¬hit e i W s then 1 else 0) =
      loss n p (finrank F (W.map (mark e p i))) := by
  unfold mean loss
  rw [Finset.sum_boole,pool_card]
  have h := (pool i p).card_filter_add_card_filter_not (hit e i W)
  rw [hit_card,pool_card] at h
  congr 1
  rw [eq_sub_iff_add_eq, ← Nat.cast_add, add_comm,h]

lemma sum_loss (s : List X) (x : X) (W : Set X → Submodule F (⋀[F]^p V)) :
    (∑ l : OrderWord s, loss n p (finrank F ((W (before l.val x)).map (mark e p i)))) =
    mean (pool i p) (fun I => (failures s x (fun U => hit e i (W U) I) : ℚ)) := by
  classical
  simp_rw [← mean_loss e i]
  unfold mean failures
  simp_rw [div_eq_mul_inv,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [← Finset.sum_mul,Finset.sum_comm]

def sumLoss (s : List X) (x : X) (W : Set X → Submodule F (⋀[F]^p V)) :=
  ∑ l : OrderWord s, loss n p (finrank F ((W (before l.val x)).map (mark e p i)))

theorem rank_split_orders (s : List X) (hs : s.Nodup) (x : X) (hx : x ∈ s)
    (L : Set X → Submodule F (⋀[F]^p V)) (R : Set X → Submodule F (⋀[F]^q V))
    (S : Set X → Submodule F (⋀[F]^(p+q) V))
    (hl : Monotone L) (hr : Monotone R) (hu : Monotone S) (hn : p+q ≤ n)
    (glue : ∀ U V' : Set X, Disjoint U V' →
      ∀ a ∈ L U, ∀ b ∈ R V', wedge F V p q a b ∈ S (U ∪ V')) :
    sumLoss e i s x S ≤ sumLoss e i s x L + sumLoss e i s x R := by
  classical
  unfold sumLoss
  rw [sum_loss,sum_loss,sum_loss]
  apply split_indices (by simpa [Finset.card_erase_of_mem] using hn)
  intro I _ J _ hd
  rw [← Nat.cast_add,Nat.cast_le]
  apply failures_split hs hx
  · exact fun _ _ h => hit_mono e i (hl h) I
  · exact fun _ _ h => hit_mono e i (hr h) J
  · exact fun _ _ h => hit_mono e i (hu h) _
  · rintro U V' h ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨_,good_union e i (glue U V' h) ha hb hd,
      powersetCard.coe_disjUnion.trans (Finset.disjUnion_eq_union _ _ _)⟩

end Shore
