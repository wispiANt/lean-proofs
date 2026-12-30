module
public import HY.StationaryMove
public import HY.Vertex

@[expose] public section
noncomputable section
namespace HenningYeo.Prices.Stationary
open Finset Classical
variable {α : Type*} [DecidableEq α] {V T e f : Finset α} {E : Finset (Finset α)}
  {x : α} {m : α × α}

theorem both_nonneg (a b j k : ℕ) : 0 ≤ bothPrice a b j k := by
  unfold bothPrice
  dsimp only
  split_ifs <;> decide

theorem idx_label (s : State V E T) (hx : x ∈ V) {F : Finset (Finset α)}
    (sub : F ⊆ star E x) (size : F.card ≤ 1) : idx T F ∈ 0 :: labels := by
  rcases List.mem_cons.mp (idx_active s hx sub size) with eq|mem
  · simp [eq]
  exact List.mem_cons.mpr (.inr (active_iff.mp mem).1)

theorem charge_split (s : State V E T) (hx : x ∈ V) (hm : m ∈ hops V E T x) :
    charge E T x m =
    (∑ e ∈ losses E x m, downPrice (side T x) (profile E T x) (mult T e)) +
    (∑ f ∈ gains E x m, upPrice (side T x) (profile E T x) (mult T f)) +
    ∑ e ∈ losses E x m, ∑ f ∈ gains E x m,
      bothPrice (side T x) (profile E T x) (mult T e) (mult T f) := by
  obtain ⟨d,u,b⟩ := move_zero _ (side_mem T x) _ (s.spec hx).1
  have l := loss_card s hm
  have g := gain_card s hm
  rw [collapse l T _ d,collapse g T _ u]
  have inner : ∀ e ∈ losses E x m, (∑ f ∈ gains E x m,
      bothPrice (side T x) (profile E T x) (mult T e) (mult T f)) =
      bothPrice (side T x) (profile E T x) (mult T e) (idx T (gains E x m)) := by
    intro e he
    have lab := mult_label s.five s.opt (mem_filter.mp (mem_filter.mp he).1).1
    exact collapse g T _ (b _ (List.mem_cons.mpr (.inr lab))).1
  rw [sum_congr rfl inner,collapse l T
    (fun j => bothPrice (side T x) (profile E T x) j (idx T (gains E x m)))
    (b _ (idx_label s hx (filter_subset _ _) g)).2]
  rfl

theorem sum_events {β γ : Type*} (H : Finset β) (F : Finset γ)
    (p : β → γ → Prop) [∀ m, DecidablePred (p m)] [∀ e, DecidablePred (fun m => p m e)]
    (w : γ → ℤ) : (∑ m ∈ H, ∑ e ∈ F.filter (p m), w e) =
      ∑ e ∈ F, ((H.filter (fun m => p m e)).card : ℤ) * w e := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]

theorem sum_joint {β γ : Type*} (H : Finset β) (F : Finset γ)
    (p q : β → γ → Prop) [∀ m, DecidablePred (p m)] [∀ e, DecidablePred (fun m => p m e)]
    [∀ m, DecidablePred (q m)] [∀ e, DecidablePred (fun m => q m e)]
    (w : γ → γ → ℤ) :
    (∑ m ∈ H, ∑ e ∈ F.filter (p m), ∑ f ∈ F.filter (q m), w e f) =
    ∑ e ∈ F, ∑ f ∈ F, ((((H.filter fun m => p m e).filter fun m => q m f).card : ℤ) * w e f) := by
  simp only [sum_filter (s := F) (p := p _)]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_filter]
  exact sum_events _ _ q (w e)

theorem erase_rate (s : State V E T) (hx : x ∈ V) (he : e ∈ star E x) (w : ℕ → ℤ) :
    (∑ f ∈ (star E x).erase e, w (mult T f)) =
    (labels.map fun k => ((freq (profile E T x) k : ℤ) -
      if k = mult T e then 1 else 0) * w k).sum := by
  have full := profile_sum s hx w
  rw [← add_sum_erase _ _ he] at full
  have lab := mult_label s.five s.opt (mem_filter.mp he).1
  simp only [labels,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at *
  simp only [List.mem_cons,List.not_mem_nil,or_false] at lab
  rcases lab with h|h|h|h|h <;> simp [h,sub_mul] at full ⊢ <;> omega

theorem joint_bound (s : State V E T) (hx : x ∈ V) (he : e ∈ star E x) (a b : ℕ) :
    (∑ f ∈ star E x, (((((hops V E T x).filter fun m => fall m e).filter
      fun m => rise m f).card : ℤ) * bothPrice a b (mult T e) (mult T f))) ≤
    (departures E T x e : ℤ) *
      (labels.map fun k => ((freq (profile E T x) k : ℤ) -
        if k = mult T e then 1 else 0) * bothPrice a b (mult T e) k).sum := by
  have emp : (((hops V E T x).filter fun m => fall m e).filter fun m => rise m e) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun m hm => ?_
    obtain ⟨h,d⟩ := mem_filter.mp hm
    exact d.1 (mem_filter.mp h).2.1
  rw [← erase_rate s hx he (bothPrice a b (mult T e)),← add_sum_erase _ _ he,emp,card_empty,
      Nat.cast_zero,zero_mul,zero_add,Finset.mul_sum]
  exact sum_le_sum fun f hf => mul_le_mul_of_nonneg_right
    (Int.ofNat_le.mpr (joint_card s he (mem_erase.mp hf).2)) (both_nonneg ..)

theorem charge_le_fee (s : State V E T) (hx : x ∈ V) :
    (∑ m ∈ hops V E T x, charge E T x m) ≤ ∑ e ∈ star E x, fee E T x e := by
  rw [sum_congr rfl (fun m hm => charge_split s hx hm),sum_add_distrib,sum_add_distrib]
  unfold losses gains
  rw [sum_events _ _ fall (fun e => downPrice (side T x) (profile E T x) (mult T e)),
      sum_events _ _ rise (fun e => upPrice (side T x) (profile E T x) (mult T e)),
      sum_joint _ _ fall rise (fun e f => bothPrice (side T x) (profile E T x)
        (mult T e) (mult T f)),← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  rw [departures_card s he,arrivals_card s he,Nat.cast_mul]
  apply le_trans (add_le_add_right (joint_bound s hx he (side T x) (profile E T x)) _)
  by_cases xt : x ∈ T <;> simp [side,fee,rate,xt,departures,arrivals]

end HenningYeo.Prices.Stationary
