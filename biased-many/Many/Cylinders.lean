module

public import Many.First
public import Many.WalkRates

@[expose] public section

open Finset
open scoped Classical
namespace EF.Tail
open Weighted
variable {n r t i j k a : ℕ} {w p : ℝ} {G : Family n}

noncomputable def cell (G : Family n) (r t i : ℕ) : Family n :=
  univ.filter fun X => First r t i X ∧ X ∩ front n (t+r*i) ∈ G
@[simp] theorem mem_cell {X : PointSet n} : X ∈ cell G r t i ↔ First r t i X ∧ X ∩ front n (t+r*i) ∈ G := by simp [cell]
noncomputable def top (w : ℝ) (n r t i : ℕ) :=
  (1+w)^(n-(t+r*i))*((t+r*i).choose i * w^i)

theorem top_le (hw : 0 < w) (i : ℕ) : top w n r t i ≤ single w r n t i := by
  unfold top single
  rw [Nat.sub_add_eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact single_le_sum (f := fun j => ((t+r*i).choose j:ℝ)*w^j)
    (fun _ _ => by positivity) (by simp)

theorem cell_union (hr : 0 < r) (I : Finset ℕ) :
    weight w (I.biUnion (cell G r t)) = ∑ j ∈ I, weight w (cell G r t j) := by
  unfold weight
  exact sum_biUnion fun i _ j _ ne => disjoint_left.mpr fun _ h g =>
    ne ((mem_cell.mp h).1.unique (mem_cell.mp g).1 hr)

theorem cell_loss (hp : 1/2 < p) (hu : p < 1) (hc : 5 ≤ r*(1-p)) (hr : 0 < r)
    (hs : Right G) (hb : UnionBound (n-t) (fun _ : Fin r => G))
    (hn : t ≤ n) (hk : i < j) {Y : PointSet n} (hy : Y ∈ G) (fy : First r t j Y) :
    weight (odds p) (G ∩ cell G r t i) ≤
      weight (odds p) (cell G r t i) * (12/100)^((Y ∩ front n (t+r*i)).card-i) := by
  let U := front n (t+r*i)
  let E := (cell G r t i) ∩ U.powerset
  let s := (Y ∩ U).card-i
  let W := walk Uᶜ (r/2) ((r-r/2)*s)
  have hw : 0 < odds p := div_pos (by linarith) (by linarith)
  have whole : cell G r t i = box U E Uᶜ.powerset := by
    ext X
    rw [mem_box]
    constructor
    · intro h
      exact ⟨mem_inter.mpr ⟨mem_cell.mpr ⟨(mem_cell.mp h).1.restrict
        (by change X ∩ U = X ∩ U ∩ U; simp),by simpa [U] using (mem_cell.mp h).2⟩,mem_powerset.mpr inter_subset_right⟩,
        mem_powerset.mpr (fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2)⟩
    · intro h
      exact mem_cell.mpr ⟨(mem_cell.mp (mem_inter.mp h.1).1).1.restrict
        (by change X ∩ U ∩ U = X ∩ U; simp),by simpa [U] using (mem_cell.mp (mem_inter.mp h.1).1).2⟩
  have sub : G ∩ cell G r t i ⊆ box U E W := by
    intro X hx
    obtain ⟨h,g⟩ := mem_inter.mp hx
    exact mem_box.mpr ⟨(mem_box.mp (whole ▸ g : X ∈ box U E Uᶜ.powerset)).1,
      first_walk hs hb hn h hy (Nat.div_le_self r 2) (mem_cell.mp g).1 fy hr hk⟩
  apply (mono hw sub).trans
  have se : E ⊆ U.powerset := inter_subset_right
  rw [box_weight _ se (show W ⊆ Uᶜ.powerset from fun _ h => mem_powerset.mpr (mem_walk.mp h).1),
    whole,box_weight _ se (Subset.refl _),weight_power,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (nonneg hw _)
  obtain ⟨step,sm⟩ := half_rate hp hu hc
  apply (walk_bound hw (by linarith) step Uᶜ ((r-r/2)*s)).trans
  rw [pow_mul]
  have h : 0 < 1-85/100*(1-p) := by linarith
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) sm s) (by positivity)

theorem slice_bound (hp : 1/2 < p) (hu : p < 1) (hc : 5 ≤ r*(1-p))
    (hi : t+r*(i+a) ≤ n) (h : ∀ X ∈ G, (X ∩ front n (t+r*i)).card = i+a ∧
      X \ front n (t+r*i) ∈ walk (front n (t+r*i))ᶜ r (r*a)) :
    weight (odds p) G ≤ top (odds p) n r t (i+a)*(9/8)^a := by
  let U := front n (t+r*i)
  let w := odds p
  have hw : 0 < w := div_pos (by linarith) (by linarith)
  have hU : U.card = t+r*i := front_card ((Nat.add_le_add_left
    (Nat.mul_le_mul_left r (Nat.le_add_right i a)) t).trans hi)
  have sub : G ⊆ box U (U.powersetCard (i+a)) (walk Uᶜ r (r*a)) :=
    fun X hx => mem_box.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,(h X hx).1⟩,(h X hx).2⟩
  apply (mono hw sub).trans
  rw [box_weight _ (fun X h => mem_powerset.mpr (mem_powersetCard.mp h).1)
    (fun X h => mem_powerset.mpr (mem_walk.mp h).1),layer_weight,hU]
  obtain ⟨b,hb,step,rate⟩ := full_rate hp hu hc
  apply le_trans (mul_le_mul_of_nonneg_left (walk_bound hw hb step Uᶜ (r*a)) (by positivity))
  have e : n-(t+r*i) = n-(t+r*(i+a))+r*a := by rw [Nat.mul_add] at hi ⊢; omega
  have l : ((t+r*i).choose (i+a):ℝ) ≤ (t+r*(i+a)).choose (i+a) := by
    exact_mod_cast Nat.choose_le_choose (i+a) (by rw [Nat.mul_add]; omega : t+r*i ≤ t+r*(i+a))
  rw [card_compl,Fintype.card_fin,hU,e,pow_add (1+w),pow_mul (1+w),pow_mul b]
  unfold top
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) rate a) (by change 0 ≤ (1+w)^_ * (_ * w^_); positivity))
  rw [mul_pow]
  change _ ≤ (1+w)^_ * (_ * w^_) * ((b^r)^a*((1+w)^r)^a)
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l
    (by positivity : 0 ≤ w^(i+a))) (by positivity)) (le_of_eq (by ring))
end EF.Tail
