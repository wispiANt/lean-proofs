module

public import OrdinaryDiversity.ShadowStepAssembly
public import OrdinaryDiversity.Moments

@[expose] public section

open Finset Matrix
namespace FranklWang.Slice
variable {α : Type} [DecidableEq α] [Fintype α] {k m : ℕ} {v : Vec α k}
variable {b c : ℝ} {h : α → ℝ}

omit [DecidableEq α] in
private theorem miss_count (hk : 1 ≤ k) (hn : k ≤ m) :
    ((m-1).choose k : ℝ) = (1-(k:ℝ)/m)*m.choose k := by
  have e := Nat.choose_succ_succ (m-1) (k-1)
  simp only [Nat.succ_eq_add_one,Nat.sub_add_cancel (hk.trans hn),Nat.sub_add_cancel hk] at e
  have a : (m.choose k:ℝ) = ((m-1).choose (k-1) : ℝ) + (m-1).choose k := by exact_mod_cast e
  rw [choose_one hk hn] at a
  linarith

theorem avg_point_moment (hk : 1 ≤ k) (hn : k < Fintype.card α)
    (hv : ∑ A, v A = b*(Fintype.card α).choose k)
    (hh : ∀ i, v ⬝ᵥ point k i = (b+(1-(k:ℝ)/Fintype.card α)*h i)*
      (Fintype.card α-1).choose (k-1)) (i : α) :
    moment (avg (k+1) v) (point (k+1) i) =
    b - (1-Replay.nextProb (Fintype.card α) k)*(b-Replay.prob (Fintype.card α) k*h i) := by
  have e : v ⬝ᵥ avoidVec {i} k =
      (b-Replay.prob (Fintype.card α) k*h i)*(Fintype.card α-1).choose k := by
    rw [avoid_one,hv,hh,choose_one hk hn.le,miss_count hk hn.le]
    unfold Replay.prob
    ring
  have he := avg_avoid_one (show k ≤ k+1 by omega) i e
  rw [avoid_one,avg_total (show k ≤ k+1 by omega) hv,miss_count (by omega) hn,
    Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one] at he
  rw [moment,div_eq_iff (by exact_mod_cast (Nat.choose_pos hn).ne')]
  unfold Replay.nextProb
  linarith only [he]

omit [DecidableEq α] in
private theorem moment_sub (f g z : Vec α k) :
    moment (f-g) z = moment f z - moment g z := by
  rw [moment,sub_dotProduct,sub_div]
  rfl

omit [DecidableEq α] in
private theorem moment_symm (f g : Vec α k) : moment f g = moment g f := by
  rw [moment,moment,dotProduct_comm]

open ShadowStep

theorem projected_layer (α : Type) [DecidableEq α] [Fintype α] (k : ℕ) : LayerEstimate α k := by
  intro v g b c h hk hn hb hb' hbc hv hg hd hvg he he' hh
  let m := Fintype.card α
  let a := extension g h m b
  let f := g - avg (k+1) v
  let R := moment f f
  change 2*k ≤ Fintype.card α at hn
  have ht : k < Fintype.card α := by omega
  have hgg := self_indicator ht hg he'
  have hvv := self_indicator ht.le hv he
  have hav := moment_avg (show k ≤ k+1 by omega) ht hv hg hvg he
  have hfg : moment f g = c-b := by unfold f; rw [moment_sub,hgg,hav]
  have hrel : moment v v - moment (avg (k+1) v) (avg (k+1) v) = c-b-R := by
    unfold R f
    rw [moment_sub,moment_symm g,moment_symm (avg (k+1) v) (g-avg (k+1) v),
      moment_sub,moment_sub,hav,hvv,hgg,moment_symm g,hav]
    ring
  have hh' : ∀ i, v ⬝ᵥ point k i =
      (b+(1-(k:ℝ)/Fintype.card α)*h i)*(Fintype.card α-1).choose (k-1) := hh
  have h0 := centered_total rfl (by omega) ht he hh'
  have spec := layer_energy rfl hk hn he hh' hv hd hrel
  have hm : 1 < (Fintype.card α : ℝ) := by exact_mod_cast (show 1 < Fintype.card α by omega)
  refine ⟨a,R,_,input_of_moments (X := point (k+1))
    (F := univ) (w := fun _ => 1/((Fintype.card α).choose (k+1):ℝ))
    (f := f) (g := g) (Replay.slice_params hk hn) (by simp)
    hb' (sub_nonneg.mpr hbc) (by linarith)
    (fun i _ => extension_nonneg (by omega) ht hv hg hvg he hh' i)
    (extension_total rfl ht he' h0) h0 spec hm (fun _ _ => by positivity)
    (pair_moment _ _) ?_ ?_ ?_ ?_ ?_⟩
  · rw [pair_moment,hfg]
  · rw [pair_moment,hgg]; ring
  · intro i _
    rw [pair_moment]
    unfold f
    rw [moment_sub,next_point rfl ht g h b,avg_point_moment (by omega) ht he hh']
    unfold a m
    ring
  · intro i _
    rw [pair_moment]
    exact next_point rfl ht g h b i
  · intro i _ j _
    have eq := point_gram_avg rfl (show 2 ≤ k+1 by omega) (show k+1 ≤ Fintype.card α from ht) i j
    rw [Nat.cast_add,Nat.cast_one] at eq
    exact eq

end FranklWang.Slice
