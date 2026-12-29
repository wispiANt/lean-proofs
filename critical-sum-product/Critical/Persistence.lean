module
public import Critical.Exponent
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree Critical.Cert CrossMany
namespace Critical.Face
variable {s r t k d : ℕ} {e : Fin s ↪ Fin r} {p : Fin r → ℝ} {a : ℕ → Fin r → ℝ}
    {P : Data r} {X : ℕ → Data r}

theorem eventual_binary (h : Support e p) (hs : 3 ≤ s) (b : Phase (p ∘ e) t d)
    (u : Approach t p a X) (z : Tendsto X atTop (𝓝 P)) :
    ∀ᶠ n in atTop, Binary (X n) d := by
  have hr : 3 ≤ r := hs.trans (by simpa using Fintype.card_le_of_embedding e)
  obtain ⟨x,hx,w⟩ := eventually_good h hs u.lim u.valid
  obtain ⟨ε,δ,he,hd,g⟩ := uniform_round hr hx
  obtain ⟨v,f,_⟩ := limit_profile h u z
  let j : Fin s := ⟨0,by omega⟩
  let i := e j
  let m := fun q : Fin r → ℝ => (ε^(1/(1-q i)))^(r-1)
  have q : 0 < 1-p i := (h.rows.omit j).1
  have y : Tendsto (fun n => m (a n)) atTop (𝓝 (m p)) :=
    (tendsto_const_nhds.rpow (tendsto_const_nhds.div (tendsto_const_nhds.sub
      (tendsto_pi_nhds.mp u.lim i)) q.ne') (Or.inl he.ne')).pow _
  have l : 0 < m p := by unfold m; positivity
  have c (A : PointSet d) : ∀ᶠ n in atTop, X n d i A < ε ∨ 1-X n d i A < m (a n) := by
    have r' := cell_lim z i A
    rcases (show P d i A = 0 ∨ P d i A = 1 from b _ v f j A) with e'|e'
    · rw [e'] at r'
      exact (r'.eventually (gt_mem_nhds he)).mono fun _ e => Or.inl e
    rw [e'] at r'
    exact ((tendsto_const_nhds.sub r').eventually_lt y (by linarith : 1-(1:ℝ) < m p)).mono
      fun _ e => Or.inr e
  filter_upwards [w,eventually_all.mpr c] with n hn cn
  by_contra nn
  obtain ⟨η,_,d'⟩ := g _ (u.valid n) hn
  obtain ⟨A,hA,hx⟩ := maximizer_witness (u.valid n) hd d' (u.adm n) (u.opt n) nn
  have a' := prod_le_prod₀ (s := univ.erase i) (fun _ _ => rpow_nonneg he.le (1/(1-a n i)))
    (fun k _ => rpow_le_rpow he.le (hx k).1 (one_div_pos.mpr ((u.valid n).omit i).1).le)
  rw [prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at a'
  exact ((cn (A i)).resolve_left (hx i).1.not_gt).not_ge
    (a'.trans (section_reverse (u.valid n) (u.adm n) hA i))

theorem persistence (h : Support e p) (hs : 3 ≤ s) (b : Phase (p ∘ e) t d) :
    ∀ᶠ q in 𝓝 p, Parameters q → Phase q t d := by
  by_contra v
  obtain ⟨a,l,g⟩ := exists_seq_forall_of_frequently (not_eventually.mp v)
  unfold Phase at g
  push Not at g
  choose X u f w using fun n => (g n).2
  have r' : Approach t p a X := ⟨fun n => (g n).1,l,u,f⟩
  obtain ⟨Q,_,j,m,z⟩ := (isCompact_Icc (a := (0:Data r)) (b := 1)).tendsto_subseq
    (x := X) (fun n => (u n).cube)
  obtain ⟨n,y⟩ := (eventual_binary h hs b (r'.subseq m) z).exists
  exact w (j n) y
end Critical.Face
