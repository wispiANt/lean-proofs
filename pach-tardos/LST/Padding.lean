module

public import LST.ShiftReduction

@[expose] public section

open Finset
namespace LST
variable {n t r : ℕ} {A B : Family n} {p : ℝ}

def proj (a : Point (n+1)) : Point n := univ.filter fun i : Fin n => i.castSucc ∈ a

def pad (A : Family n) : Family (n+1) := univ.filter fun a => proj a ∈ A

@[simp] theorem mem_pad {a : Point (n+1)} : a ∈ pad A ↔ proj a ∈ A := by simp [pad]

@[simp] theorem proj_incl (a : Point n) : proj (incl a) = a := by ext; simp [proj]

@[simp] theorem proj_last (a : Point (n+1)) :
    proj (insert (Fin.last n) a) = proj a := by ext; simp [proj, Fin.castSucc_ne_last]

@[simp] theorem pad_lower (A : Family n) : lower (pad A) = A := by ext; simp
@[simp] theorem pad_upper (A : Family n) : upper (pad A) = A := by ext; simp

theorem μ_pad (p : ℝ) (A : Family n) : μ p (pad A) = μ p A := by
  rw [μ_step,pad_lower,pad_upper]
  ring

theorem Cross.pad_pair (h : Cross t A B) : Cross t (pad A) (pad B) := by
  intro a ha b hb
  have e := h _ (mem_pad.mp ha) _ (mem_pad.mp hb)
  rw [← incl_card] at e
  refine e.trans (card_le_card ?_)
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  change j.castSucc ∈ a ∩ b
  simpa [proj] using hj

theorem pad_model {I : Point (n+1)} (ht : 1 ≤ t) (hI : I.card = t+2*r)
    (ha : pad A = block t r I) : Fin.last n ∉ I := by
  intro hi
  have hc : (I.erase (Fin.last n)).card = t+2*r-1 := by rw [card_erase_of_mem hi,hI]
  obtain ⟨a,_,hsub,he⟩ := exists_subsuperset_card_eq (empty_subset (I.erase (Fin.last n)))
    (show (∅ : Point (n+1)).card ≤ t+r-1 by simp) (by omega)
  have hn : Fin.last n ∉ a := fun e => notMem_erase _ _ (hsub e)
  have hsub' := hsub.trans (erase_subset _ _)
  have hm : insert (Fin.last n) a ∈ pad A := by
    rw [ha,mem_block,inter_eq_left.mpr (insert_subset hi hsub'),
      card_insert_of_notMem hn,he]
    omega
  have hma : a ∈ pad A := by simpa using hm
  rw [ha,mem_block,inter_eq_left.mpr hsub',he] at hma
  omega

theorem unpad (ht : 1 ≤ t) (h : Common t r (pad A) (pad B)) : Common t r A B := by
  obtain ⟨I,hI,ha,hb⟩ := h
  obtain ⟨J,rfl⟩ := incl_rep (pad_model ht hI ha)
  have e : lower (block t r (incl J)) = block t r J := by
    ext a
    rw [mem_lower,mem_block,mem_block]
    simp only [incl, ← map_inter,card_map]
  exact ⟨J,by simpa using hI,by rw [← pad_lower A,ha,e],by rw [← pad_lower B,hb,e]⟩

def Conclusion (t r : ℕ) (p : ℝ) (A B : Family n) : Prop :=
    μ p A * μ p B ≤ G p t r ^ 2 ∧
    (μ p A * μ p B = G p t r ^ 2 → ∃ j, Wins p t j ∧ Common t j A B)

theorem descend (ht : 1 ≤ t) (h : Conclusion t r p (pad A) (pad B)) : Conclusion t r p A B := by
  unfold Conclusion at *
  rw [μ_pad,μ_pad] at h
  refine ⟨h.1,fun e => ?_⟩
  obtain ⟨j,hj,hc⟩ := h.2 e
  exact ⟨j,hj,unpad ht hc⟩

theorem Increasing.pad_inc (h : Increasing A) : Increasing (pad A) := by
  intro a ha b hab
  rw [mem_pad] at ha ⊢
  apply h _ ha
  intro i hi
  simp only [proj,mem_filter,mem_univ,true_and] at hi ⊢
  exact hab hi

theorem Shifted.pad_shift (hs : Shifted A) (ha : Increasing A) : Shifted (pad A) := by
  intro a h i j hij hi hj
  rw [mem_pad] at h ⊢
  induction i using Fin.lastCases with
  | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      apply ha _ h
      intro k hk
      simp only [proj,mem_filter,mem_univ,true_and] at hk ⊢
      exact mem_insert_of_mem (mem_erase.mpr ⟨Fin.castSucc_ne_last _,hk⟩)
    | cast j =>
      have e : proj (insert i.castSucc (a.erase j.castSucc)) = insert i ((proj a).erase j) := by
        ext; simp [proj]
      rw [e]
      exact hs _ h i j (Fin.castSucc_lt_castSucc_iff.mp hij)
        (by simpa [proj]) (by simpa [proj])

theorem pad_nonempty (h : A.Nonempty) : (pad A).Nonempty := by
  obtain ⟨a,ha⟩ := h
  exact ⟨incl a, by simpa⟩

/-- Choose the larger tied index, with a strict upper endpoint. -/
def LastWin (p : ℝ) (t s : ℕ) : Prop :=
  Wins p t s ∧ p*(t+2*(s:ℝ)+1) < s+1

theorem last_win (hq : p < 1/2) (h : Wins p t r) :
    ∃ s, LastWin p t s ∧ (s = r ∨ s = r+1) := by
  rcases h.2.eq_or_lt with e|e
  · refine ⟨r+1, ⟨⟨?_,?_⟩,?_⟩,Or.inr rfl⟩ <;> push_cast <;> linarith
  exact ⟨r,⟨h,e⟩,Or.inl rfl⟩

def LargeShifted : Prop :=
  ∀ (n t r : ℕ) (p : ℝ), 2 ≤ t → t+2*r ≤ n → 0 < p → p < 1/2 → LastWin p t r →
  ∀ A B : Family n, A.Nonempty → B.Nonempty → Increasing A → Increasing B →
    Shifted A → Shifted B → Cross t A B → Conclusion t r p A B

theorem reduce_large (core : LargeShifted) : MainStatement := by
  apply reduce_shifted
  intro n t r p ht _ hp hq hr A B an bn ha hb sa sb h
  obtain ⟨s,hs,_⟩ := last_win hq hr
  have ht' : 1 ≤ t := by omega
  change Conclusion t r p A B
  unfold Conclusion
  rw [← (wins_eq hp hq ht' hr).mpr hs.1]
  suffices ∀ d m : ℕ, t+2*s ≤ m+d → ∀ A B : Family m, A.Nonempty → B.Nonempty →
      Increasing A → Increasing B → Shifted A → Shifted B → Cross t A B →
      Conclusion t s p A B from
    this (t+2*s) n (by omega) A B an bn ha hb sa sb h
  intro d
  induction d with
  | zero =>
    intro m hm
    exact core m t s p ht hm hp hq hs
  | succ d ih =>
    intro m hm C D cn dn hc hd sc sd hcd
    exact descend ht' (ih (m+1) (by omega) (pad C) (pad D) (pad_nonempty cn) (pad_nonempty dn)
      hc.pad_inc hd.pad_inc (sc.pad_shift hc) (sd.pad_shift hd) hcd.pad_pair)
end LST
