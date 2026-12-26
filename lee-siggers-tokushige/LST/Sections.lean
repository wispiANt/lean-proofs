module

public import LST.Jump
public import LST.Cube

@[expose] public section

namespace LST
open Finset
noncomputable section
variable {n t : ℕ} {A B : Family (n+1)} {a : Point n}

def Shifted {m : ℕ} (C : Family m) : Prop :=
  ∀ b ∈ C, ∀ i j : Fin m, i < j → i ∉ b → j ∈ b → insert i (b.erase j) ∈ C

def incl (a : Point n) : Point (n+1) := a.map Fin.castSuccEmb

def lower (A : Family (n+1)) : Family n := univ.filter fun a => incl a ∈ A

def upper (A : Family (n+1)) : Family n :=
  univ.filter fun a => insert (Fin.last n) (incl a) ∈ A

@[simp] theorem mem_lower : a ∈ lower A ↔ incl a ∈ A := by simp [lower]
@[simp] theorem mem_upper : a ∈ upper A ↔ insert (Fin.last n) (incl a) ∈ A := by simp [upper]
@[simp] theorem incl_mem {i : Fin n} : i.castSucc ∈ incl a ↔ i ∈ a := by
  exact mem_map' Fin.castSuccEmb
@[simp] theorem incl_last (a : Point n) : Fin.last n ∉ incl a := by
  simp [incl,mem_map,Fin.castSucc_ne_last]
@[simp] theorem incl_card (a : Point n) : (incl a).card = a.card := card_map _

theorem incl_rep {b : Point (n+1)} (h : Fin.last n ∉ b) : ∃ a : Point n, incl a = b := by
  refine ⟨univ.filter fun i : Fin n => i.castSucc ∈ b, ?_⟩
  ext i
  induction i using Fin.lastCases with
  | last => simp [h]
  | cast i => simp

theorem section_cases (b : Point (n+1)) :
    ∃ a : Point n, b = incl a ∨ b = insert (Fin.last n) (incl a) := by
  by_cases e : Fin.last n ∈ b
  · obtain ⟨a,ha⟩ := incl_rep (notMem_erase (Fin.last n) b)
    exact ⟨a, Or.inr (by rw [ha,insert_erase e])⟩
  · obtain ⟨a,ha⟩ := incl_rep e
    exact ⟨a,Or.inl ha.symm⟩

theorem μ_step (p : ℝ) (A : Family (n+1)) :
    μ p A = (1-p)*μ p (lower A) + p*μ p (upper A) := by
  let s : Point (n+1) := (univ : Point (n+1)).erase (Fin.last n)
  have hi : Fin.last n ∉ s := notMem_erase _ _
  have card : s.card = n := by simp [s,card_erase_of_mem]
  have part (C : Family (n+1)) : mass p s C = μ p (lower C) := by
    unfold mass μ
    rw [← sum_filter,card]
    symm
    refine sum_bij (fun a _ => incl a) ?_ ?_ ?_ (by simp)
    · intro a ha
      simp only [mem_filter, mem_powerset, mem_lower.mp ha, and_true]
      exact fun i h => mem_erase.mpr ⟨fun e => incl_last a (e ▸ h), mem_univ _⟩
    · intro a _ b _ e
      exact map_inj.mp e
    · intro b h
      obtain ⟨hb,hc⟩ := mem_filter.mp h
      obtain ⟨a,rfl⟩ := incl_rep (fun e => hi (mem_powerset.mp hb e))
      exact ⟨a,mem_lower.mpr hc,rfl⟩
  have hu : lower (on (Fin.last n) A) = upper A := by ext; simp
  have su : insert (Fin.last n) s = univ := insert_erase (mem_univ _)
  have eq := mass_step hi p A
  rwa [su, mass_univ, part, part, hu] at eq

theorem Increasing.sections (h : Increasing A) :
    Increasing (lower A) ∧ Increasing (upper A) ∧ lower A ⊆ upper A := by
  refine ⟨?_,?_,?_⟩
  · intro a ha b hb
    exact mem_lower.mpr (h _ (mem_lower.mp ha) _ (map_subset_map.mpr hb))
  · intro a ha b hb
    exact mem_upper.mpr (h _ (mem_upper.mp ha) _ (insert_subset_insert _ (map_subset_map.mpr hb)))
  · exact fun a ha => mem_upper.mpr (h _ (mem_lower.mp ha) _ (subset_insert _ _))

theorem Shifted.extends_sections (h : Shifted A) : Extends (lower A) (upper A) := by
  intro a ha i hi
  have e := h _ (mem_upper.mp ha) i.castSucc (Fin.last n) (Fin.castSucc_lt_last i)
    (by simp [Fin.castSucc_ne_last,hi]) (mem_insert_self _ _)
  rw [erase_insert (incl_last a)] at e
  rw [mem_lower, incl, map_insert]
  exact e

theorem Cross.sections (h : Cross t A B) :
    Cross t (lower A) (upper B) ∧ Cross t (upper A) (lower B) := by
  constructor
  · intro a ha b hb
    have e := h _ (mem_lower.mp ha) _ (mem_upper.mp hb)
    rw [inter_insert_of_notMem (incl_last a)] at e
    simpa only [incl, ← map_inter,card_map] using e
  · intro a ha b hb
    have e := h _ (mem_upper.mp ha) _ (mem_lower.mp hb)
    rw [insert_inter_of_notMem (incl_last b)] at e
    simpa only [incl, ← map_inter,card_map] using e

theorem sections_threshold {k : ℕ} (hl : lower A = threshold n (k+1))
    (hu : upper A = threshold n k) : A = threshold (n+1) (k+1) := by
  ext b
  obtain ⟨a,rfl|rfl⟩ := section_cases b
  · rw [← mem_lower,hl,mem_threshold,mem_threshold,incl_card]
  · rw [← mem_upper,hu,mem_threshold,mem_threshold,card_insert_of_notMem (incl_last _),
      incl_card,Nat.add_le_add_iff_right]

theorem Shifted.sections (h : Shifted A) : Shifted (lower A) ∧ Shifted (upper A) := by
  have eq (a : Point n) (i j : Fin n) :
      incl (insert i (a.erase j)) = insert i.castSucc ((incl a).erase j.castSucc) := by
    ext k
    induction k using Fin.lastCases with
    | last => simp [Ne.symm (Fin.castSucc_ne_last i)]
    | cast k => simp
  constructor
  · intro a ha i j hij hi hj
    rw [mem_lower,eq]
    exact h _ (mem_lower.mp ha) _ _ (Fin.castSucc_lt_castSucc_iff.mpr hij)
      (by simpa) (by simpa)
  · intro a ha i j hij hi hj
    rw [mem_upper,eq,insert_comm]
    have e := h _ (mem_upper.mp ha) i.castSucc j.castSucc
      (Fin.castSucc_lt_castSucc_iff.mpr hij)
      (by simp [Fin.castSucc_ne_last,hi]) (by simp [hj])
    rwa [erase_insert_of_ne (Ne.symm (Fin.castSucc_ne_last j))] at e

theorem section_jump {p : ℝ} (hp : 0 < p) (hq : p < 1) (hs : Shifted A)
    (ha : Increasing A) (hne : ∅ ∉ A) (k : ℕ) (hk : 0 < k) :
    let L := fun (B C : Family n) =>
      ((n:ℝ)+1-k)*p*μ p C - (k:ℝ)*(1-p)*μ p B
    L (lower A) (upper A) ≤ L (threshold n (k+1)) (threshold n k) ∧
    (L (lower A) (upper A) = L (threshold n (k+1)) (threshold n k) →
      ∃ j, A = threshold (n+1) (j+1)) := by
  have e := jump hp hq hs.extends_sections (by simpa [incl]) ha.sections.2.1 k hk
  refine ⟨e.1, fun he => ?_⟩
  obtain ⟨j,h₁,h₂⟩ := e.2 he
  exact ⟨j,sections_threshold h₂ h₁⟩
end
end LST
