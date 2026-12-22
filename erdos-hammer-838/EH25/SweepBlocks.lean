module

public import EH25.SweepArity

/-! Read a word from consecutive complete blocks, one position per block. -/

@[expose] public section
namespace EH25.SweepOnline
variable {B X C : Type}

def subwords : List B → List (List B)
  | [] => [[]]
  | b::w => subwords w ++ (subwords w).map (List.cons b)

theorem subwords_mem {v w : List B} (s : v.Sublist w) : v ∈ subwords w := by
  induction s with
  | slnil => simp [subwords]
  | cons _ _ ih => exact List.mem_append_left _ ih
  | cons_cons _ _ ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

theorem flatten_sub {ys zs : List (List X)} (s : ys.Sublist zs) :
    ys.flatten.Sublist zs.flatten := by
  induction s with
  | slnil => exact List.Sublist.refl _
  | cons _ _ ih => exact List.sublist_append_of_sublist_right ih
  | cons_cons _ _ ih => exact ih.append_left _

theorem split_blocks (w : List B) (n : Nat) (xs : List (X × B))
    (h : xs.map Prod.snd = (List.replicate n w).flatten) :
    ∃ bs : List (List (X × B)), bs.flatten = xs ∧ bs.length = n ∧
      ∀ b ∈ bs, b.map Prod.snd = w := by
  induction n generalizing xs with
  | zero =>
    have : xs = [] := by simpa using h
    exact ⟨[],by simp [this]⟩
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons] at h
    obtain ⟨b,ys,rfl,hb,hy⟩ := List.map_eq_append_iff.mp h
    obtain ⟨bs,eq,len,all⟩ := ih ys hy
    exact ⟨b::bs,by simp [eq],by simp [len],by simp [hb]; exact all⟩

variable [DecidableEq B]

def pick (fallback : X × B) (a : B) : List (X × B) → X × B
  | [] => fallback
  | x::xs => if x.2 = a then x else pick fallback a xs

theorem pick_mem (fallback : X × B) (a : B) (xs : List (X × B))
    (h : a ∈ xs.map Prod.snd) :
    pick fallback a xs ∈ xs ∧ (pick fallback a xs).2 = a := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases e : x.2 = a
    · simp [pick,e]
    · have p := ih ((List.mem_cons.mp (List.map_cons.symm ▸ h)).resolve_left (Ne.symm e))
      exact ⟨by simp [pick,e,p.1],by simp [pick,e,p.2]⟩

def read (fallback : X × B) : List B → List (List (X × B)) → List (X × B)
  | a::w, b::bs => pick fallback a b :: read fallback w bs
  | _,_ => []

/-- Subwords of the selected rows can themselves be reconstructed from
their letters and the corresponding sublist of blocks. -/
theorem select (fallback : X × B) (w : List B) (bs : List (List (X × B)))
    (len : w.length ≤ bs.length) (all : ∀ b ∈ bs, ∀ a ∈ w, a ∈ b.map Prod.snd) :
    (read fallback w bs).Sublist bs.flatten ∧ (read fallback w bs).map Prod.snd = w ∧
      ∀ ps, ps.Sublist (read fallback w bs) →
        ∃ us : List (List (X × B)), us.Sublist bs ∧ us.length = ps.length ∧
          read fallback (ps.map Prod.snd) us = ps := by
  induction w generalizing bs with
  | nil =>
    simp only [read,List.nil_sublist,List.map_nil,true_and]
    intro ps h
    have : ps = [] := by simpa using h
    exact ⟨[],by simp [this,read]⟩
  | cons a w ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      obtain ⟨hb,ea⟩ := pick_mem fallback a b (all b (by simp) a (by simp))
      obtain ⟨sub,eq,recov⟩ := ih bs (by simpa using len)
        (fun c hc d hd => all c (by simp [hc]) d (by simp [hd]))
      rw [read,List.flatten_cons]
      refine ⟨List.cons_sublist_iff.mpr ⟨b,_,rfl,hb,sub⟩,by simp [ea,eq],?_⟩
      intro ps h
      rcases List.sublist_cons_iff.mp h with s|⟨r,rfl,s⟩
      · obtain ⟨us,u,l,e⟩ := recov ps s
        exact ⟨us,u.cons _,l,e⟩
      · obtain ⟨us,u,l,e⟩ := recov r s
        exact ⟨b::us,u.cons_cons _,by simp [l],by simp [read,ea,e]⟩

end EH25.SweepOnline
