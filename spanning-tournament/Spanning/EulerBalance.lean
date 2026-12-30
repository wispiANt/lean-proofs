module

public import Spanning.EulerContract

@[expose] public section
namespace Spanning.Euler
variable {α β : Type} [DecidableEq β] {loc : α → β} {h : β → Nat}
  {E : List (α × α)} {V : List β} {a b M : Nat}

def atSite (loc : α → β) (i : β) (x : α) : Bool := decide (loc x = i)

def off (loc : α → β) (V : List β) (s : List α) :=
  s.filter fun x => decide (loc x ∉ V)

def Balanced (loc : α → β) (h : β → Nat) (V : List β) (s : List α) : Prop :=
  ∀ i ∈ V, (s.filter (atSite loc i)).length = h i

noncomputable def impose (loc : α → β) (h : β → Nat) (V : List β)
    (f : List α → Nat) (s : List α) : Nat := by
  classical
  exact if Balanced loc h V s then f (off loc V s) else 0

theorem Symmetric.impose {f : List α → Nat} (sf : Symmetric f) :
    Symmetric (Euler.impose loc h V f) := by
  intro s t q
  have e : Balanced loc h V s = Balanced loc h V t := by
    unfold Balanced
    simp only [(q.filter _).length_eq]
  unfold Euler.impose off
  split <;> split <;> try grind
  exact sf _ _ (q.filter (fun x => decide (loc x ∉ V)))
-- [e,sf _ _ (q.filter (fun x => decide (loc x ∉ V)))]

theorem off_cons (loc : α → β) (i : β) (V : List β) (s : List α) :
    off loc (i::V) s = off loc V (s.filter fun x => !atSite loc i x) := by
  unfold off
  rw [List.filter_filter]
  congr 1
  funext x
  simp [atSite,Bool.and_comm]

theorem away {i j : β} (ne : j ≠ i) (s : List α) :
    (s.filter fun x => !atSite loc i x).filter (atSite loc j) = s.filter (atSite loc j) := by
  rw [List.filter_filter]
  congr 1
  funext x
  by_cases eq : loc x = j <;> simp [atSite,eq,ne]

theorem impose_cons {i : β} (hi : i ∉ V) (f : List α → Nat) :
    impose loc h (i::V) f = gate (atSite loc i) (h i) (impose loc h V f) := by
  funext s
  have eq : Balanced loc h (i::V) s ↔
      (s.filter (atSite loc i)).length = h i ∧
        Balanced loc h V (s.filter fun x => !atSite loc i x) := by
    simp only [Balanced,List.forall_mem_cons]
    refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => ?_
    rw [away (show j ≠ i by rintro rfl; contradiction)]
  unfold impose gate
  simp only [eq,off_cons]
  split <;> simp_all

theorem impose_nil (loc : α → β) (h : β → Nat) (f : List α → Nat) :
    impose loc h [] f = f := by
  funext s
  have q : off loc [] s = s := List.filter_eq_self.mpr (by simp)
  simp [impose,Balanced,q]

def EvenAt (loc : α → β) (h : β → Nat) (V : List β) (E : List (α × α)) : Prop :=
  ∀ i ∈ V, ((ends E).filter (atSite loc i)).length = 2*h i

theorem EvenAt.next {i : β} (ev : EvenAt loc h (i::V) E) (hi : i ∉ V)
    {R : List (α × α)} (pm : (ends R).Perm ((ends E).filter fun x => !atSite loc i x)) :
    EvenAt loc h V R := by
  intro j hj
  rw [(pm.filter _).length_eq,away (show j ≠ i by rintro rfl; contradiction)]
  exact ev _ (.tail _ hj)

theorem impose_compare {f g : List α → Nat}
    (nd : V.Nodup) (ev : EvenAt loc h V E) (sf : Symmetric f) (sg : Symmetric g)
    (test : ∀ R : List (α × α), (ends R).Perm (off loc V (ends E)) →
      a*pairSum R f ≤ b*pairSum R g) :
    a*pairSum E (impose loc h V f) ≤ b*pairSum E (impose loc h V g) := by
  induction V generalizing E with
  | nil =>
    rw [impose_nil,impose_nil]
    exact test E (by unfold off; rw [List.filter_eq_self.mpr (by simp)])
  | cons i V ih =>
    obtain ⟨hi,n⟩ := List.nodup_cons.mp nd
    rw [impose_cons hi,impose_cons hi]
    apply contract_compare (ev i (by simp)) sf.impose sg.impose
    intro R pm
    apply ih n (ev.next hi pm)
    intro S ps
    rw [off_cons] at test
    exact test S (ps.trans (pm.filter _))

theorem impose_lower (nd : V.Nodup) (ev : EvenAt loc h V E) (lim : ∀ i ∈ V, h i ≤ M) :
    central M ^ V.length * 2^E.length ≤ (4^M)^V.length * pairSum E (impose loc h V (fun _ => 1)) := by
  induction V generalizing E with
  | nil => simp [impose_nil,pairSum_one]
  | cons i V ih =>
    obtain ⟨hi,n⟩ := List.nodup_cons.mp nd
    rw [List.length_cons,Nat.pow_succ (central M),Nat.pow_succ (4^M),impose_cons hi]
    apply contract_lower (ev i (by simp)) (lim i (by simp))
      (Symmetric.impose (fun _ _ _ => rfl))
    intro R pm
    exact ih n (ev.next hi pm) (fun j hj => lim j (.tail i hj))


theorem pairSum_support {f g : List α → Nat}
    (test : ∀ s, s ⊆ ends E → s.length = E.length → f s = g s) :
    pairSum E f = pairSum E g := by
  induction E generalizing f g with
  | nil => exact test [] (by simp) rfl
  | cons e l ih =>
    obtain ⟨x,y⟩ := e
    rw [pairSum,pairSum]
    congr 1
    · apply ih
      intro s sub len
      exact test (x::s) (by simp [ends]; grind) (by simp [len])
    apply ih
    intro s sub len
    exact test (y::s) (by simp [ends]; grind) (by simp [len])

/-- The last site is automatically balanced, saving a factor. -/
theorem balance_lower (nd : V.Nodup) (ev : EvenAt loc h V E) (lim : ∀ i ∈ V, h i ≤ M)
    (all : ∀ x ∈ ends E, loc x ∈ V) :
    central M ^ (V.length-1) * 2^E.length ≤
      (4^M)^(V.length-1) * pairSum E (impose loc h V (fun _ => 1)) := by
  induction V generalizing E with
  | nil => simp [impose_nil,pairSum_one]
  | cons i V ih =>
    obtain ⟨hi,n⟩ := List.nodup_cons.mp nd
    by_cases empty : V = []
    · subst V
      have eq (s) (sub : s ⊆ ends E) : s.filter (atSite loc i) = s := by
        apply List.filter_eq_self.mpr
        intro x hx
        simpa [atSite] using all x (sub hx)
      have sz := ev i (by simp)
      rw [eq _ (fun _ a => a),ends_length] at sz
      have q : pairSum E (impose loc h [i] (fun _ => 1)) = pairSum E (fun _ => 1) := by
        apply pairSum_support
        intro s sub len
        simp [impose,Balanced,eq s sub,show s.length = h i by omega]
      simp [q,pairSum_one]
    have len : (i::V).length-1 = V.length-1+1 := by
      have := List.length_pos_iff.mpr empty
      simp only [List.length_cons]
      omega
    rw [len,Nat.pow_succ (central M),Nat.pow_succ (4^M),impose_cons hi]
    apply contract_lower (ev i (by simp)) (lim i (by simp))
      (Symmetric.impose (fun _ _ _ => rfl))
    intro R pm
    apply ih n (ev.next hi pm) (fun j hj => lim j (.tail i hj))
    intro x hx
    have q := pm.mem_iff.mp hx
    simp [atSite] at q
    exact (List.mem_cons.mp (all x q.1)).resolve_left q.2

theorem balance_positive (nd : V.Nodup) (ev : EvenAt loc h V E) :
    0 < pairSum E (impose loc h V (fun _ => 1)) := by
  have lim : ∀ i ∈ V, h i ≤ E.length := by
    intro i hi
    have le := List.length_filter_le (atSite loc i) (ends E)
    rw [ev i hi,ends_length] at le
    omega
  exact Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le
    (Nat.mul_pos (Nat.pow_pos (central_pos _)) (Nat.pow_pos (by decide))) (impose_lower nd ev lim))

end Spanning.Euler
