module
public import PSwitchDefs
public import PSwitchReplay
@[expose] public section
namespace Par
open Finset KS KSRandom KSDouble Pin
noncomputable section
open scoped Classical
variable {n : ℕ} {s t s' : Board n} {i j x y z y' z' : Fin n}

theorem iso_iff : i ∈ isoV (U.net s) ↔ ∀ j, ¬ U.net s i j := by simp [isoV]

theorem rev_iff : i ∈ revV s ↔ ∃ y z, Tag s i y z := by simp [revV]

theorem iso_out (h : x ∈ isoV (U.net s)) : x ∉ W s := by
  intro hw
  obtain ⟨v,e⟩ := mem_live.mp hw
  exact iso_iff.mp h v (terminal_sub (run _).1 _ _ e)

theorem add_free (h : x ∈ isoV (U.net s)) (hy : y ∈ W s) : U.key x y ∉ s :=
  fun m => iso_iff.mp h y ⟨fun e => iso_out h (e.symm ▸ hy),m⟩

theorem add_diff (h : y < z) : U.key x y ≠ U.key x z := by
  rw [Ne,URect.key_eq]
  rintro (⟨_,e⟩|⟨a,b⟩)
  · exact h.ne e
  exact h.ne (b.trans a)

theorem add_sub (e : U.net s i j) : U.net (add s x y z) i j :=
  ⟨e.1,mem_insert_of_mem (mem_insert_of_mem e.2)⟩

theorem add_cases (e : U.net (add s x y z) i j) :
    U.net s i j ∨ (i = x ∧ (j = y ∨ j = z)) ∨ (j = x ∧ (i = y ∨ i = z)) := by
  rcases mem_insert.mp e.2 with a | b
  · rcases (URect.key_eq _ _ _ _).mp a with ⟨a,b⟩ | ⟨a,b⟩
    · exact .inr (.inl ⟨a,.inl b⟩)
    exact .inr (.inr ⟨b,.inl a⟩)
  rcases mem_insert.mp b with a | b
  · rcases (URect.key_eq _ _ _ _).mp a with ⟨a,b⟩ | ⟨a,b⟩
    · exact .inr (.inl ⟨a,.inr b⟩)
    exact .inr (.inr ⟨b,.inr a⟩)
  exact .inl ⟨e.1,b⟩

theorem add_old (a : i ≠ x) (b : j ≠ x) : U.net (add s x y z) i j ↔ U.net s i j :=
  ⟨fun e => (add_cases e).resolve_right (fun q => q.elim (fun t => a t.1) (fun t => b t.1)),
    add_sub⟩

theorem add_row (h : x ∈ isoV (U.net s)) (hy : y ∈ W s) (hz : z ∈ W s) (i : Fin n) :
    U.net (add s x y z) x i ↔ i = y ∨ i = z := by
  constructor
  · intro e
    rcases add_cases e with a | a | a
    · exact (iso_iff.mp h i a).elim
    · exact a.2
    exact (e.1 a.1.symm).elim
  rintro (rfl | rfl)
  · exact ⟨fun eq => iso_out h (eq.symm ▸ hy),mem_insert_self _ _⟩
  exact ⟨fun eq => iso_out h (eq.symm ▸ hz),mem_insert_of_mem (mem_insert_self _ _)⟩

theorem add_away {L : Finset (Fin n)} (hx : x ∈ L) (hy : y ∈ L) (hz : z ∈ L) :
    SameAway (U.net s) (U.net (add s x y z)) L := by
  intro i j no
  refine ⟨add_sub,fun e => ?_⟩
  rcases add_cases e with a | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩
  · exact a
  all_goals tauto

theorem add_W (h : x ∈ isoV (U.net s)) (hy : y ∈ W s) (hz : z ∈ W s) (d : y < z) :
    W (add s x y z) = insert x (W s) := by
  have hx := mem_insert_self x (W s)
  have a : y ∈ insert x (W s) := mem_insert_of_mem hy
  have b : z ∈ insert x (W s) := mem_insert_of_mem hz
  have min : MinTwo (U.net (add s x y z)) (insert x (W s)) := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact ⟨y,a,z,b,d.ne,(add_row h hy hz y).mpr (.inl rfl),(add_row h hy hz z).mpr (.inr rfl)⟩
    obtain ⟨u,hu,v,hv,ne,eu,ev⟩ := core_min (U.sym s) rfl i hi
    exact ⟨u,mem_insert_of_mem hu,v,mem_insert_of_mem hv,ne,add_sub eu,add_sub ev⟩
  have safe : ∀ i ∈ insert x (W s), ∀ j, U.net s i j → i ∈ W s := by
    intro i hi j e
    rcases mem_insert.mp hi with rfl | a
    · exact (iso_iff.mp h j e).elim
    exact a
  have eq := replay_core (U.sym s) (subset_insert _ _) safe (add_away hx a b)
    (inside_terminal (U.sym _) min)
  exact (congrArg live eq).trans (live_inside min)

theorem add_iso (h : x ∈ isoV (U.net s)) (hy : y ∈ W s) (hz : z ∈ W s) (_d : y < z) :
    isoV (U.net (add s x y z)) = (isoV (U.net s)).erase x := by
  ext i
  rw [mem_erase,iso_iff,iso_iff]
  constructor
  · intro hi
    exact ⟨fun eq => hi y (eq.symm ▸ (add_row h hy hz y).mpr (.inl rfl)),fun j e => hi j (add_sub e)⟩
  rintro ⟨ne,hi⟩ j e
  rcases add_cases e with a | a | ⟨_,a|a⟩
  · exact hi _ a
  · exact ne a.1
  · exact iso_out (iso_iff.mpr hi) (a.symm ▸ hy)
  exact iso_out (iso_iff.mpr hi) (a.symm ▸ hz)

theorem add_tag (h : x ∈ isoV (U.net s)) (hy : y ∈ W s) (hz : z ∈ W s) (d : y < z) :
    Tag (add s x y z) x y z := by
  unfold Tag
  rw [add_W h hy hz d,erase_insert (iso_out h)]
  refine ⟨mem_insert_self _ _,mem_insert_of_mem hy,mem_insert_of_mem hz,d,add_row h hy hz,?_,?_⟩
  · obtain ⟨u,hu,v,hv,ne,eu,ev⟩ := core_min (U.sym s) rfl y hy
    exact ⟨u,hu,v,hv,ne,add_sub eu,add_sub ev⟩
  obtain ⟨u,hu,v,hv,ne,eu,ev⟩ := core_min (U.sym s) rfl z hz
  exact ⟨u,hu,v,hv,ne,add_sub eu,add_sub ev⟩

theorem add_rev (h : x ∈ isoV (U.net s)) (hy : y ∈ W s) (hz : z ∈ W s) (d : y < z) :
    x ∈ revV (add s x y z) := rev_iff.mpr ⟨y,z,add_tag h hy hz d⟩

end
end Par
