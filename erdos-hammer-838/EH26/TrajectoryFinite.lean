module

public import EH26.TrajectoryKeep

/-! Simultaneous finite types on a specified target word in a genuine
winning play. The starting length is fixed before the strategy. -/

@[expose] public section
noncomputable section
namespace EH26.Trajectory
open EH25.SweepPhysical EH25.SweepOnline EH26.Sweep.Scalar
variable {A B F : Type} [Lean.Grind.Field F] [LT F]

def quota (D : Fragment) (F : Type) : {A : Type} → Schedule A → Nat → Nat
  | _, .start, m => m
  | _, .play s l, m => quota D F s ((l.stage D F).level.quota m)

def Selected (D : Fragment) (s : Schedule A) (n m : Nat) (g : Goal A F) :=
  ∃ r v, g r v ∧ ∃ (Y : Type) (i : Input Y Nat A) (bs : List (List Y)),
    m ≤ bs.length ∧ i.Ready r (List.range n) bs ∧ Invariant i.label (Good s D v i) bs

theorem selected (D : Fragment) (s : Schedule A) (n m : Nat) (g : Goal A F)
    (h : Wins (List.range n) s g) (len : quota D F s m ≤ n) : Selected D s n m g := by
  induction s generalizing m with
  | start =>
    let i : Input Nat Nat Unit := ⟨id,fun _ => (),0⟩
    have full : Complete i.label (Program.initial n) := by
      intro b hb a
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
      exact ⟨x,by simp,Subsingleton.elim _ _⟩
    refine ⟨_,_,h,Nat,i,Program.initial n,by simpa [Program.initial,quota] using len,
      ⟨full,?_,fun _ _ _ _ => rfl⟩,full,fun _ _ => trivial⟩
    intro ys p
    have k := p.flatten
    have e (xs : List Nat) : (xs.map (fun i => [i])).flatten = xs := by
      induction xs <;> simp_all only [List.map_cons,List.map_nil,List.flatten_cons,
        List.flatten_nil,List.singleton_append]
    rw [Program.initial,e] at k
    simpa [i] using k
  | play s l ih =>
    rw [quota] at len
    rw [Wins] at h
    obtain ⟨r,v,⟨pol,win⟩,Y,i,bs,long,rd,inv⟩ := ih _ _ h len
    let q := l.stage D F
    let f := l.test D v i
    let a := l.castPolicy D pol
    obtain ⟨ts,cs,run,size,ready,ok⟩ :=
      q.propagate i r a ((l.grid D).menu f) ((l.grid D).arity f)
        (List.range n) bs (Good s D v i) m List.nodup_range rd inv long
    have nd : (ts.map Visit.pos).Nodup := by
      rw [(q.field r a).positions run]
      cases q.back
      · exact List.nodup_range
      exact List.pairwise_reverse.mpr (List.nodup_range.imp (fun h => Ne.symm h))
    erw [l.records_eq D] at ready
    exact ⟨_,_,win ts run,_,_,cs,Nat.le_of_eq size.symm,ready,ok.complete,
      fun xs p => l.kept D v i r pol s ts nd xs (ok.holds _ p)⟩

/-- All unused columns and all rows past the schedule are zero. -/
def Typed : {A : Type} → Schedule A → Tape F → Prop
  | _, .start, v => ∀ i j, v i j = 0
  | _, .play s l, v => Typed s (tail v) ∧ ∀ j ≥ l.width, v 0 j = 0

omit [LT F] in
theorem strengthen (ps : List Nat) {s : Schedule A} {g g' : Goal A F}
    (h : Wins ps s g) (k : ∀ r v, g r v → (∀ p, Typed s (v p)) → g' r v) :
    Wins ps s g' := by
  induction s with
  | start => exact k _ _ h (fun _ _ _ => rfl)
  | play s l ih =>
    rw [Wins] at h ⊢
    apply ih h
    rintro r v ⟨pol,t⟩ w
    refine ⟨pol,fun ts play => k _ _ (t ts play) (fun p => ⟨w p,?_⟩)⟩
    intro j hj
    simp [Round.update,push,pad,Nat.not_lt.mpr hj]

def Realizes (F : Type) [Lean.Grind.Field F] [LT F] (D : Fragment)
    (s : Schedule A) (T : EndTest A) (w : List A) :=
  ∃ xs : List (LogEntry A F), xs.map Prod.fst = w ∧ Coherent D s xs ∧ Accept T xs ∧ ∀ x ∈ xs, Typed s x.2

theorem finite (D : Fragment) (s : Schedule A) (T : EndTest A) (w : List A) (n : Nat)
    (h : Wins (F := F) (List.range n) s (terminal T (List.range n)))
    (long : quota D F s w.length ≤ n) : Realizes F D s T w := by
  let g : Goal A F := fun r v => terminal T (List.range n) r v ∧ ∀ p, Typed s (v p)
  obtain ⟨r,v,⟨done,k⟩,Y,i,bs,len,ready,inv⟩ :=
    selected D s n w.length g (strengthen _ h (fun _ _ t z => ⟨t,z⟩)) long
  obtain ⟨ys,pick,m⟩ := inv.complete.finish w len
  refine ⟨ys.map (logged i.label (v ∘ i.point)),by rw [List.map_map]; exact m,
    inv.holds ys pick,?_⟩
  have eq : ys.map (logged i.label (v ∘ i.point)) =
      (ys.map i.point).map (logged r v) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro y hy
    obtain ⟨b,hb,m⟩ := List.mem_flatten.mp (pick.flatten.subset hy)
    exact Prod.ext (ready.records b hb y m) rfl
  rw [eq]
  refine ⟨fun xs u => done xs (u.trans ((ready.positions _ pick).map _)),?_⟩
  intro x hx
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
  exact k p

theorem fragments {s : Schedule A} {T : EndTest A}
    (h : Unbounded s F T) (w : List A) (D : Fragment) : Realizes F D s T w := by
  obtain ⟨n,k,g⟩ := h (quota D F s w.length)
  exact finite D s T w n g k

end EH26.Trajectory
