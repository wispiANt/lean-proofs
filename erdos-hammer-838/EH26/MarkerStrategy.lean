module

public import EH26.MarkerStep

/-! Glue strategies for the successor addresses by the public vector
of replies. Distinct nodes in the same slot never need access to each
other's answers. This also handles an empty slot or an empty product. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker
open EH25.Opt
namespace Table

variable {D : Type} {k : Nat} {C : Calendar} {S : System D} (T : Table k C S)

def Plan (s : Nat) (L : Address) (G : Archive) (F : Word → Archive) :=
  (∀ w, T.Accept L w → T.arena.Finish w (F w)) ∧
  (∀ w, T.Accept L w → ∀ r < T.count, ∀ t < C.stop, C.slot t < s → F w r t = G r t) ∧
  (∀ w v, T.Accept L w → T.Accept L v → ∀ t < C.stop, s ≤ C.slot t →
    (∀ r < T.count, SamePast (T.row r).tree t (key w r) (key v r)) →
    ∀ r < T.count, F w r t = F v r t)

variable {T} {s f t : Nat} {L : Address} {G : Archive} {d : D} {w v : Word}

theorem Good.agree (h : T.Good f s L G d) (hw : T.Accept L w) (hv : T.Accept L v)
    (lt : s < C.slot t)
    (hist : ∀ r < T.count, SamePast (T.row r).tree t (key w r) (key v r)) :
    T.answers s w = T.answers s v := by
  funext r
  unfold answers
  split
  · next hr =>
    funext u
    unfold Copy.read
    split
    · next e =>
      by_cases hu : u < C.stop
      · exact hist r hr u (Nat.lt_of_not_ge fun le => Nat.not_le_of_lt lt
          (e ▸ C.mono _ _ le hu))
      · have off (z : Word) (hz : T.Accept L z) : (T.row r).tree u (key z r) = 0 :=
          Nat.eq_zero_of_not_pos fun p => hu
            (((T.valid r hr).2.finite _ _ ((h r hr).1 _ (hz r hr)) p).1)
        exact (off _ hw).trans (off _ hv).symm
    · rfl
  · rfl

theorem Good.plan (h : T.Good f s L G d) (len : s + f = C.slots) :
    ∃ F, T.Plan s L G F := by
  induction f generalizing s L G d with
  | zero =>
    refine ⟨fun _ => G,fun _ hw => h.finish hw,fun _ _ _ _ _ _ _ => rfl,?_⟩
    intro _ _ _ _ t ht le
    have := C.bound t ht
    omega
  | succ f ih =>
    obtain ⟨z,wit⟩ := h.step
    let H := save C s G z
    let possible (b : Response) := ∃ w, T.Accept L w ∧ T.answers s w = b
    have branch (b : Response) : ∃ F, possible b → T.Plan (s+1) (T.narrow s L b) H F := by
      by_cases hb : possible b
      · obtain ⟨w,hw,rfl⟩ := hb
        obtain ⟨e,_,q⟩ := wit _ hw
        obtain ⟨F,p⟩ := ih q (by omega)
        exact ⟨F,fun _ => p⟩
      · exact ⟨fun _ => G,fun p => False.elim (hb p)⟩
    obtain ⟨F,p⟩ := Classical.axiomOfChoice branch
    let out (w : Word) := F (T.answers s w) w
    have plan (w : Word) (hw : T.Accept L w) :
        T.Plan (s+1) (T.narrow s L (T.answers s w)) H (F (T.answers s w)) :=
      p _ ⟨w,hw,rfl⟩
    have saved (w : Word) (hw : T.Accept L w) (r) (hr : r < T.count) (t)
        (ht : t < C.stop) (le : C.slot t ≤ s) : out w r t = H r t :=
      (plan w hw).2.1 _ (hw.narrow s) r hr t ht (by omega)
    refine ⟨out,fun w hw => (plan w hw).1 _ (hw.narrow s),?_,?_⟩
    · intro w hw r hr t ht lt
      rw [saved w hw r hr t ht (by omega)]
      exact if_neg (Nat.ne_of_lt lt)
    · intro w v hw hv t ht le hist r hr
      rcases Nat.eq_or_lt_of_le le with eq|lt
      · rw [saved _ hw _ hr _ ht (by omega),saved _ hv _ hr _ ht (by omega)]
      · have e := h.agree hw hv lt hist
        unfold out
        rw [e]
        exact (plan _ hv).2.2 w v (e ▸ hw.narrow s) (hv.narrow s) t ht lt hist r hr

theorem win (T : Table k C S) (d : D) (h : ∀ r < T.count, (T.row r).Ready C S d) :
    Nonempty (Win k T.count T.labels) := by
  let L : Address := fun r => (T.row r).leaves
  have start : T.Good C.slots 0 L emptyArchive d := fun r hr => ⟨fun _ p => p,h r hr⟩
  obtain ⟨F,finish,_,causal⟩ := start.plan (Nat.zero_add _)
  suffices T.arena.Won from ⟨(Arena.win this).choose⟩
  apply (Arena.play_iff List.pairwise_lt_range (fun _ m => List.mem_range.mp m)).mpr
  refine ⟨F,finish,fun _ _ _ _ _ ht no => False.elim (no (List.mem_range.mpr ht)),?_⟩
  intro w v hw hv t ht past
  have l := List.mem_range.mp ht
  exact causal w v hw hv t l (Nat.zero_le _) fun r hr u hu =>
    past _ (List.mem_range.mpr (Nat.lt_trans hu l)) hu r hr

end Table

end EH26.Geo.Words.Game.Marker
