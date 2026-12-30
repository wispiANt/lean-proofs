module

public import HY.ExchangeTwo

@[expose] public section
namespace HenningYeo
open Finset
variable {α : Type*} [DecidableEq α] {V T U R A B C e f : Finset α}
  {E : Finset (Finset α)} {x y z u v w : α}

def residual (T : Finset α) (u v : α) := (T.erase u).erase v

theorem mem_residual : y ∈ residual T u v ↔ y ∈ T ∧ y ≠ u ∧ y ≠ v := by
  simp [residual,and_comm,and_left_comm,and_assoc]

theorem restore (ut : u ∈ T) (vt : v ∈ T) :
    insert u (insert v (residual T u v)) = T := by
  ext y
  simp only [mem_insert,mem_residual]
  by_cases yu : y = u
  · subst y; simp [ut]
  by_cases yv : y = v
  · subst y; simp [vt]
  simp [yu,yv]

theorem size_replaced (ut : u ∈ T) (vt : v ∈ T) (uv : u ≠ v)
    (wt : w ∉ T) (xt : x ∉ T) (wx : w ≠ x) :
    (insert w (insert x (residual T u v))).card = T.card := by
  have xR : x ∉ residual T u v := fun h => xt (mem_residual.mp h).1
  have wR : w ∉ insert x (residual T u v) := fun h => wt (mem_residual.mp ((mem_insert.mp h).resolve_left wx)).1
  rw [card_insert_of_notMem wR,card_insert_of_notMem xR,residual,
    card_erase_add_one (mem_erase.mpr ⟨uv.symm,vt⟩),card_erase_add_one ut]

theorem residual_replaced (wt : w ∉ T) (xt : x ∉ T) (wx : w ≠ x) :
    residual (insert w (insert x (residual T u v))) w x = residual T u v := by
  have xR : x ∉ residual T u v := fun h => xt (mem_residual.mp h).1
  have wR : w ∉ residual T u v := fun h => wt (mem_residual.mp h).1
  have nw : w ∉ insert x (residual T u v) := fun h => wR ((mem_insert.mp h).resolve_left wx)
  exact congrArg (fun s => erase s x) (erase_insert nw) |>.trans (erase_insert xR)

/-- The residual set hits precisely the edges outside the distinguished triple. -/
structure TripleResidual (E : Finset (Finset α)) (R A B e : Finset α) : Prop where
  avoidsA : ∀ r ∈ R, r ∉ A
  avoidsB : ∀ r ∈ R, r ∉ B
  avoidsE : ∀ r ∈ R, r ∉ e
  rest : ∀ f ∈ E, f ≠ A → f ≠ B → f ≠ e → ∃ r ∈ R, r ∈ f

structure Mark (E : Finset (Finset α)) (T e : Finset α) (x w u v : α)
    (A B : Finset α) : Prop where
  he : e ∈ E
  d : Double T e u v
  a : Light E T u A
  b : Light E T v B
  wa : w ∈ A
  wb : w ∈ B
  xe : x ∈ e
  xt : x ∉ T

structure Cross (E : Finset (Finset α)) (U e : Finset α) (x w u v : α)
    (A B : Finset α) : Prop where
  twin : Twin E U w A B
  light : Light E U x e
  nod : ∀ f ∈ E, ¬ Double U f w x
  xa : x ∉ A
  xb : x ∉ B
  ua : u ∈ A
  vb : v ∈ B
  ue : u ∈ e
  ve : v ∈ e
  un : u ∉ U
  vn : v ∉ U

theorem Mark.res (l : Linear E) (m : Mark E T e x w u v A B) :
    TripleResidual E (residual T u v) A B e := by
  constructor
  · intro r hr ra
    obtain ⟨rt,ru,_⟩ := mem_residual.mp hr
    exact ru (m.a.2.2.2.1 r rt ra)
  · intro r hr rb
    obtain ⟨rt,_,rv⟩ := mem_residual.mp hr
    exact rv (m.b.2.2.2.1 r rt rb)
  · intro r hr re
    obtain ⟨rt,ru,rv⟩ := mem_residual.mp hr
    exact rv ((m.d.2.2.2.2.2 r rt re).resolve_left ru)
  · intro f hf fa fb fe
    obtain ⟨r,hr,rf⟩ := m.a.2.2.2.2 f (mem_erase.mpr ⟨fa,hf⟩)
    by_cases rv : r = v
    · obtain ⟨s,hs,sf⟩ := m.b.2.2.2.2 f (mem_erase.mpr ⟨fb,hf⟩)
      have su : s ≠ u := fun eq => fe (common_edge_unique l hf m.he m.d.2.2.1
        (eq ▸ sf) m.d.1 (rv ▸ rf) m.d.2.1)
      exact ⟨s,mem_residual.mpr ⟨(mem_erase.mp hs).2,su,(mem_erase.mp hs).1⟩,sf⟩
    exact ⟨r,mem_erase.mpr ⟨rv,hr⟩,rf⟩

theorem Cross.res (m : Cross E U e x w u v A B) :
    TripleResidual E (residual U w x) A B e := by
  constructor
  · intro r hr ra
    obtain ⟨rt,rw,_⟩ := mem_residual.mp hr
    exact rw (m.twin.a.2.2 r rt ra)
  · intro r hr rb
    obtain ⟨rt,rw,_⟩ := mem_residual.mp hr
    exact rw (m.twin.b.2.2 r rt rb)
  · intro r hr re
    obtain ⟨rt,_,rx⟩ := mem_residual.mp hr
    exact rx (m.light.2.2.2.1 r rt re)
  · intro f hf fa fb fe
    obtain ⟨r,rt,rf,rw'⟩ := m.twin.other f hf fa fb
    by_cases rx : r = x
    · obtain ⟨s,hs,sf⟩ := m.light.2.2.2.2 f (mem_erase.mpr ⟨fe,hf⟩)
      by_cases sw : s = w
      · by_contra! fail
        refine m.nod f hf ⟨sw ▸ sf,rx ▸ rf,fun eq => m.xa (eq ▸ m.twin.a.2.1),
          m.twin.a.1,m.light.1,fun q qt qf => ?_⟩
        by_contra! ne
        exact fail q (mem_residual.mpr ⟨qt,ne⟩) qf
      exact ⟨s,mem_residual.mpr ⟨(mem_erase.mp hs).2,sw,(mem_erase.mp hs).1⟩,sf⟩
    exact ⟨r,mem_residual.mpr ⟨rt,rw',rx⟩,rf⟩

theorem TripleResidual.minimum (h : Five V E) (t : Minimum V E T)
    (r : TripleResidual E (residual T u v) A B e)
    (ut : u ∈ T) (vt : v ∈ T) (uv : u ≠ v)
    (wt : w ∉ T) (xt : x ∉ T) (wx : w ≠ x)
    (ha : A ∈ E) (wa : w ∈ A) (he : e ∈ E) (xe : x ∈ e)
    (wb : w ∈ B ∨ x ∈ B) :
    Minimum V E (insert w (insert x (residual T u v))) := by
  refine ⟨insert_subset ((h A ha).1 wa) (insert_subset ((h e he).1 xe)
      (fun _ hy => t.1 (mem_residual.mp hy).1)), ?_,
    (size_replaced ut vt uv wt xt wx).trans t.2.2⟩
  intro f hf
  by_cases fa : f = A
  · exact ⟨w,mem_insert_self _ _,fa.symm ▸ wa⟩
  by_cases fe : f = e
  · exact ⟨x,mem_insert_of_mem (mem_insert_self _ _),fe.symm ▸ xe⟩
  by_cases fb : f = B
  · rcases wb with hw|hx
    · exact ⟨w,mem_insert_self _ _,fb.symm ▸ hw⟩
    · exact ⟨x,mem_insert_of_mem (mem_insert_self _ _),fb.symm ▸ hx⟩
  obtain ⟨q,qr,qf⟩ := r.rest f hf fa fb fe
  exact ⟨q,mem_insert_of_mem (mem_insert_of_mem qr),qf⟩

theorem Mark.forward (h : Five V E) (l : Linear E) (t : Minimum V E T)
    (m : Mark E T e x w u v A B) :
    let U := insert w (insert x (residual T u v))
    Minimum V E U ∧ Cross E U e x w u v A B ∧ T = insert u (insert v (residual U w x)) := by
  let U := insert w (insert x (residual T u v))
  have a := m.a
  have b := m.b
  have d := m.d
  have wt : w ∉ T := fun wt => d.2.2.1
    ((a.2.2.2.1 _ wt m.wa).symm.trans (b.2.2.2.1 _ wt m.wb))
  have ea : e ≠ A := fun eq => d.2.2.1.symm (a.2.2.2.1 _ b.1 (eq ▸ d.2.1))
  have eb : e ≠ B := fun eq => d.2.2.1 (b.2.2.2.1 _ a.1 (eq ▸ d.1))
  have ab : A ≠ B := fun eq => d.2.2.1 (b.2.2.2.1 _ a.1 (eq ▸ a.2.2.1))
  have we : w ∉ e := fun hw => ea (common_edge_unique l m.he a.2.1
    (show w ≠ u from fun eq => wt (eq.symm ▸ a.1)) hw m.wa d.1 a.2.2.1)
  have xa : x ∉ A := fun hx => ea (common_edge_unique l m.he a.2.1
    (show x ≠ u from fun eq => m.xt (eq.symm ▸ a.1)) m.xe hx d.1 a.2.2.1)
  have xb : x ∉ B := fun hx => eb (common_edge_unique l m.he b.2.1
    (show x ≠ v from fun eq => m.xt (eq.symm ▸ b.1)) m.xe hx d.2.1 b.2.2.1)
  have wx : w ≠ x := fun eq => we (eq.symm ▸ m.xe)
  have wu : w ∈ U := mem_insert_self _ _
  have xu : x ∈ U := mem_insert_of_mem (mem_insert_self _ _)
  have rr := m.res l
  have rest : ∀ f ∈ E, f ≠ A → f ≠ B → f ≠ e → ∃ q ∈ U, q ∈ f ∧ q ≠ w ∧ q ≠ x := by
    intro f hf fa fb fe
    obtain ⟨q,qr,qf⟩ := rr.rest f hf fa fb fe
    have qt := (mem_residual.mp qr).1
    exact ⟨q,mem_insert_of_mem (mem_insert_of_mem qr),qf,
      fun eq => wt (eq ▸ qt),fun eq => m.xt (eq ▸ qt)⟩
  have ex : ∀ q ∈ U, q = w ∨ q = x ∨ q ∈ residual T u v :=
    fun q hq => (mem_insert.mp hq).imp_right mem_insert.mp
  have twin : Twin E U w A B := by
    refine ⟨a.2.1,b.2.1,ab,⟨wu,m.wa,?_⟩,⟨wu,m.wb,?_⟩,?_⟩
    · intro q hq qa
      exact (ex q hq).resolve_right (fun disj =>
        rr.avoidsA _ (disj.resolve_left (fun eq => xa (eq ▸ qa))) qa)
    · intro q hq qb
      exact (ex q hq).resolve_right (fun disj =>
        rr.avoidsB _ (disj.resolve_left (fun eq => xb (eq ▸ qb))) qb)
    · intro f hf fa fb
      by_cases fe : f = e
      · exact ⟨x,xu,fe.symm ▸ m.xe,wx.symm⟩
      obtain ⟨q,hq,qf,qw,_⟩ := rest f hf fa fb fe
      exact ⟨q,hq,qf,qw⟩
  have light : Light E U x e := by
    refine ⟨xu,m.he,m.xe,?_,?_⟩
    · intro q hq qe
      exact ((ex q hq).resolve_left (fun eq => we (eq ▸ qe))).resolve_right
        (fun qr => rr.avoidsE q qr qe)
    · intro f hf
      obtain ⟨fe,fh⟩ := mem_erase.mp hf
      by_cases fa : f = A
      · exact ⟨w,mem_erase.mpr ⟨wx,wu⟩,fa.symm ▸ m.wa⟩
      by_cases fb : f = B
      · exact ⟨w,mem_erase.mpr ⟨wx,wu⟩,fb.symm ▸ m.wb⟩
      obtain ⟨q,hq,qf,_,qx⟩ := rest f fh fa fb fe
      exact ⟨q,mem_erase.mpr ⟨qx,hq⟩,qf⟩
  refine ⟨rr.minimum h t a.1 b.1 d.2.2.1 wt m.xt wx a.2.1 m.wa m.he m.xe (Or.inl m.wb),
    ⟨twin,light,?_,xa,xb,a.2.2.1,b.2.2.1,d.1,d.2.1,?_,?_⟩,?_⟩
  · intro f hf df
    obtain ⟨q,hq,qf,qw,qx⟩ := rest f hf (fun eq => xa (eq ▸ df.2.1))
      (fun eq => xb (eq ▸ df.2.1)) (fun eq => we (eq ▸ df.1))
    exact qx ((df.2.2.2.2.2 _ hq qf).resolve_left qw)
  · intro hu
    exact wt ((twin.a.2.2 u hu a.2.2.1) ▸ a.1)
  · intro hv
    exact wt ((twin.b.2.2 v hv b.2.2.1) ▸ b.1)
  · rw [residual_replaced wt m.xt wx,restore a.1 b.1]

theorem Cross.backward (h : Five V E) (l : Linear E) (t : Minimum V E U)
    (m : Cross E U e x w u v A B) :
    let T := insert u (insert v (residual U w x))
    Minimum V E T ∧ Mark E T e x w u v A B ∧ U = insert w (insert x (residual T u v)) := by
  let T := insert u (insert v (residual U w x))
  have d := m.twin
  have c := m.light
  have wx : w ≠ x := fun eq => m.xa (eq ▸ d.a.2.1)
  have wu : w ≠ u := fun eq => m.un (eq ▸ d.a.1)
  have wv : w ≠ v := fun eq => m.vn (eq ▸ d.a.1)
  have ub : u ∉ B := fun ub => d.ne (common_edge_unique l d.ha d.hb wu d.a.2.1 d.b.2.1 m.ua ub)
  have va : v ∉ A := fun va => d.ne (common_edge_unique l d.ha d.hb wv d.a.2.1 d.b.2.1 va m.vb)
  have uv : u ≠ v := fun eq => ub (eq.symm ▸ m.vb)
  have ut : u ∈ T := mem_insert_self _ _
  have vt : v ∈ T := mem_insert_of_mem (mem_insert_self _ _)
  have rr := m.res
  have ex : ∀ q ∈ T, q = u ∨ q = v ∨ q ∈ residual U w x :=
    fun q hq => (mem_insert.mp hq).imp_right mem_insert.mp
  have a : Light E T u A := by
    refine ⟨ut,d.ha,m.ua,?_,?_⟩
    · intro q hq qa
      exact (ex q hq).resolve_right (fun disj =>
        rr.avoidsA _ (disj.resolve_left (fun eq => va (eq ▸ qa))) qa)
    · intro f hf
      obtain ⟨fa,fh⟩ := mem_erase.mp hf
      by_cases fb : f = B
      · exact ⟨v,mem_erase.mpr ⟨uv.symm,vt⟩,fb.symm ▸ m.vb⟩
      by_cases fe : f = e
      · exact ⟨v,mem_erase.mpr ⟨uv.symm,vt⟩,fe.symm ▸ m.ve⟩
      obtain ⟨q,hq,qf⟩ := rr.rest f fh fa fb fe
      have qu : q ≠ u := fun eq => m.un (eq ▸ (mem_residual.mp hq).1)
      exact ⟨q,mem_erase.mpr ⟨qu,mem_insert_of_mem (mem_insert_of_mem hq)⟩,qf⟩
  have b : Light E T v B := by
    refine ⟨vt,d.hb,m.vb,?_,?_⟩
    · intro q hq qb
      exact ((ex q hq).resolve_left (fun eq => ub (eq ▸ qb))).resolve_right
        (fun qr => rr.avoidsB q qr qb)
    · intro f hf
      obtain ⟨fb,fh⟩ := mem_erase.mp hf
      by_cases fa : f = A
      · exact ⟨u,mem_erase.mpr ⟨uv,ut⟩,fa.symm ▸ m.ua⟩
      by_cases fe : f = e
      · exact ⟨u,mem_erase.mpr ⟨uv,ut⟩,fe.symm ▸ m.ue⟩
      obtain ⟨q,hq,qf⟩ := rr.rest f fh fa fb fe
      have qv : q ≠ v := fun eq => m.vn (eq ▸ (mem_residual.mp hq).1)
      exact ⟨q,mem_erase.mpr ⟨qv,mem_insert_of_mem (mem_insert_of_mem hq)⟩,qf⟩
  have dbl : Double T e u v :=
    ⟨m.ue,m.ve,uv,ut,vt,fun q hq qe => (ex q hq).imp_right
      (fun disj => disj.resolve_right (fun qr => rr.avoidsE q qr qe))⟩
  refine ⟨rr.minimum h t d.a.1 c.1 wx m.un m.vn uv d.ha m.ua c.2.1 m.ve (Or.inr m.vb),
    ⟨c.2.1,dbl,a,b,d.a.2.1,d.b.2.1,c.2.2.1,?_⟩,?_⟩
  · intro xt
    rcases dbl.2.2.2.2.2 x xt c.2.2.1 with xu|xv
    · exact m.un (xu ▸ c.1)
    exact m.vn (xv ▸ c.1)
  · rw [residual_replaced m.un m.vn uv,restore d.a.1 c.1]

end HenningYeo
