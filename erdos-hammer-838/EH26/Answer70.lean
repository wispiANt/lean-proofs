module

public import EH26.Cert64
public import EH26.ProbeCodec

/-! Executable enumeration of every answered-step record. The four
subproducts balance the binary interleavings. Even the legacy fields
are included, so fullness holds without any normalization premise. -/

@[expose] public section
namespace EH26.Frame.Answer70
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum.Code Cert64
open R.Enum.Code.Codec (nat integer)
open Probe (terms forms)

def signs : Codec Field.Sign :=
  nat.image (fun n => if n = 0 then .zero else if n = 1 then .pos else .neg) (by
    intro s
    cases s with
    | zero => exact ⟨0,rfl⟩
    | pos => exact ⟨1,rfl⟩
    | neg => exact ⟨2,rfl⟩)

def table {α : Type} (c : Codec α) : Codec (Table α) := (nat.lists.pair c).lists

def colors : Codec Color :=
  (nat.pair ((nat.lists.pair nat.lists).pair (nat.lists.pair nat.lists))).image
    (fun ⟨k,⟨i,f⟩,s,l⟩ => ⟨k,i,f,s,l⟩)
    (fun c => ⟨(c.extra,(c.inverse,c.forward),c.sharedRef,c.localRef),rfl⟩)

def winners : Codec Cert64.Winner :=
  (signs.pair (integer.lists.pair integer.lists.lists)).image
    (fun ⟨s,t,r⟩ => ⟨s,t,r⟩) (fun w => ⟨(w.sign,w.top,w.others),rfl⟩)

def polys : Codec Polynomial :=
  ((table (nat.pair (nat.pair nat))).pair (terms.pair signs)).image
    (fun ⟨v,t,s⟩ => ⟨v,t,s⟩) (fun p => ⟨(p.vars,p.term,p.sign),rfl⟩)

def answers : Codec Answer :=
  let fields := (terms.pair terms.lists).pair (forms.pair forms.lists)
  let layout := (colors.lists.pair forms.lists).pair (forms.pair forms)
  let limits := (nat.pair nat).pair (terms.lists.pair polys.lists)
  let rows := ((table winners.lists).pair (table signs.lists)).pair
    (signs.lists.pair (table nat.lists))
  ((fields.pair layout).pair (limits.pair rows)).image
    (fun ⟨⟨⟨⟨c,m⟩,s,ms⟩,⟨cs,b⟩,r,f⟩,⟨⟨d,w⟩,ts,ps⟩,⟨ws,i⟩,ss,p⟩ =>
      ⟨c,m,s,ms,cs,b,r,f,d,w,ts,ps,ws,i,ss,p⟩)
    (fun a => ⟨((((a.column,a.more),a.scalar,a.matrix),(a.colors,a.basis),a.region,a.first),
      ((a.dimension,a.width),a.terms,a.polys),(a.winners,a.incoming),a.coefficientSigns,a.proposals),rfl⟩)

end EH26.Frame.Answer70
