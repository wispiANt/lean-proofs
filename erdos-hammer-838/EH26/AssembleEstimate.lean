module

public import EH26.AssembleCover
public import EH26.AssembleDecoder
public import EH26.ParamRealize

/-! End-to-end conditional estimate. Only the decoder is computational
input. On the proof side a single jointly adequate model is fixed.
Coverage is allowed to skip infinitely many stage counts. -/

@[expose] public section
namespace EH26.Assemble
open EH26.Trajectory EH26.Tail EH26.Geo.Words.Game EH26.Original

noncomputable def model : Ultra Trials := joint_model.choose

theorem fine : Fine model := joint_model.choose_spec.1

end EH26.Assemble
