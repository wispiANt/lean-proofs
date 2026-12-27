module

public import Four.CertData6

@[expose] public section

namespace UI4.Small.Cert

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

-- Check each upper triangle separately to limit the kernel reduction cache.
private theorem p6_88 : b6_88.ok = true := by decide +kernel
private theorem p6_89 : b6_89.ok = true := by decide +kernel
private theorem p6_90 : b6_90.ok = true := by decide +kernel
private theorem p6_91 : b6_91.ok = true := by decide +kernel

theorem part6_88 :
    [b6_88, b6_89, b6_90, b6_91].all Block.ok = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true,
    p6_88, p6_89, p6_90, p6_91]

end UI4.Small.Cert
