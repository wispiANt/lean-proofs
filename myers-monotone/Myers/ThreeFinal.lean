module

public import Myers.ReduceThree
public import Myers.SamplingCertified1
public import Myers.SamplingCertified2
public import Myers.SamplingCertified3
public import Myers.SamplingCertified4
public import Myers.SamplingCertified5
public import Myers.SamplingCertified6
public import Myers.SamplingCertified7
public import Myers.SamplingCertified8

@[expose] public section

namespace Myers
open Sampling
theorem lower_three : Lower 3 :=
  Three.from_certificates
    (fun π h => Row1.certified π h)
    (fun π h => Row2.certified π h)
    (fun π h => Row3.certified π h)
    (fun π h => Row4.certified π h)
    (fun π h => Row5.certified π h)
    (fun π h => Row6.certified π h)
    (fun π h => Row7.certified π h)
    (fun π h => Row8.certified π h)
end Myers
