module
public import AsymmetricCovering.Fixed
public import AsymmetricCovering.JointBlocksSizes
public import AsymmetricCovering.OuterBridge

public section
namespace AsymmetricCovering

theorem directed_compression : Labeling.Compression :=
  Geometry.Tower.compression_of_fixed Stream.fixed

theorem solution : Target := target_of_step directed_compression

end AsymmetricCovering
