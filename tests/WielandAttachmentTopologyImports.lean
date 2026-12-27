module

import HigherToposTheory.Chapter7.WielandAttachmentTopology

/-! A compact set disjoint from the bottom stays a positive height inside the
open cell of the original attachment. -/

open HigherToposTheory.SphereAttachment Set

example (d : C(Sphere, Sphere)) (K : Set (coefficient d).obj) (hK : IsCompact K)
    (hne : K.Nonempty) (hdis : Disjoint K (range (bottom d))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ K, ε ≤ height d w := by
  obtain ⟨w, hw, hm⟩ := hK.exists_isMinOn hne (height d).continuous.continuousOn
  obtain ⟨s, hs⟩ | ⟨t, ht⟩ := bottom_or_openCell d w
  · exact (Set.disjoint_left.mp hdis hw ⟨s, hs⟩).elim
  · refine ⟨height d w, ht ▸ height_openCell_pos d t, ?_⟩
    exact fun z hz ↦ hm hz
