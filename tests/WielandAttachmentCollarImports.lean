module

import HigherToposTheory.Chapter7.WielandAttachmentCollar

/-! The restriction of a collar map to the bottom determines its homotopy class. -/

open HigherToposTheory.SphereAttachment

example {Y : Type*} [TopologicalSpace Y] (d : C(Sphere, Sphere)) (f g : C(collar d, Y))
    (h : f.comp (bottomInCollar d) = g.comp (bottomInCollar d)) : f.Homotopic g := by
  have hf : f.Homotopic ((f.comp (bottomInCollar d)).comp (retract d)) :=
    ⟨(ContinuousMap.Homotopy.refl f).comp (collarHomotopy d)⟩
  have hg : g.Homotopic ((g.comp (bottomInCollar d)).comp (retract d)) :=
    ⟨(ContinuousMap.Homotopy.refl g).comp (collarHomotopy d)⟩
  rw [h] at hf
  exact hf.trans hg.symm
