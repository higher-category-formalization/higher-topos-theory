module

import all HigherToposTheory.Chapter4.IdempotentCoherence
import HigherToposTheory.Chapter1.DiscreteSpaces

/-! A lifted interval gives a prescribed tetrahedron when the two
whiskered faces coincide and the other two faces are strict. -/

open CategoryTheory EnrichedCategory Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

private theorem ordinaryCoherentTrianglePath_constant {D : SmallSimplicialCategory.{u}}
    (c : ComposableArrows (ForgetEnrichment SSet.{u} D) 2) :
    ∃ x, coherentNerveTrianglePath (D := D) (SSet.yonedaEquiv.symm (ordinaryChainSimplex c)) =
      SSet.const x := by
  let i : SimplicialThickening (ULift.{u} (Fin 3)) := ⟨⟨0⟩⟩
  let j : SimplicialThickening (ULift.{u} (Fin 3)) := ⟨⟨2⟩⟩
  let F := ordinaryChainSimplex c
  unfold coherentNerveTrianglePath
  change ∃ x, trianglePath ≫ F.map i j = SSet.const x
  have h : F.map i j = toUnit _ ≫ eHomEquiv SSet.{u} (c.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide))) :=
    ordinaryChainSimplex_map c i j (by decide)
  rw [h, ← Category.assoc]
  have ht : trianglePath.{u} ≫ toUnit (i ⟶[SSet.{u}] j) =
      (SSet.const PUnit.unit : (Δ[1] : SSet.{u}) ⟶ 𝟙_ SSet.{u}) := by
    apply toUnit_unique
  rw [ht, SSet.const_comp]
  exact ⟨_, rfl⟩

private theorem squareClass_of_equal_paths {M : SSet.{u}} {a b c d : M _⦋0⦌}
    (f : Edge a b) (g : Edge b d) (h : Edge a c) (k : Edge c d)
    (hf : f.edge = (Edge.id a).edge) (hh : h.edge = (Edge.id a).edge) (hgk : g.edge = k.edge) :
    FundamentalGroupoid.homMk f ≫ FundamentalGroupoid.homMk g =
      FundamentalGroupoid.homMk h ≫ FundamentalGroupoid.homMk k := by
  have hb : b = a := f.tgt_eq.symm.trans (hf ▸ (Edge.id a).tgt_eq)
  have hc : c = a := h.tgt_eq.symm.trans (hh ▸ (Edge.id a).tgt_eq)
  subst b c
  have hf' : f = Edge.id a := Edge.ext hf
  have hh' : h = Edge.id a := Edge.ext hh
  have hg' : g = k := Edge.ext hgk
  rw [hf', hh', hg']

private theorem edge_simplex_of_const {M : SSet.{u}} {a b : M _⦋0⦌}
    (e : Edge a b) (h : ∃ x, SSet.yonedaEquiv.symm e.edge = SSet.const x) :
    e.edge = (Edge.id a).edge := by
  obtain ⟨x, hx⟩ := h
  have he := e.δ_one_yonedaEquiv_symm
  rw [hx, SSet.comp_const, SSet.yonedaEquiv_symm_zero] at he
  have ha : x = a := (SSet.yonedaEquiv_const x).symm.trans (congrArg SSet.yonedaEquiv he) |>.trans
    (SSet.yonedaEquiv_const a)
  exact (Equiv.apply_symm_apply SSet.yonedaEquiv e.edge).symm.trans
    ((congrArg SSet.yonedaEquiv (hx.trans (congrArg SSet.const ha))).trans (yonedaEquiv_const_path a))

private theorem tetraTrianglePath_strict {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 4)
    (c : ComposableArrows (ForgetEnrichment SSet.{u} D) 2)
    (hc : boundary.ι i ≫ B = SSet.yonedaEquiv.symm (ordinaryChainSimplex c)) :
    ∃ x, tetraTrianglePath B i = SSet.const x := by
  have hc' : ∃ x, coherentNerveTrianglePath (boundary.ι i ≫ B) = SSet.const x := by
    rw [hc]
    exact ordinaryCoherentTrianglePath_constant c
  obtain ⟨x, hx⟩ := hc'
  unfold tetraTrianglePath tetraFaceMap
  rw [← Category.assoc]
  change ∃ y, coherentNerveTrianglePath (boundary.ι i ≫ B) ≫ _ = SSet.const y
  rw [hx, SSet.const_comp]
  exact ⟨_, rfl⟩

/-- Fill the actual tetrahedral boundary from equality of the two specified
whiskered paths over its strict triangles. -/
theorem exists_tetrahedron_of_marked_whiskering {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D)
    [(endpointHom B).KanComplex]
    (c₁ c₂ : ComposableArrows (ForgetEnrichment SSet.{u} D) 2)
    (h₁ : boundary.ι (1 : Fin 4) ≫ B = SSet.yonedaEquiv.symm (ordinaryChainSimplex c₁))
    (h₂ : boundary.ι (2 : Fin 4) ≫ B = SSet.yonedaEquiv.symm (ordinaryChainSimplex c₂))
    (hw : coherentNerveTetrahedronSide B 0 1 = coherentNerveTetrahedronSide B 1 1) :
    Nonempty (NerveFillers B) := by
  apply (exists_nerveTetrahedron_iff_coherentNerveTetrahedronCommutes B).2
  let M := endpointHom B
  let a := M.δ 1 (sideSimplex B 1 0)
  let b := M.δ 0 (sideSimplex B 1 0)
  let c := M.δ 1 (sideSimplex B 1 1)
  let d := M.δ 0 (sideSimplex B 1 1)
  let f : Edge a b := Edge.mk (sideSimplex B 1 0) rfl rfl
  let g : Edge b d := Edge.mk (sideSimplex B 0 1) (sideCorner B 1 0) (sideCorner B 1 1)
  let h : Edge a c := Edge.mk (sideSimplex B 0 0) (sideCorner B 0 0) (sideCorner B 0 1)
  let k : Edge c d := Edge.mk (sideSimplex B 1 1) rfl rfl
  change FundamentalGroupoid.homMk f ≫ FundamentalGroupoid.homMk g =
    FundamentalGroupoid.homMk h ≫ FundamentalGroupoid.homMk k
  refine squareClass_of_equal_paths f g h k ?_ ?_ (congrArg SSet.yonedaEquiv hw)
  · apply edge_simplex_of_const f
    change ∃ x, SSet.yonedaEquiv.symm (SSet.yonedaEquiv (coherentNerveTetrahedronSide B 1 0)) =
      SSet.const x
    rw [Equiv.symm_apply_apply]
    exact tetraTrianglePath_strict B 2 c₂ h₂
  · apply edge_simplex_of_const h
    change ∃ x, SSet.yonedaEquiv.symm (SSet.yonedaEquiv (coherentNerveTetrahedronSide B 0 0)) =
      SSet.const x
    rw [Equiv.symm_apply_apply]
    exact tetraTrianglePath_strict B 1 c₁ h₁

end
end HigherToposTheory.HoyoisEquivalenceRecognition
