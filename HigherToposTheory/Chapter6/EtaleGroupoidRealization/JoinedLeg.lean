module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ClassifierTop
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexTriangles
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellDiagonal
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TriangleBoundary
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ClassifierRight
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposedTriangle
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.JoinedLaw
import all HigherToposTheory.Chapter1.CoherentTriangleHom
import all HigherToposTheory.Chapter1.EquivalenceCore
import all HigherToposTheory.Chapter2.CoherentPresheafCorrespondence
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import all HigherToposTheory.Chapter3.CatInfinity
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter5.CatInfinityEdgeFunctors
import all HigherToposTheory.Chapter6.LTopEdges
import all HigherToposTheory.Chapter6.UniversalCartesianTransport
import all HigherToposTheory.Chapter7.ProperGeometricMorphisms
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
HTT 6.3.5.13 (b″), pp. 623–626. For the terminal-shift comparison following
Keima Akasaka (`@Yonoha`, Hub #4060 comment 8021263839), combine
`ClassifierTop.ambientMarkedEvaluation_joinedTop_natIsoOfTwoSimplex` with
`ApexTriangles.legIso` to evaluate the top action of a `CellDiagonal.DiagonalFace`
as `(legIso c).inv.app` at the transported final vertex for a given triangle
`c : Edge.CompStruct` in `LTop`, supplying the ordinal old-face equality `ha`
for the actual `A` in `DiagonalFace` from its coherent-realization equality and
carrying the actual vertex `p` together with all endpoint casts.
-/

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.CoherentWeight
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open AugmentedSimplexCategory (inl')
open HigherToposTheory.ProperGeometricMorphisms
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSection

open MarkedSSet SimplicialPresheaf.Correspondence

noncomputable section

/-! ### 1. Boundary faces of an `LTop` composition witness and `legIso` -/

section
variable {x y z : Tops.{u} _⦋0⦌} {r : Edge x y} {e : Edge y z} {r' : Edge x z}

private theorem compStruct_δ_two (c : Edge.CompStruct r e r') :
    SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm c.simplex.1 =
      ((catInfinity.edgeEquiv.{u + 1} (catInfinity.vertexEquiv x.1)
        (catInfinity.vertexEquiv y.1)).symm (edgeInverseImage r)).val := by
  dsimp only [edgeInverseImage]
  rw [Equiv.symm_apply_apply]
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  exact (congrArg Subtype.val c.d₂).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm

private theorem compStruct_δ_zero (c : Edge.CompStruct r e r') :
    SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm c.simplex.1 =
      ((catInfinity.edgeEquiv.{u + 1} (catInfinity.vertexEquiv y.1)
        (catInfinity.vertexEquiv z.1)).symm (edgeInverseImage e)).val := by
  dsimp only [edgeInverseImage]
  rw [Equiv.symm_apply_apply]
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  exact (congrArg Subtype.val c.d₀).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm

private theorem compStruct_δ_one (c : Edge.CompStruct r e r') :
    SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm c.simplex.1 =
      ((catInfinity.edgeEquiv.{u + 1} (catInfinity.vertexEquiv x.1)
        (catInfinity.vertexEquiv z.1)).symm (edgeInverseImage r')).val := by
  dsimp only [edgeInverseImage]
  rw [Equiv.symm_apply_apply]
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  exact (congrArg Subtype.val c.d₁).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm

private theorem natIsoOfTwoSimplex_hom_eq_legIso_inv (c : Edge.CompStruct r e r') :
    (natIsoOfTwoSimplex (C₀ := catInfinity.vertexEquiv x.1)
      (C₁ := catInfinity.vertexEquiv y.1) (C₂ := catInfinity.vertexEquiv z.1)
      (SSet.yonedaEquiv.symm c.simplex.1)
      (compStruct_δ_two c) (compStruct_δ_zero c) (compStruct_δ_one c)).hom =
    (legIso c).inv := by
  unfold legIso
  rfl

/-- `natIsoOfTwoSimplex` on the underlying `Cat∞` `2`-simplex of `c : Edge.CompStruct r e r'`
is inverse to `ApexTriangles.legIso c`. -/
private theorem natIsoOfTwoSimplex_eq_legIso_symm (c : Edge.CompStruct r e r') :
    natIsoOfTwoSimplex (C₀ := catInfinity.vertexEquiv x.1)
      (C₁ := catInfinity.vertexEquiv y.1) (C₂ := catInfinity.vertexEquiv z.1)
      (SSet.yonedaEquiv.symm c.simplex.1)
      (compStruct_δ_two c) (compStruct_δ_zero c) (compStruct_δ_one c) =
    (legIso c).symm :=
  Iso.ext (natIsoOfTwoSimplex_hom_eq_legIso_inv c)

end

private theorem spaces_eq_vertexEquiv_lTopVertex :
    spaces.{0} =
      (catInfinity.vertexEquiv (lTopVertex (LTopStrict.of isInfinityTopos_spaces.{0})).1).1 :=
  congrArg Subtype.val (vertexEquiv_lTopVertex (LTopStrict.of isInfinityTopos_spaces.{0})).symm

attribute [local irreducible] edgeInverseImage legIso catInfinity.vertexEquiv

/-! ### 2. Joined top-edge evaluation as `(legIso c).inv.app` at the transported vertex -/

/-- Homotopy-category transport from the ambient value over `v` down to `C₂.1` along
`hv : v = op C₂`. -/
private abbrev joinedValueDownFunctor
    {v : ambientOppositeQuasicategories.{u + 1}} {C₂ : SmallQuasicategory.{u + 1}}
    (hv : v = op C₂) :
    HomotopyCategory (ambientPresheaf.{u + 1}.value v) ⥤ HomotopyCategory C₂.1 :=
  mapHomotopyCategory (eqToHom (congrArg ambientPresheaf.{u + 1}.value hv)) ⋙
    homotopyCategoryULiftDown.{u + 2} C₂.1

/-- The homotopy-category identification of a top edge `d : Edge s₀ s₁` over `v` with
`(legIso c).inv.app` at the vertex `x₀` obtained by transporting `p` along `hz`, carrying both
endpoint casts `hs₀` and `hs₁`. -/
private def JoinedTopLegEq
    {x y z : Tops.{u} _⦋0⦌} {r : Edge x y} {e : Edge y z} {r' : Edge x z}
    (c : Edge.CompStruct r e r')
    {v z' : ambientOppositeQuasicategories.{u + 1}}
    (hv : v = op (catInfinity.vertexEquiv z.1))
    (hz : z' = op (catInfinity.vertexEquiv x.1))
    (p : (ambientPresheaf.{u + 1}.value z') _⦋0⦌)
    {s₀ s₁ : (ambientPresheaf.{u + 1}.value v) _⦋0⦌}
    (d : Edge s₀ s₁) : Prop :=
  let x₀ : (catInfinity.vertexEquiv x.1).1 _⦋0⦌ :=
    ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hz)).app (op ⦋0⦌) p)
  ∃ (hs₀ : ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hv)).app (op ⦋0⦌) s₀) =
        (edgeInverseImage r').app (op ⦋0⦌) x₀)
    (hs₁ : ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hv)).app (op ⦋0⦌) s₁) =
        (edgeInverseImage r ≫ edgeInverseImage e).app (op ⦋0⦌) x₀),
    (homotopyCategoryULiftDown.{u + 2} (catInfinity.vertexEquiv z.1).1).map
        ((mapHomotopyCategory (eqToHom (congrArg ambientPresheaf.{u + 1}.value hv))).map
          (homMk d)) =
      eqToHom (congrArg HomotopyCategory.mk hs₀) ≫
        (legIso c).inv.app (HomotopyCategory.mk x₀) ≫
        eqToHom (congrArg HomotopyCategory.mk hs₁.symm)

/-- For a realized joined `3`-simplex `a₀` whose old `{0, 1, 2}` face is `t₀` and an `LTop`
triangle `c : Edge.CompStruct r e r'` matching `t₀` via `ht`, supply `ha` for
`A := coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a₀` via
`ClassifierTop.joinedOrdinalOldFace_of_transposed` and evaluate the top action at any vertex `p`
over `z'` as `(legIso c).inv.app` at the transported vertex `x₀`, carrying `p` and both endpoint
casts. -/
private theorem joinedTop_legIso_inv_app
    {x y z : Tops.{u} _⦋0⦌} {r : Edge x y} {e : Edge y z} {r' : Edge x z}
    (c : Edge.CompStruct r e r')
    {t₀ : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}}
    (ht : t₀ = (SSet.stdSimplex.opIso ⦋2⦌).inv ≫
      SSet.opFunctor.map (SSet.yonedaEquiv.symm c.simplex.1) ≫
      catInfinity.oppositeIso.{u + 1}.hom)
    {a₀ : coherentRealization.obj (Δ[3] : SSet.{u + 2}) ⟶ asSCat ambientPresheaf.{u + 1}}
    (ha₀ : coherentRealization.map (SSet.stdSimplex.map (inl' ⦋2⦌ ⦋0⦌)) ≫ a₀ =
      coherentRealization.map t₀ ≫ ambientLabel ≫
        SimplicialPresheaf.Correspondence.inclusion ambientPresheaf.{u + 1})
    {v z' : ambientOppositeQuasicategories.{u + 1}}
    (ax : (coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a₀).obj ⟨⊥⟩ =
      old ambientPresheaf.{u + 1} v)
    (az : (coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a₀).obj ⟨ULift.up 2⟩ =
      old ambientPresheaf.{u + 1} z')
    (p : (ambientPresheaf.{u + 1}.value z') _⦋0⦌)
    {s₀ s₁ : (ambientPresheaf.{u + 1}.value v) _⦋0⦌} (d : Edge s₀ s₁)
    (hd : SSet.yonedaEquiv.symm d.edge =
      ambientPresheaf.{u + 1}.translateSimplex
        (joinedTopTriangleEdge ≫
          homMap (coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a₀) ax az)
        (SSet.const p)) :
    let C₀ := catInfinity.vertexEquiv x.1
    let C₂ := catInfinity.vertexEquiv z.1
    let ha := joinedOrdinalOldFace_of_transposed ha₀
    let hv : v = op C₂ :=
      (ambientJoinedVertex_of_boundary ht (compStruct_δ_one c) ha ax az).1
    let hz : z' = op C₀ :=
      (ambientJoinedVertex_of_boundary ht (compStruct_δ_one c) ha ax az).2
    let x₀ : C₀.1 _⦋0⦌ :=
      ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hz)).app (op ⦋0⦌) p)
    ∃ (hs₀ : ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hv)).app (op ⦋0⦌) s₀) =
          (edgeInverseImage r').app (op ⦋0⦌) x₀)
      (hs₁ : ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hv)).app (op ⦋0⦌) s₁) =
          (edgeInverseImage r ≫ edgeInverseImage e).app (op ⦋0⦌) x₀),
      (homotopyCategoryULiftDown.{u + 2} C₂.1).map
          ((mapHomotopyCategory (eqToHom (congrArg ambientPresheaf.{u + 1}.value hv))).map
            (homMk d)) =
        eqToHom (congrArg HomotopyCategory.mk hs₀) ≫
          (legIso c).inv.app (HomotopyCategory.mk x₀) ≫
          eqToHom (congrArg HomotopyCategory.mk hs₁.symm) := by
  intro C₀ C₂ ha hv hz x₀
  obtain ⟨hs₀, hs₁, hEq⟩ :=
    ambientMarkedEvaluation_joinedTop_natIsoOfTwoSimplex ht
      (compStruct_δ_two c) (compStruct_δ_zero c) (compStruct_δ_one c)
      ha ax az p d hd
  refine ⟨hs₀, hs₁, hEq.trans ?_⟩
  rw [natIsoOfTwoSimplex_hom_eq_legIso_inv c]

/-- Specialization of `joinedTop_legIso_inv_app` to the actual final vertex
`p := joinedTopFinalVertex (coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a₀) az ay`. -/
private theorem joinedTop_legIso_inv_app_at_finalVertex
    {x y z : Tops.{u} _⦋0⦌} {r : Edge x y} {e : Edge y z} {r' : Edge x z}
    (c : Edge.CompStruct r e r')
    {t₀ : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}}
    (ht : t₀ = (SSet.stdSimplex.opIso ⦋2⦌).inv ≫
      SSet.opFunctor.map (SSet.yonedaEquiv.symm c.simplex.1) ≫
      catInfinity.oppositeIso.{u + 1}.hom)
    {a₀ : coherentRealization.obj (Δ[3] : SSet.{u + 2}) ⟶ asSCat ambientPresheaf.{u + 1}}
    (ha₀ : coherentRealization.map (SSet.stdSimplex.map (inl' ⦋2⦌ ⦋0⦌)) ≫ a₀ =
      coherentRealization.map t₀ ≫ ambientLabel ≫
        SimplicialPresheaf.Correspondence.inclusion ambientPresheaf.{u + 1})
    {v z' : ambientOppositeQuasicategories.{u + 1}}
    (ax : (coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a₀).obj ⟨⊥⟩ =
      old ambientPresheaf.{u + 1} v)
    (az : (coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a₀).obj ⟨ULift.up 2⟩ =
      old ambientPresheaf.{u + 1} z')
    (ay : (coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a₀).obj ⟨⊤⟩ =
      SimplicialPresheaf.Correspondence.apex ambientPresheaf.{u + 1})
    {s₀ s₁ : (ambientPresheaf.{u + 1}.value v) _⦋0⦌} (d : Edge s₀ s₁)
    (hd : SSet.yonedaEquiv.symm d.edge =
      ambientPresheaf.{u + 1}.translateSimplex
        (joinedTopTriangleEdge ≫
          homMap (coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a₀) ax az)
        (SSet.const
          (joinedTopFinalVertex (coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a₀) az ay))) :
    let ha := joinedOrdinalOldFace_of_transposed ha₀
    let hv := (ambientJoinedVertex_of_boundary ht (compStruct_δ_one c) ha ax az).1
    let hz := (ambientJoinedVertex_of_boundary ht (compStruct_δ_one c) ha ax az).2
    let p := joinedTopFinalVertex (coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a₀) az ay
    JoinedTopLegEq c hv hz p d := by
  intro ha hv hz p
  exact joinedTop_legIso_inv_app c ht ha₀ ax az p d hd

/-- Postcomposing `(joinedValueDownFunctor hv).map (homMk d)` with the target endpoint cast cancels
the inverse cast in `JoinedTopLegEq`, yielding the exact top-path premise of
`CellDiagonal.FaceCoordinates`. -/
private theorem JoinedTopLegEq.map_cancel
    {x y z : Tops.{u} _⦋0⦌} {r : Edge x y} {e : Edge y z} {r' : Edge x z}
    {c : Edge.CompStruct r e r'}
    {v z' : ambientOppositeQuasicategories.{u + 1}}
    {hv : v = op (catInfinity.vertexEquiv z.1)}
    {hz : z' = op (catInfinity.vertexEquiv x.1)}
    {p : (ambientPresheaf.{u + 1}.value z') _⦋0⦌}
    {s₀ s₁ : (ambientPresheaf.{u + 1}.value v) _⦋0⦌}
    {d : Edge s₀ s₁}
    (h : JoinedTopLegEq c hv hz p d) :
    let F := joinedValueDownFunctor hv
    let x₀ : (catInfinity.vertexEquiv x.1).1 _⦋0⦌ :=
      ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hz)).app (op ⦋0⦌) p)
    ∃ (ht : F.obj (HomotopyCategory.mk s₀) =
          (mapHomotopyCategory (edgeInverseImage r')).obj (HomotopyCategory.mk x₀))
      (hb : F.obj (HomotopyCategory.mk s₁) =
          (mapHomotopyCategory (edgeInverseImage r) ⋙
            mapHomotopyCategory (edgeInverseImage e)).obj (HomotopyCategory.mk x₀)),
      F.map (homMk d) ≫ eqToHom hb =
        eqToHom ht ≫ (legIso c).inv.app (HomotopyCategory.mk x₀) := by
  intro F x₀
  obtain ⟨hs₀, hs₁, hEq⟩ := h
  have cancel {X Y Z W : HomotopyCategory (catInfinity.vertexEquiv z.1).1}
      (a : X ⟶ Y) (b : Y ⟶ Z) (p₁ : Z = W) (p₂ : W = Z) :
      (a ≫ b ≫ eqToHom p₁) ≫ eqToHom p₂ = a ≫ b := by
    subst p₁
    simp only [eqToHom_refl, Category.comp_id]
  have hMap : F.map (homMk d) =
      (homotopyCategoryULiftDown.{u + 2} (catInfinity.vertexEquiv z.1).1).map
        ((mapHomotopyCategory (eqToHom (congrArg ambientPresheaf.{u + 1}.value hv))).map
          (homMk d)) := rfl
  exact ⟨congrArg HomotopyCategory.mk hs₀, congrArg HomotopyCategory.mk hs₁,
    (congrArg (· ≫ eqToHom (congrArg HomotopyCategory.mk hs₁)) (hMap.trans hEq)).trans
      (cancel _ _ _ _)⟩

/-! ### 3. `DiagonalFace` evaluation and `FaceCoordinates` -/

/-- Polymorphic bridge from a `DiagonalEquation` and a top-edge evaluation in `HomotopyCategory N`
to `CellDiagonal.FaceCoordinates`. -/
private theorem faceCoordinates_of_diagonalTop
    {K : SSet.{u + 2}} {N : SSet.{u + 1}}
    (F : HomotopyCategory K ⥤ HomotopyCategory N)
    {s r₀ x_s y_s a_r b_r : K _⦋0⦌}
    (δ : Edge s r₀) (short : Edge x_s y_s) (right : Edge a_r b_r)
    (path : (Δ[1] : SSet.{u + 2}) ⟶ K)
    {A₀ B₀ C₀ : HomotopyCategory N}
    (hsA : A₀ = F.obj (HomotopyCategory.mk s))
    (side : A₀ ⟶ C₀) (leg : B₀ ⟶ C₀)
    (hDiag : DiagonalEquation short right (homMk δ) path)
    (hTop : ∀ {b : K _⦋0⦌} (topEdge : Edge r₀ b),
      SSet.yonedaEquiv.symm topEdge.edge = path →
      ∃ (ht : F.obj (HomotopyCategory.mk r₀) = B₀)
        (hb : F.obj (HomotopyCategory.mk b) = C₀),
        F.map (homMk topEdge) ≫ eqToHom hb = eqToHom ht ≫ leg) :
    ∃ (hx : x_s = s) (ha : a_r = y_s)
      (ht : F.obj (HomotopyCategory.mk r₀) = B₀)
      (hb : F.obj (HomotopyCategory.mk b_r) = C₀),
      (side = eqToHom hsA ≫
          F.map (homMk (short.ofEq hx rfl) ≫ homMk (right.ofEq ha rfl)) ≫
          eqToHom hb →
        FaceCoordinates F δ hsA ht side leg) := by
  obtain ⟨hx, ha, topEdge, htop, hEq⟩ := hDiag
  obtain ⟨ht, hb, _⟩ := hTop topEdge htop
  refine ⟨hx, ha, ht, hb, fun hSide ↦ ⟨x_s, y_s, a_r, b_r, short, right, path, hx, ha, hb,
    ⟨hx, ha, topEdge, htop, hEq⟩, hSide, fun topEdge' htop' ↦ ?_⟩⟩
  obtain ⟨ht', hb', hCancel'⟩ := hTop topEdge' htop'
  obtain rfl : ht' = ht := Subsingleton.elim _ _
  obtain rfl : hb' = hb := Subsingleton.elim _ _
  exact hCancel'

section
variable {Z : SSet.{u + 2}} (qχ : Z ⟶ ambientOppositeCatInfinity.{u + 1})
  (m : Over.mk qχ ⟶ ambientUniversalProjection.{u + 1})

-- This comparison specializes the diagonal face at both transported endpoint readers.
set_option maxHeartbeats 350000 in
/-- Evaluate the top action of a `CellDiagonal.DiagonalFace` for an `LTop` triangle
`c : Edge.CompStruct r e r'` with orientation witness `ht`, supplying `ha` for the actual
`A := coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a` from its coherent-realization equality
`ha₀` and carrying the actual final vertex `p = joinedTopFinalVertex A az ay`, the transported
vertex `x₀`, and all endpoint casts `hv`, `hz`, `hs₀`, `hs₁` via `JoinedTopLegEq`. -/
private theorem diagonalFace_joinedLeg
    (t : (Δ[2] : SSet.{u + 2}) ⟶ Z)
    {v : ambientOppositeQuasicategories.{u + 1}}
    {s r₀ : (rightDiagram.{u + 1}.value v) _⦋0⦌}
    (diagonal : HomotopyCategory.mk s ⟶ HomotopyCategory.mk r₀)
    (hFace : DiagonalFace qχ m t diagonal)
    {x y z : Tops.{u} _⦋0⦌} {r : Edge x y} {e : Edge y z} {r' : Edge x z}
    (c : Edge.CompStruct r e r')
    (ht : t ≫ qχ = (SSet.stdSimplex.opIso ⦋2⦌).inv ≫
      SSet.opFunctor.map (SSet.yonedaEquiv.symm c.simplex.1) ≫
      catInfinity.oppositeIso.{u + 1}.hom) :
    let f := stdSimplex.δ 2 ≫ t
    let g := stdSimplex.δ 0 ≫ t
    let w := straighteningEdgeLabel qχ ambientLabel g
    ∃ (a : coherentRealization.obj (Δ[3] : SSet.{u + 2}) ⟶ asSCat rightDiagram.{u + 1})
      (ha₀ : coherentRealization.map (SSet.stdSimplex.map (inl' ⦋2⦌ ⦋0⦌)) ≫ a =
        coherentRealization.map (t ≫ qχ) ≫ ambientLabel ≫
          SimplicialPresheaf.Correspondence.inclusion rightDiagram.{u + 1}),
      let A := coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a
      let ha := joinedOrdinalOldFace_of_transposed ha₀
      ∃ (z' : ambientOppositeQuasicategories.{u + 1})
        (ax : A.obj ⟨⊥⟩ = old rightDiagram.{u + 1} v)
        (az : A.obj ⟨ULift.up 2⟩ = old rightDiagram.{u + 1} z')
        (ay : A.obj ⟨⊤⟩ = SimplicialPresheaf.Correspondence.apex rightDiagram.{u + 1})
        (hf : straighteningEdgeLabel qχ ambientLabel f = v)
        (hx : op (ambientOppositeEdgeSource (f ≫ qχ)) = v)
        (hy : op (ambientOppositeEdgeTarget (f ≫ qχ)) = w),
        let p : (rightDiagram.{u + 1}.value z') _⦋0⦌ := joinedTopFinalVertex A az ay
        let path := rightDiagram.{u + 1}.translateSimplex
          (joinedTopTriangleEdge ≫ homMap A ax az) (SSet.const p)
        let hv := (ambientJoinedVertex_of_boundary ht (compStruct_δ_one c) ha ax az).1
        let hz := (ambientJoinedVertex_of_boundary ht (compStruct_δ_one c) ha ax az).2
        DiagonalEquation (mixedEdge qχ m f hf)
          ((mixedEdge qχ m g rfl).map (rightFunctor (f ≫ qχ) hx hy)) diagonal path ∧
        ∀ {b : (rightDiagram.{u + 1}.value v) _⦋0⦌} (topEdge : Edge r₀ b),
          SSet.yonedaEquiv.symm topEdge.edge = path →
          JoinedTopLegEq c hv hz p topEdge := by
  intro f g w
  obtain ⟨a, ha₀, z', ax, az, ay, hf, hx, hy, hDiag⟩ := hFace
  refine ⟨a, ha₀, z', ax, az, ay, hf, hx, hy, hDiag, ?_⟩
  intro b topEdge htop
  exact joinedTop_legIso_inv_app_at_finalVertex c ht ha₀ ax az ay topEdge htop

/-- `reverseTriangle` form of `diagonalFace_joinedLeg`, converting
`reverseTriangle ((t ≫ qχ) ≫ catInfinity.oppositeIso.inv) = SSet.yonedaEquiv.symm c.simplex.1`
into `ht` via `ClassifierTop.ambientOppositeTriangle_iff`. -/
private theorem diagonalFace_joinedLeg_of_reverseTriangle
    (t : (Δ[2] : SSet.{u + 2}) ⟶ Z)
    {v : ambientOppositeQuasicategories.{u + 1}}
    {s r₀ : (rightDiagram.{u + 1}.value v) _⦋0⦌}
    (diagonal : HomotopyCategory.mk s ⟶ HomotopyCategory.mk r₀)
    (hFace : DiagonalFace qχ m t diagonal)
    {x y z : Tops.{u} _⦋0⦌} {r : Edge x y} {e : Edge y z} {r' : Edge x z}
    (c : Edge.CompStruct r e r')
    (htRev : reverseTriangle ((t ≫ qχ) ≫ catInfinity.oppositeIso.{u + 1}.inv) =
      SSet.yonedaEquiv.symm c.simplex.1) :
    let ht := (ambientOppositeTriangle_iff (t ≫ qχ) (SSet.yonedaEquiv.symm c.simplex.1)).2 htRev
    let f := stdSimplex.δ 2 ≫ t
    let g := stdSimplex.δ 0 ≫ t
    let w := straighteningEdgeLabel qχ ambientLabel g
    ∃ (a : coherentRealization.obj (Δ[3] : SSet.{u + 2}) ⟶ asSCat rightDiagram.{u + 1})
      (ha₀ : coherentRealization.map (SSet.stdSimplex.map (inl' ⦋2⦌ ⦋0⦌)) ≫ a =
        coherentRealization.map (t ≫ qχ) ≫ ambientLabel ≫
          SimplicialPresheaf.Correspondence.inclusion rightDiagram.{u + 1}),
      let A := coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a
      let ha := joinedOrdinalOldFace_of_transposed ha₀
      ∃ (z' : ambientOppositeQuasicategories.{u + 1})
        (ax : A.obj ⟨⊥⟩ = old rightDiagram.{u + 1} v)
        (az : A.obj ⟨ULift.up 2⟩ = old rightDiagram.{u + 1} z')
        (ay : A.obj ⟨⊤⟩ = SimplicialPresheaf.Correspondence.apex rightDiagram.{u + 1})
        (hf : straighteningEdgeLabel qχ ambientLabel f = v)
        (hx : op (ambientOppositeEdgeSource (f ≫ qχ)) = v)
        (hy : op (ambientOppositeEdgeTarget (f ≫ qχ)) = w),
        let p : (rightDiagram.{u + 1}.value z') _⦋0⦌ := joinedTopFinalVertex A az ay
        let path := rightDiagram.{u + 1}.translateSimplex
          (joinedTopTriangleEdge ≫ homMap A ax az) (SSet.const p)
        let hv := (ambientJoinedVertex_of_boundary ht (compStruct_δ_one c) ha ax az).1
        let hz := (ambientJoinedVertex_of_boundary ht (compStruct_δ_one c) ha ax az).2
        DiagonalEquation (mixedEdge qχ m f hf)
          ((mixedEdge qχ m g rfl).map (rightFunctor (f ≫ qχ) hx hy)) diagonal path ∧
        ∀ {b : (rightDiagram.{u + 1}.value v) _⦋0⦌} (topEdge : Edge r₀ b),
          SSet.yonedaEquiv.symm topEdge.edge = path →
          JoinedTopLegEq c hv hz p topEdge := by
  intro ht
  exact diagonalFace_joinedLeg qχ m t diagonal hFace c ht

end

/-- Combine `(hDiag, hAllTop)` from `diagonalFace_joinedLeg` with `JoinedTopLegEq.map_cancel` and
`faceCoordinates_of_diagonalTop` to produce `CellDiagonal.FaceCoordinates`. -/
private theorem JoinedTopLegEq.faceCoordinates
    {x y z : Tops.{u} _⦋0⦌} {r : Edge x y} {e : Edge y z} {r' : Edge x z}
    (c : Edge.CompStruct r e r')
    {v z' : ambientOppositeQuasicategories.{u + 1}}
    (hv : v = op (catInfinity.vertexEquiv z.1))
    (hz : z' = op (catInfinity.vertexEquiv x.1))
    (p : (ambientPresheaf.{u + 1}.value z') _⦋0⦌)
    {s r₀ x_s y_s a_r b_r : (ambientPresheaf.{u + 1}.value v) _⦋0⦌}
    (δ : Edge s r₀) (short : Edge x_s y_s) (right : Edge a_r b_r)
    (path : (Δ[1] : SSet.{u + 2}) ⟶ ambientPresheaf.{u + 1}.value v)
    (hDiag : DiagonalEquation short right (homMk δ) path)
    (hAllTop : ∀ {b : (ambientPresheaf.{u + 1}.value v) _⦋0⦌} (topEdge : Edge r₀ b),
      SSet.yonedaEquiv.symm topEdge.edge = path →
      JoinedTopLegEq c hv hz p topEdge)
    {A₀ : HomotopyCategory (catInfinity.vertexEquiv z.1).1}
    (hsA : A₀ = (joinedValueDownFunctor hv).obj (HomotopyCategory.mk s))
    (side : A₀ ⟶ (mapHomotopyCategory (edgeInverseImage r) ⋙
      mapHomotopyCategory (edgeInverseImage e)).obj
        (HomotopyCategory.mk
          (ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hz)).app (op ⦋0⦌) p)))) :
    let F := joinedValueDownFunctor hv
    let x₀ : (catInfinity.vertexEquiv x.1).1 _⦋0⦌ :=
      ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hz)).app (op ⦋0⦌) p)
    ∃ (hx' : x_s = s) (ha' : a_r = y_s)
      (ht' : F.obj (HomotopyCategory.mk r₀) =
        (mapHomotopyCategory (edgeInverseImage r')).obj (HomotopyCategory.mk x₀))
      (hb' : F.obj (HomotopyCategory.mk b_r) =
        (mapHomotopyCategory (edgeInverseImage r) ⋙
          mapHomotopyCategory (edgeInverseImage e)).obj (HomotopyCategory.mk x₀)),
      (side = eqToHom hsA ≫
          F.map (homMk (short.ofEq hx' rfl) ≫ homMk (right.ofEq ha' rfl)) ≫
          eqToHom hb' →
        FaceCoordinates F δ hsA ht' side ((legIso c).inv.app (HomotopyCategory.mk x₀))) :=
  faceCoordinates_of_diagonalTop (joinedValueDownFunctor hv) δ short right path hsA side _
    hDiag (fun topEdge htop ↦ (hAllTop topEdge htop).map_cancel)

/-! ### 4. Moving witness -/

private def ambientValueLiftPoint
    {z' : ambientOppositeQuasicategories.{1}} {C : SmallQuasicategory.{1}}
    (hz : z' = op C) (w : C.1 _⦋0⦌) : (ambientPresheaf.{1}.value z') _⦋0⦌ :=
  (eqToHom (congrArg ambientPresheaf.{1}.value hz.symm)).app (op ⦋0⦌) (ULift.up w)

private theorem ambientValueLiftPoint_down
    {z' : ambientOppositeQuasicategories.{1}} {C : SmallQuasicategory.{1}}
    (hz : z' = op C) (w : C.1 _⦋0⦌) :
    ULift.down ((eqToHom (congrArg ambientPresheaf.{1}.value hz)).app (op ⦋0⦌)
      (ambientValueLiftPoint hz w)) = w := by
  subst hz
  rfl

private def witnessTopsVertex : Tops.{0} _⦋0⦌ :=
  lTopVertex (LTopStrict.of isInfinityTopos_spaces.{0})

private def witnessTopsEdge : Edge witnessTopsVertex witnessTopsVertex :=
  Edge.mk (SSet.yonedaEquiv (SSet.const (X := Δ[1]) witnessTopsVertex))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, SSet.comp_const, SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, SSet.comp_const, SSet.yonedaEquiv_const])

private def witnessTopsComp :
    Edge.CompStruct witnessTopsEdge witnessTopsEdge witnessTopsEdge :=
  Edge.CompStruct.mk (SSet.yonedaEquiv (SSet.const (X := Δ[2]) witnessTopsVertex))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, SSet.comp_const]; rfl)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, SSet.comp_const]; rfl)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, SSet.comp_const]; rfl)

private def witnessOppositeTriangle : (Δ[2] : SSet.{2}) ⟶ ambientOppositeCatInfinity.{1} :=
  (SSet.stdSimplex.opIso ⦋2⦌).inv ≫
    SSet.opFunctor.map (SSet.yonedaEquiv.symm witnessTopsComp.simplex.1) ≫
    catInfinity.oppositeIso.{1}.hom

private def witnessRealizedJoin :
    coherentRealization.obj (Δ[3] : SSet.{2}) ⟶ asSCat ambientPresheaf.{1} :=
  coherentRealization.map
      (SSet.stdSimplex.map (SimplexCategory.σ (2 : Fin 3)) ≫ witnessOppositeTriangle) ≫
    ambientLabel ≫ SimplicialPresheaf.Correspondence.inclusion ambientPresheaf.{1}

private theorem witnessRealizedJoin_oldFace :
    coherentRealization.map (SSet.stdSimplex.map (inl' ⦋2⦌ ⦋0⦌)) ≫ witnessRealizedJoin =
      coherentRealization.map witnessOppositeTriangle ≫ ambientLabel ≫
        SimplicialPresheaf.Correspondence.inclusion ambientPresheaf.{1} := by
  have hRetr : inl' ⦋2⦌ ⦋0⦌ ≫ SimplexCategory.σ (2 : Fin 3) = 𝟙 ⦋2⦌ := by
    apply SimplexCategory.Hom.ext
    ext i
    fin_cases i <;> rfl
  dsimp only [witnessRealizedJoin]
  rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Category.assoc,
    ← SSet.stdSimplex.map_comp, hRetr, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.assoc]

private def witnessVertZero : ambientOppositeQuasicategories.{1} :=
  (SSet.yonedaEquiv witnessOppositeTriangle).obj (triangleOrdinalVertex 0)

private def witnessVertTwo : ambientOppositeQuasicategories.{1} :=
  (SSet.yonedaEquiv witnessOppositeTriangle).obj (triangleOrdinalVertex 2)

private theorem witnessJoinObj_zero :
    (coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ witnessRealizedJoin).obj ⟨⊥⟩ =
      old ambientPresheaf.{1} witnessVertZero :=
  congrArg (fun E ↦ E.obj (triangleOrdinalVertex 0))
    (joinedOrdinalOldFace_of_transposed witnessRealizedJoin_oldFace)

private theorem witnessJoinObj_two :
    (coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ witnessRealizedJoin).obj ⟨ULift.up 2⟩ =
      old ambientPresheaf.{1} witnessVertTwo :=
  congrArg (fun E ↦ E.obj (triangleOrdinalVertex 2))
    (joinedOrdinalOldFace_of_transposed witnessRealizedJoin_oldFace)

private theorem witnessBoundaryVertices :
    witnessVertZero = op (catInfinity.vertexEquiv witnessTopsVertex.1) ∧
      witnessVertTwo = op (catInfinity.vertexEquiv witnessTopsVertex.1) :=
  ambientJoinedVertex_of_boundary (t := witnessOppositeTriangle) rfl
    (compStruct_δ_one witnessTopsComp)
    (joinedOrdinalOldFace_of_transposed witnessRealizedJoin_oldFace)
    witnessJoinObj_zero witnessJoinObj_two

private def witnessTopActionPath (p : (ambientPresheaf.{1}.value witnessVertTwo) _⦋0⦌) :
    (Δ[1] : SSet.{2}) ⟶ ambientPresheaf.{1}.value witnessVertZero :=
  ambientPresheaf.{1}.translateSimplex
    (joinedTopTriangleEdge ≫
      homMap (coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ witnessRealizedJoin)
        witnessJoinObj_zero witnessJoinObj_two)
    (SSet.const p)

private theorem witnessTwoDistinctObjects :
    ∃ w₀ w₁ : (catInfinity.vertexEquiv witnessTopsVertex.1).1 _⦋0⦌, w₀ ≠ w₁ := by
  have hPt : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
  let : (Δ[0] : SSet.{0}).KanComplex := hPt
  have hCore : (equivalenceCore (Δ[1] : SSet.{0}) : SSet.{0}).KanComplex :=
    kanComplex_equivalenceCore (Δ[1] : SSet.{0})
  have hNe : (⟨(Δ[0] : SSet.{0}), hPt⟩ : KanCat.{0}) ≠
      ⟨(equivalenceCore (Δ[1] : SSet.{0}) : SSet.{0}), hCore⟩ := by
    intro h
    have h0 := congrArg (fun K : KanCat.{0} ↦ K.1 _⦋0⦌) h
    have hFin : Subsingleton (Fin (0 + 1)) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    have hSub : Subsingleton ((Δ[0] : SSet.{0}) _⦋0⦌) :=
      @Equiv.subsingleton _ _ stdSimplex.obj₀Equiv hFin
    have hSubCore : Subsingleton ((equivalenceCore (Δ[1] : SSet.{0}) : SSet.{0}) _⦋0⦌) :=
      h0 ▸ hSub
    let l₀ := (equivalenceCoreLiftEquiv (Δ[0] : SSet.{0}) (Δ[1] : SSet.{0})).symm
      (SSet.const (stdSimplex.obj₀Equiv.symm 0))
    let l₁ := (equivalenceCoreLiftEquiv (Δ[0] : SSet.{0}) (Δ[1] : SSet.{0})).symm
      (SSet.const (stdSimplex.obj₀Equiv.symm 1))
    have hl : l₀ = l₁ := SSet.yonedaEquiv.injective (@Subsingleton.elim _ hSubCore _ _)
    have hc := (equivalenceCoreLiftEquiv (Δ[0] : SSet.{0}) (Δ[1] : SSet.{0})).symm.injective hl
    have hvy := congrArg SSet.yonedaEquiv hc
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hvy
    exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective hvy)
  let s₀ : spaces.{0} _⦋0⦌ := spaces.vertexEquiv.symm ⟨(Δ[0] : SSet.{0}), hPt⟩
  let s₁ : spaces.{0} _⦋0⦌ :=
    spaces.vertexEquiv.symm ⟨(equivalenceCore (Δ[1] : SSet.{0}) : SSet.{0}), hCore⟩
  have hsNe : s₀ ≠ s₁ := fun h ↦ hNe (spaces.vertexEquiv.symm.injective h)
  have hC₀ : spaces.{0} = (catInfinity.vertexEquiv witnessTopsVertex.1).1 :=
    spaces_eq_vertexEquiv_lTopVertex
  have hInj : ∀ {A B : SSet.{1}} (e : A = B), Function.Injective ((eqToHom e).app (op ⦋0⦌)) := by
    intro A B e
    subst e
    exact Function.injective_id
  exact ⟨(eqToHom hC₀).app (op ⦋0⦌) s₀, (eqToHom hC₀).app (op ⦋0⦌) s₁,
    fun h ↦ hsNe (hInj hC₀ h)⟩

-- Moving witness: on `witnessTopsComp` over `spaces.{0}`, the realized `3`-simplex
-- `witnessRealizedJoin` evaluates via `joinedTop_legIso_inv_app` at two distinct `0`-simplices
-- `p₀ ≠ p₁` of `ambientPresheaf.value witnessVertTwo` (coming from `Δ[0]` and
-- `equivalenceCore Δ[1]`) to `JoinedTopLegEq` (`(legIso c).inv.app`) at two distinct transported
-- objects `w₀ ≠ w₁` of `(catInfinity.vertexEquiv witnessTopsVertex.1).1`.
example :
    ∃ w₀ w₁ : (catInfinity.vertexEquiv witnessTopsVertex.1).1 _⦋0⦌,
      let p₀ := ambientValueLiftPoint witnessBoundaryVertices.2 w₀
      let p₁ := ambientValueLiftPoint witnessBoundaryVertices.2 w₁
      w₀ ≠ w₁ ∧ p₀ ≠ p₁ ∧
      JoinedTopLegEq witnessTopsComp witnessBoundaryVertices.1 witnessBoundaryVertices.2 p₀
        (sideEdge (witnessTopActionPath p₀)) ∧
      JoinedTopLegEq witnessTopsComp witnessBoundaryVertices.1 witnessBoundaryVertices.2 p₁
        (sideEdge (witnessTopActionPath p₁)) := by
  obtain ⟨w₀, w₁, hwNe⟩ := witnessTwoDistinctObjects
  refine ⟨w₀, w₁, hwNe, ?_,
    joinedTop_legIso_inv_app witnessTopsComp rfl witnessRealizedJoin_oldFace
      witnessJoinObj_zero witnessJoinObj_two
      (ambientValueLiftPoint witnessBoundaryVertices.2 w₀) _ (sideEdge_eq _),
    joinedTop_legIso_inv_app witnessTopsComp rfl witnessRealizedJoin_oldFace
      witnessJoinObj_zero witnessJoinObj_two
      (ambientValueLiftPoint witnessBoundaryVertices.2 w₁) _ (sideEdge_eq _)⟩
  intro hp
  have := congrArg (fun q ↦ ULift.down
    ((eqToHom (congrArg ambientPresheaf.{1}.value witnessBoundaryVertices.2)).app (op ⦋0⦌) q)) hp
  rw [ambientValueLiftPoint_down, ambientValueLiftPoint_down] at this
  exact hwNe this

end

end HigherToposTheory.ShiftSection
