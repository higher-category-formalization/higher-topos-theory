module
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictTransfer
import all HigherToposTheory.Chapter4.IdempotentCoherence
import all HigherToposTheory.Chapter6.LTopCoherentNerve
import all HigherToposTheory.Chapter6.LTopEdges
import all HigherToposTheory.Chapter6.LTopEtaleDuality
import all HigherToposTheory.Chapter6.LTopPushouts
import all HigherToposTheory.Chapter7.ProperGeometricMorphisms
import all HigherToposTheory.Chapter7.ToposSquareCoherence

/-!
HTT 6.3.5.13 (b″), pp. 623–626. Terminal shift comparison following
Keima Akasaka (`@Yonoha`), Hub #4060 comment 8021263839.

On the strict `LTop` square `lTopSquare` of `StrictMate.exists_strictMate` and its
defining equality `w : f.inverseImage ≫ ρ.inverseImage = i ≫ k`, the actual
comparison natural isomorphism on homotopy categories obtained by composing the
two triangular isomorphisms from its coherent nerve (in the `legIso` orientation
of `ApexTriangles.lean`, composite to long edge) agrees on the nose with
`eqToIso (strictComm w)`, so the checked left-adjointability of `StrictMate`
applies directly to that actual square.
-/

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.ShiftSection
noncomputable section

open EtaleTransition SliceClassification EtaleSliceFunctor
open ProperGeometricMorphisms ToposSquareCoherence CoherentNerveBoundaryFillers

set_option backward.isDefEq.respectTransparency false

/-- Read a 2-simplex filler of `LTop.{u}` in `Cat∞`, oriented from the composite
to the long edge (matching `ApexTriangles.legIso`). -/
private def strictLegIso {x y z : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    {r : Edge x y} {e : Edge y z} {r' : Edge x z}
    (c : Edge.CompStruct r e r') :
    mapHomotopyCategory (edgeInverseImage r) ⋙ mapHomotopyCategory (edgeInverseImage e) ≅
      mapHomotopyCategory (edgeInverseImage r') := by
  apply Iso.symm
  refine natIsoOfTwoSimplex (C₀ := catInfinity.vertexEquiv x.1)
    (C₁ := catInfinity.vertexEquiv y.1) (C₂ := catInfinity.vertexEquiv z.1)
    (SSet.yonedaEquiv.symm c.simplex.1) ?_ ?_ ?_
  all_goals
    dsimp only [edgeInverseImage]
    rw [Equiv.symm_apply_apply]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  · exact (congrArg Subtype.val c.d₂).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
  · exact (congrArg Subtype.val c.d₀).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
  · exact (congrArg Subtype.val c.d₁).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm

private abbrev squareAcross : Δ[2] ⟶ Sq.{v} := lift (stdSimplex.σ 1) (stdSimplex.σ 0)
private abbrev squareDown : Δ[2] ⟶ Sq.{v} := lift (stdSimplex.σ 0) (stdSimplex.σ 1)
private abbrev squareDiagHom : Δ[1] ⟶ Sq.{v} := lift (𝟙 _) (𝟙 _)

private theorem squareTriangle_faces :
    stdSimplex.δ 2 ≫ squareAcross.{v} = horiz 0 ∧
    stdSimplex.δ 0 ≫ squareAcross.{v} = vert 1 ∧
    stdSimplex.δ 1 ≫ squareAcross.{v} = squareDiagHom ∧
    stdSimplex.δ 2 ≫ squareDown.{v} = vert 0 ∧
    stdSimplex.δ 0 ≫ squareDown.{v} = horiz 1 ∧
    stdSimplex.δ 1 ≫ squareDown.{v} = squareDiagHom := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply CartesianMonoidalCategory.hom_ext <;>
    apply SSet.yonedaEquiv.injective <;> apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl

/-- Corner `(a, b)` of a square `σ : Sq.{u + 2} ⟶ LTop.{u}`. -/
private def lTopSqVertex (σ : Sq.{u + 2} ⟶ (LTop.{u} : SSet.{u + 2})) (a b : Fin 2) :
    (LTop.{u} : SSet.{u + 2}) _⦋0⦌ :=
  σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm b)

private def lTopSqHoriz (σ : Sq.{u + 2} ⟶ (LTop.{u} : SSet.{u + 2})) (b : Fin 2) :
    Edge (lTopSqVertex σ 0 b) (lTopSqVertex σ 1 b) :=
  Edge.mk (SSet.yonedaEquiv (horiz b ≫ σ))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
      apply congrArg (σ.app (op ⦋0⦌))
      apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro m <;> fin_cases m <;> rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
      apply congrArg (σ.app (op ⦋0⦌))
      apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro m <;> fin_cases m <;> rfl)

private def lTopSqVert (σ : Sq.{u + 2} ⟶ (LTop.{u} : SSet.{u + 2})) (a : Fin 2) :
    Edge (lTopSqVertex σ a 0) (lTopSqVertex σ a 1) :=
  Edge.mk (SSet.yonedaEquiv (vert a ≫ σ))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
      apply congrArg (σ.app (op ⦋0⦌))
      apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro m <;> fin_cases m <;> rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
      apply congrArg (σ.app (op ⦋0⦌))
      apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro m <;> fin_cases m <;> rfl)

private def lTopSqDiag (σ : Sq.{u + 2} ⟶ (LTop.{u} : SSet.{u + 2})) :
    Edge (lTopSqVertex σ 0 0) (lTopSqVertex σ 1 1) :=
  Edge.mk (SSet.yonedaEquiv (squareDiagHom ≫ σ))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
      apply congrArg (σ.app (op ⦋0⦌))
      apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro m <;> fin_cases m <;> rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
      apply congrArg (σ.app (op ⦋0⦌))
      apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro m <;> fin_cases m <;> rfl)

/-- The lower-left triangle `(0, 0) → (0, 1) → (1, 1)` (`vert 0` followed by `horiz 1`). -/
private def lTopSqDownComp (σ : Sq.{u + 2} ⟶ (LTop.{u} : SSet.{u + 2})) :
    Edge.CompStruct (lTopSqVert σ 0) (lTopSqHoriz σ 1) (lTopSqDiag σ) :=
  Edge.CompStruct.mk (SSet.yonedaEquiv (squareDown ≫ σ))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, squareTriangle_faces.2.2.2.1]; rfl)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, squareTriangle_faces.2.2.2.2.1]; rfl)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, squareTriangle_faces.2.2.2.2.2]; rfl)

/-- The upper-right triangle `(0, 0) → (1, 0) → (1, 1)` (`horiz 0` followed by `vert 1`). -/
private def lTopSqAcrossComp (σ : Sq.{u + 2} ⟶ (LTop.{u} : SSet.{u + 2})) :
    Edge.CompStruct (lTopSqHoriz σ 0) (lTopSqVert σ 1) (lTopSqDiag σ) :=
  Edge.CompStruct.mk (SSet.yonedaEquiv (squareAcross ≫ σ))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, squareTriangle_faces.1]; rfl)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, squareTriangle_faces.2.1]; rfl)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, squareTriangle_faces.2.2.1]; rfl)

/-- The actual comparison natural isomorphism of a square `σ : Sq.{u + 2} ⟶ LTop.{u}` on
homotopy categories, oriented from `(0, 0) → (0, 1) → (1, 1)` (`vert 0` then `horiz 1`)
to `(0, 0) → (1, 0) → (1, 1)` (`horiz 0` then `vert 1`) to match `eqToIso (strictComm w)`. -/
private def lTopSqComparisonIso (σ : Sq.{u + 2} ⟶ (LTop.{u} : SSet.{u + 2})) :
    mapHomotopyCategory (edgeInverseImage (lTopSqVert σ 0)) ⋙
      mapHomotopyCategory (edgeInverseImage (lTopSqHoriz σ 1)) ≅
    mapHomotopyCategory (edgeInverseImage (lTopSqHoriz σ 0)) ⋙
      mapHomotopyCategory (edgeInverseImage (lTopSqVert σ 1)) :=
  strictLegIso (lTopSqDownComp σ) ≪≫ (strictLegIso (lTopSqAcrossComp σ)).symm

/-- Left-adjointability of an actual square `σ : Sq.{u + 2} ⟶ LTop.{u}` with its coherent-nerve
commutativity witness `lTopSqComparisonIso σ`. -/
private def IsLeftAdjointableLTopSquare (σ : Sq.{u + 2} ⟶ (LTop.{u} : SSet.{u + 2})) : Prop :=
  IsLeftAdjointableSquare (p' := edgeInverseImage (lTopSqHoriz σ 0))
    (q' := edgeInverseImage (lTopSqVert σ 0))
    (p := edgeInverseImage (lTopSqHoriz σ 1))
    (q := edgeInverseImage (lTopSqVert σ 1))
    (lTopSqComparisonIso σ)

private theorem coherentNerveTrianglePath_map {D E : SmallSimplicialCategory.{u + 2}}
    (t₀ : (Δ[2] : SSet.{u + 2}) ⟶ simplicialNerveFunctor.obj D) (F : D ⟶ E)
    (h : ∃ a, coherentNerveTrianglePath t₀ = SSet.const a) :
    ∃ b, coherentNerveTrianglePath (t₀ ≫ simplicialNerveFunctor.map F) = SSet.const b := by
  obtain ⟨a, ha⟩ := h
  refine ⟨(F.map _ _).app (op ⦋0⦌) a, ?_⟩
  unfold coherentNerveTrianglePath
  change trianglePath ≫ ((SSet.yonedaEquiv t₀).map (node 0) (node 2) ≫ F.map _ _) = _
  rw [← Category.assoc]
  change coherentNerveTrianglePath t₀ ≫ F.map _ _ = _
  rw [ha, SSet.const_comp]
  rfl

private theorem coherentNerveTrianglePath_lTopSquare
    {X₀ Y₀ M₀ D₀ : LTopStrict.{u}}
    {g : X₀.val.1 ⟶ Y₀.val.1} {i : X₀.val.1 ⟶ M₀.val.1}
    {r : Y₀.val.1 ⟶ D₀.val.1} {k : M₀.val.1 ⟶ D₀.val.1}
    (hg : IsInverseImageFunctor g) (hi : IsInverseImageFunctor i)
    (hr : IsInverseImageFunctor r) (hk : IsInverseImageFunctor k) (w : g ≫ r = i ≫ k)
    (t : (Δ[2] : SSet.{u + 2}) ⟶ Sq.{u + 2}) :
    ∃ a, coherentNerveTrianglePath (t ≫ lTopSquare hg hi hr hk w ≫ LTop.{u}.ι) =
      SSet.const a := by
  let g₀ := squareIsoNerve.hom ≫ CategoryTheory.nerveMap (commSquareDiagram (LTopStrict.hom hg)
    (LTopStrict.hom hi) (LTopStrict.hom hr) (LTopStrict.hom hk)
    (by rw [LTopStrict.hom_comp, LTopStrict.hom_comp]; simp only [w]))
  have hs : t ≫ lTopSquare hg hi hr hk w ≫ LTop.{u}.ι =
      ((t ≫ g₀) ≫ ordinaryToSimplicialNerve LTopStrict.{u}) ≫
        simplicialNerveFunctor.map lTopSubcategory.{u}.inclusion := by
    simp only [lTopSquare, Category.assoc, lTopNerveIso_hom_ι, g₀]
  rw [hs]
  apply coherentNerveTrianglePath_map
  have hEq : (t ≫ g₀) ≫ ordinaryToSimplicialNerve LTopStrict.{u} =
      SSet.yonedaEquiv.symm ((ordinaryToSimplicialNerve LTopStrict.{u}).app (op ⦋2⦌)
        (SSet.yonedaEquiv (t ≫ g₀))) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [hEq]
  exact coherentNerveTrianglePath_ordinaryToSimplicialNerve (D := lTopSimplicial.{u}) _

private theorem catInfinity_edgeEquiv_symm_lTopEdge {A B : LTopStrict.{u}}
    {f : A.val.1 ⟶ B.val.1} (hf : IsInverseImageFunctor f) :
    ((catInfinity.edgeEquiv.{u + 1} A.val B.val).symm f).val =
      SSet.yonedaEquiv.symm (lTopEdge hf).edge ≫ LTop.{u}.ι := by
  have h : (catInfinity.edgeEquiv.{u + 1} A.val B.val).symm f =
      ⟨SSet.yonedaEquiv.symm ((lTopEdge hf).map LTop.{u}.ι).edge,
        coherentEdge_property (lTopEdge hf)⟩ := by
    apply (catInfinity.edgeEquiv.{u + 1} A.val B.val).injective
    rw [Equiv.apply_symm_apply]
    exact (lTopEdgeFunctor_lTopEdge hf).symm
  refine (congrArg Subtype.val h).trans ?_
  dsimp only
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]

private def lTopSquareRawDiagEdge {X₀ Y₀ M₀ D₀ : LTopStrict.{u}}
    {g : X₀.val.1 ⟶ Y₀.val.1} {i : X₀.val.1 ⟶ M₀.val.1}
    {r : Y₀.val.1 ⟶ D₀.val.1} {k : M₀.val.1 ⟶ D₀.val.1}
    (hg : IsInverseImageFunctor g) (hi : IsInverseImageFunctor i)
    (hr : IsInverseImageFunctor r) (hk : IsInverseImageFunctor k) (w : g ≫ r = i ≫ k) :
    Edge (lTopVertex X₀) (lTopVertex D₀) := by
  let C := (LTop.{u} : SSet.{u + 2})
  let s := lTopSquare hg hi hr hk w
  let σ := SSet.yonedaEquiv (squareDown ≫ s)
  have hSides := isSquareWithSides_lTopSquare hg hi hr hk w
  have hd₂ : C.δ 2 σ = (lTopEdge hi).edge := by
    dsimp only [σ]
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, squareTriangle_faces.2.2.2.1,
      ← hSides.top, Equiv.apply_symm_apply]
  have hd₀ : C.δ 0 σ = (lTopEdge hk).edge := by
    dsimp only [σ]
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, squareTriangle_faces.2.2.2.2.1,
      ← hSides.right, Equiv.apply_symm_apply]
  have hd₁ : C.δ 1 σ = SSet.yonedaEquiv (squareDiagHom ≫ s) := by
    dsimp only [σ]
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, squareTriangle_faces.2.2.2.2.2]
  have hsrc : C.δ 1 (SSet.yonedaEquiv (squareDiagHom ≫ s)) = lTopVertex X₀ := by
    rw [← hd₁]
    exact (ConcreteCategory.congr_hom (C.δ_comp_δ (by decide : (1 : Fin 2) ≤ 1)) σ).symm.trans
      ((congrArg (C.δ 1) hd₂).trans (lTopEdge hi).src_eq)
  have htgt : C.δ 0 (SSet.yonedaEquiv (squareDiagHom ≫ s)) = lTopVertex D₀ := by
    rw [← hd₁]
    exact (ConcreteCategory.congr_hom (C.δ_comp_δ (by decide : (0 : Fin 2) ≤ 0)) σ).trans
      ((congrArg (C.δ 0) hd₀).trans (lTopEdge hk).tgt_eq)
  exact ⟨SSet.yonedaEquiv (squareDiagHom ≫ s), hsrc, htgt⟩

private theorem lTopSquare_diag_eq {X₀ Y₀ M₀ D₀ : LTopStrict.{u}}
    {g : X₀.val.1 ⟶ Y₀.val.1} {i : X₀.val.1 ⟶ M₀.val.1}
    {r : Y₀.val.1 ⟶ D₀.val.1} {k : M₀.val.1 ⟶ D₀.val.1}
    (hg : IsInverseImageFunctor g) (hi : IsInverseImageFunctor i)
    (hr : IsInverseImageFunctor r) (hk : IsInverseImageFunctor k) (w : g ≫ r = i ≫ k) :
    squareDiagHom ≫ lTopSquare hg hi hr hk w =
      SSet.yonedaEquiv.symm (lTopEdge (hi.comp hk)).edge := by
  let s := lTopSquare hg hi hr hk w
  let d := lTopSquareRawDiagEdge hg hi hr hk w
  have hSides := isSquareWithSides_lTopSquare hg hi hr hk w
  have hd_val : ((catInfinity.edgeEquiv.{u + 1} X₀.val D₀.val).symm (lTopEdgeFunctor d)).val =
      squareDiagHom ≫ s ≫ LTop.{u}.ι := by
    unfold lTopEdgeFunctor
    rw [Equiv.symm_apply_apply]
    change SSet.yonedaEquiv.symm (d.map LTop.{u}.ι).edge = _
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (squareDiagHom ≫ s)) ≫ LTop.{u}.ι = _
    rw [Equiv.symm_apply_apply, Category.assoc]
  obtain ⟨hd_eq, -⟩ := natIsoOfTwoSimplex_of_constant_path
    (C₀ := X₀.val) (C₁ := M₀.val) (C₂ := D₀.val) (f := i) (g := k) (h := lTopEdgeFunctor d)
    (squareDown ≫ s ≫ LTop.{u}.ι)
    (by
      rw [← Category.assoc, squareTriangle_faces.2.2.2.1, ← Category.assoc, ← hSides.top]
      exact (catInfinity_edgeEquiv_symm_lTopEdge hi).symm)
    (by
      rw [← Category.assoc, squareTriangle_faces.2.2.2.2.1, ← Category.assoc, ← hSides.right]
      exact (catInfinity_edgeEquiv_symm_lTopEdge hk).symm)
    (by
      rw [← Category.assoc, squareTriangle_faces.2.2.2.2.2]
      exact hd_val.symm)
    (coherentNerveTrianglePath_lTopSquare hg hi hr hk w squareDown)
  have hd_edge : d = lTopEdge (hi.comp hk) :=
    lTopEdgeFunctor_injective (hd_eq.trans (lTopEdgeFunctor_lTopEdge (hi.comp hk)).symm)
  have h1 : d.edge = (lTopEdge (hi.comp hk)).edge := congrArg Edge.edge hd_edge
  change squareDiagHom ≫ s = _
  rw [← h1]
  exact (Equiv.symm_apply_apply SSet.yonedaEquiv (squareDiagHom ≫ s)).symm

/-- Direct lower-left triangular isomorphism on `(X₀.val.1, M₀.val.1, D₀.val.1)` from
`squareDown ≫ lTopSquare hg hi hr hk w ≫ LTop.{u}.ι`, oriented from composite to diagonal. -/
private def lTopSquareDownNatIso {X₀ Y₀ M₀ D₀ : LTopStrict.{u}}
    {g : X₀.val.1 ⟶ Y₀.val.1} {i : X₀.val.1 ⟶ M₀.val.1}
    {r : Y₀.val.1 ⟶ D₀.val.1} {k : M₀.val.1 ⟶ D₀.val.1}
    (hg : IsInverseImageFunctor g) (hi : IsInverseImageFunctor i)
    (hr : IsInverseImageFunctor r) (hk : IsInverseImageFunctor k) (w : g ≫ r = i ≫ k) :
    mapHomotopyCategory i ⋙ mapHomotopyCategory k ≅ mapHomotopyCategory (i ≫ k) :=
  let hSides := isSquareWithSides_lTopSquare hg hi hr hk w
  (natIsoOfTwoSimplex (C₀ := X₀.val) (C₁ := M₀.val) (C₂ := D₀.val)
    (f := i) (g := k) (h := i ≫ k)
    (squareDown ≫ lTopSquare hg hi hr hk w ≫ LTop.{u}.ι)
    (by
      rw [← Category.assoc, squareTriangle_faces.2.2.2.1, ← Category.assoc, ← hSides.top]
      exact (catInfinity_edgeEquiv_symm_lTopEdge hi).symm)
    (by
      rw [← Category.assoc, squareTriangle_faces.2.2.2.2.1, ← Category.assoc, ← hSides.right]
      exact (catInfinity_edgeEquiv_symm_lTopEdge hk).symm)
    (by
      rw [← Category.assoc, squareTriangle_faces.2.2.2.2.2, ← Category.assoc,
        lTopSquare_diag_eq hg hi hr hk w]
      exact (catInfinity_edgeEquiv_symm_lTopEdge (hi.comp hk)).symm)).symm

/-- Direct upper-right triangular isomorphism on `(X₀.val.1, Y₀.val.1, D₀.val.1)` from
`squareAcross ≫ lTopSquare hg hi hr hk w ≫ LTop.{u}.ι`, oriented from composite to diagonal. -/
private def lTopSquareAcrossNatIso {X₀ Y₀ M₀ D₀ : LTopStrict.{u}}
    {g : X₀.val.1 ⟶ Y₀.val.1} {i : X₀.val.1 ⟶ M₀.val.1}
    {r : Y₀.val.1 ⟶ D₀.val.1} {k : M₀.val.1 ⟶ D₀.val.1}
    (hg : IsInverseImageFunctor g) (hi : IsInverseImageFunctor i)
    (hr : IsInverseImageFunctor r) (hk : IsInverseImageFunctor k) (w : g ≫ r = i ≫ k) :
    mapHomotopyCategory g ⋙ mapHomotopyCategory r ≅ mapHomotopyCategory (i ≫ k) :=
  let hSides := isSquareWithSides_lTopSquare hg hi hr hk w
  (natIsoOfTwoSimplex (C₀ := X₀.val) (C₁ := Y₀.val) (C₂ := D₀.val)
    (f := g) (g := r) (h := i ≫ k)
    (squareAcross ≫ lTopSquare hg hi hr hk w ≫ LTop.{u}.ι)
    (by
      rw [← Category.assoc, squareTriangle_faces.1, ← Category.assoc, ← hSides.left]
      exact (catInfinity_edgeEquiv_symm_lTopEdge hg).symm)
    (by
      rw [← Category.assoc, squareTriangle_faces.2.1, ← Category.assoc, ← hSides.bottom]
      exact (catInfinity_edgeEquiv_symm_lTopEdge hr).symm)
    (by
      rw [← Category.assoc, squareTriangle_faces.2.2.1, ← Category.assoc,
        lTopSquare_diag_eq hg hi hr hk w]
      exact (catInfinity_edgeEquiv_symm_lTopEdge (hi.comp hk)).symm)).symm

private theorem eqToIso_strictComm_of_const_isos
    {X Y M D : SSet.{u + 1}}
    {g : X ⟶ Y} {i : X ⟶ M} {r : Y ⟶ D} {k : M ⟶ D} {d : X ⟶ D}
    (iDown : mapHomotopyCategory d ≅ mapHomotopyCategory i ⋙ mapHomotopyCategory k)
    (iAcross : mapHomotopyCategory d ≅ mapHomotopyCategory g ⋙ mapHomotopyCategory r)
    (hDownEq : d = i ≫ k) (hAcrossEq : d = g ≫ r)
    (hDown : iDown = eqToIso (congrArg mapHomotopyCategory hDownEq) ≪≫ eqToIso (map_comp_eq i k))
    (hAcross : iAcross =
      eqToIso (congrArg mapHomotopyCategory hAcrossEq) ≪≫ eqToIso (map_comp_eq g r))
    (w : g ≫ r = i ≫ k) :
    iDown.symm ≪≫ iAcross.symm.symm = eqToIso (strictComm w) := by
  subst hDown hAcross hDownEq
  apply Iso.ext
  ext x
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    eqToIso.hom, eqToIso.inv, eqToHom_app, eqToHom_trans]

/-- On the exact carriers `(X₀.val.1, Y₀.val.1, M₀.val.1, D₀.val.1)`, composing the two
triangular natural isomorphisms from the coherent nerve of `lTopSquare hg hi hr hk w`
agrees on the nose with `eqToIso (strictComm w)`. -/
private theorem lTopSquare_natIso_eq_strictComm {X₀ Y₀ M₀ D₀ : LTopStrict.{u}}
    {g : X₀.val.1 ⟶ Y₀.val.1} {i : X₀.val.1 ⟶ M₀.val.1}
    {r : Y₀.val.1 ⟶ D₀.val.1} {k : M₀.val.1 ⟶ D₀.val.1}
    (hg : IsInverseImageFunctor g) (hi : IsInverseImageFunctor i)
    (hr : IsInverseImageFunctor r) (hk : IsInverseImageFunctor k) (w : g ≫ r = i ≫ k) :
    lTopSquareDownNatIso hg hi hr hk w ≪≫ (lTopSquareAcrossNatIso hg hi hr hk w).symm =
      eqToIso (strictComm w) := by
  obtain ⟨hD_eq, hD_iso⟩ := natIsoOfTwoSimplex_of_constant_path
    (C₀ := X₀.val) (C₁ := M₀.val) (C₂ := D₀.val) (f := i) (g := k) (h := i ≫ k)
    (squareDown ≫ lTopSquare hg hi hr hk w ≫ LTop.{u}.ι) _ _ _
    (coherentNerveTrianglePath_lTopSquare hg hi hr hk w squareDown)
  obtain ⟨hA_eq, hA_iso⟩ := natIsoOfTwoSimplex_of_constant_path
    (C₀ := X₀.val) (C₁ := Y₀.val) (C₂ := D₀.val) (f := g) (g := r) (h := i ≫ k)
    (squareAcross ≫ lTopSquare hg hi hr hk w ≫ LTop.{u}.ι) _ _ _
    (coherentNerveTrianglePath_lTopSquare hg hi hr hk w squareAcross)
  exact eqToIso_strictComm_of_const_isos _ _ hD_eq hA_eq hD_iso hA_iso w

private theorem catInfinity_edgeEquiv_cast {C₁ C₂ D₁ D₂ : SmallQuasicategory.{u + 1}}
    (hC : C₁ = C₂) (hD : D₁ = D₂)
    (e₁ : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from C₁) D₁)
    (e₂ : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from C₂) D₂)
    (he : e₁.val = e₂.val) :
    catInfinity.edgeEquiv C₁ D₁ e₁ =
      eqToHom (congrArg Subtype.val hC) ≫
        catInfinity.edgeEquiv C₂ D₂ e₂ ≫
        eqToHom (congrArg Subtype.val hD).symm := by
  subst hC hD
  obtain rfl : e₁ = e₂ := Subtype.ext he
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem edgeInverseImage_lTopEdge {A B : LTopStrict.{u}}
    {f : A.val.1 ⟶ B.val.1} (hf : IsInverseImageFunctor f) :
    edgeInverseImage (lTopEdge hf) =
      eqToHom (congrArg Subtype.val (vertexEquiv_lTopVertex A)) ≫
        f ≫
        eqToHom (congrArg Subtype.val (vertexEquiv_lTopVertex B)).symm := by
  refine (catInfinity_edgeEquiv_cast (vertexEquiv_lTopVertex A) (vertexEquiv_lTopVertex B)
    (coherentEdgeOfEdge ((lTopEdge hf).map LTop.{u}.ι))
    ⟨SSet.yonedaEquiv.symm ((lTopEdge hf).map LTop.{u}.ι).edge,
      coherentEdge_property (lTopEdge hf)⟩ rfl).trans ?_
  rw [show catInfinity.edgeEquiv A.val B.val
      ⟨SSet.yonedaEquiv.symm ((lTopEdge hf).map LTop.{u}.ι).edge,
        coherentEdge_property (lTopEdge hf)⟩ = lTopEdgeFunctor (lTopEdge hf) from rfl,
    lTopEdgeFunctor_lTopEdge]

private theorem isLeftAdjointableSquare_strictComm_eqToHom_iff
    {X' Y' M' D' X Y M D : SSet.{u + 1}}
    (eX : X' = X) (eY : Y' = Y) (eM : M' = M) (eD : D' = D)
    {g' : X' ⟶ Y'} {i' : X' ⟶ M'} {r' : Y' ⟶ D'} {k' : M' ⟶ D'}
    {g : X ⟶ Y} {i : X ⟶ M} {r : Y ⟶ D} {k : M ⟶ D}
    (hg : g' = eqToHom eX ≫ g ≫ eqToHom eY.symm)
    (hi : i' = eqToHom eX ≫ i ≫ eqToHom eM.symm)
    (hr : r' = eqToHom eY ≫ r ≫ eqToHom eD.symm)
    (hk : k' = eqToHom eM ≫ k ≫ eqToHom eD.symm)
    (w' : g' ≫ r' = i' ≫ k') (w : g ≫ r = i ≫ k) :
    IsLeftAdjointableSquare (p' := g') (q' := i') (p := k') (q := r') (eqToIso (strictComm w')) ↔
      IsLeftAdjointableSquare (p' := g) (q' := i) (p := k) (q := r) (eqToIso (strictComm w)) := by
  subst eX eY eM eD
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg hi hr hk
  subst hg hi hr hk
  exact Iff.rfl

-- Checking both triangle transports entails reducing the four strict edge identifications.
set_option maxHeartbeats 400000 in
/-- For any two `Edge.CompStruct` triangles `cDown` and `cAcross` realizing the `squareDown`
and `squareAcross` faces of `lTopSquare hg hi hr hk w`, the composite comparison isomorphism
`strictLegIso cDown ≪≫ (strictLegIso cAcross).symm` agrees on the nose with `eqToIso (strictComm w')`
for the strict equality `w'` of `edgeInverseImage` functors, and its left-adjointability is
equivalent to `IsLeftAdjointableSquare (eqToIso (strictComm w))`. -/
private theorem strictLegIso_lTopSquare_eq_strictComm
    {X₀ Y₀ M₀ D₀ : LTopStrict.{u}}
    {g : X₀.val.1 ⟶ Y₀.val.1} {i : X₀.val.1 ⟶ M₀.val.1}
    {r : Y₀.val.1 ⟶ D₀.val.1} {k : M₀.val.1 ⟶ D₀.val.1}
    (hg : IsInverseImageFunctor g) (hi : IsInverseImageFunctor i)
    (hr : IsInverseImageFunctor r) (hk : IsInverseImageFunctor k) (w : g ≫ r = i ≫ k)
    {v₀₀ v₁₀ v₀₁ v₁₁ : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    {eg : Edge v₀₀ v₁₀} {ei : Edge v₀₀ v₀₁} {er : Edge v₁₀ v₁₁} {ek : Edge v₀₁ v₁₁}
    {ed : Edge v₀₀ v₁₁}
    (cDown : Edge.CompStruct ei ek ed)
    (cAcross : Edge.CompStruct eg er ed)
    (hDown : cDown.simplex = SSet.yonedaEquiv (squareDown ≫ lTopSquare hg hi hr hk w))
    (hAcross : cAcross.simplex = SSet.yonedaEquiv (squareAcross ≫ lTopSquare hg hi hr hk w)) :
    ∃ w' : edgeInverseImage eg ≫ edgeInverseImage er = edgeInverseImage ei ≫ edgeInverseImage ek,
      strictLegIso cDown ≪≫ (strictLegIso cAcross).symm = eqToIso (strictComm w') ∧
      (IsLeftAdjointableSquare (p' := edgeInverseImage eg) (q' := edgeInverseImage ei)
          (p := edgeInverseImage ek) (q := edgeInverseImage er)
          (strictLegIso cDown ≪≫ (strictLegIso cAcross).symm) ↔
        IsLeftAdjointableSquare (p' := g) (q' := i) (p := k) (q := r)
          (eqToIso (strictComm w))) := by
  let s := lTopSquare hg hi hr hk w
  have hDownVal : SSet.yonedaEquiv.symm cDown.simplex.1 = squareDown ≫ s ≫ LTop.{u}.ι := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, hDown, ← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  have hAcrossVal : SSet.yonedaEquiv.symm cAcross.simplex.1 = squareAcross ≫ s ≫ LTop.{u}.ι := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, hAcross, ← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  have hConstDown : ∃ a, coherentNerveTrianglePath (SSet.yonedaEquiv.symm cDown.simplex.1) =
      SSet.const a := by
    rw [hDownVal]
    exact coherentNerveTrianglePath_lTopSquare hg hi hr hk w squareDown
  have hConstAcross : ∃ a, coherentNerveTrianglePath (SSet.yonedaEquiv.symm cAcross.simplex.1) =
      SSet.const a := by
    rw [hAcrossVal]
    exact coherentNerveTrianglePath_lTopSquare hg hi hr hk w squareAcross
  obtain ⟨hDownEq, hDownIso⟩ := natIsoOfTwoSimplex_of_constant_path
    (C₀ := catInfinity.vertexEquiv v₀₀.1)
    (C₁ := catInfinity.vertexEquiv v₀₁.1)
    (C₂ := catInfinity.vertexEquiv v₁₁.1)
    (f := edgeInverseImage ei) (g := edgeInverseImage ek) (h := edgeInverseImage ed)
    (SSet.yonedaEquiv.symm cDown.simplex.1)
    (by
      dsimp only [edgeInverseImage]
      rw [Equiv.symm_apply_apply]
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact (congrArg Subtype.val cDown.d₂).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm)
    (by
      dsimp only [edgeInverseImage]
      rw [Equiv.symm_apply_apply]
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact (congrArg Subtype.val cDown.d₀).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm)
    (by
      dsimp only [edgeInverseImage]
      rw [Equiv.symm_apply_apply]
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact (congrArg Subtype.val cDown.d₁).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm)
    hConstDown
  obtain ⟨hAcrossEq, hAcrossIso⟩ := natIsoOfTwoSimplex_of_constant_path
    (C₀ := catInfinity.vertexEquiv v₀₀.1)
    (C₁ := catInfinity.vertexEquiv v₁₀.1)
    (C₂ := catInfinity.vertexEquiv v₁₁.1)
    (f := edgeInverseImage eg) (g := edgeInverseImage er) (h := edgeInverseImage ed)
    (SSet.yonedaEquiv.symm cAcross.simplex.1)
    (by
      dsimp only [edgeInverseImage]
      rw [Equiv.symm_apply_apply]
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact (congrArg Subtype.val cAcross.d₂).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm)
    (by
      dsimp only [edgeInverseImage]
      rw [Equiv.symm_apply_apply]
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact (congrArg Subtype.val cAcross.d₀).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm)
    (by
      dsimp only [edgeInverseImage]
      rw [Equiv.symm_apply_apply]
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact (congrArg Subtype.val cAcross.d₁).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm)
    hConstAcross
  let w' : edgeInverseImage eg ≫ edgeInverseImage er = edgeInverseImage ei ≫ edgeInverseImage ek :=
    hAcrossEq.symm.trans hDownEq
  have hIsoEq : strictLegIso cDown ≪≫ (strictLegIso cAcross).symm = eqToIso (strictComm w') :=
    eqToIso_strictComm_of_const_isos _ _ hDownEq hAcrossEq hDownIso hAcrossIso w'
  refine ⟨w', hIsoEq, ?_⟩
  rw [hIsoEq]
  have hSides := isSquareWithSides_lTopSquare hg hi hr hk w
  have hei_edge : ei.edge = (lTopEdge hi).edge := by
    rw [← cDown.d₂, hDown, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
      squareTriangle_faces.2.2.2.1, ← hSides.top, Equiv.apply_symm_apply]
  have hek_edge : ek.edge = (lTopEdge hk).edge := by
    rw [← cDown.d₀, hDown, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
      squareTriangle_faces.2.2.2.2.1, ← hSides.right, Equiv.apply_symm_apply]
  have heg_edge : eg.edge = (lTopEdge hg).edge := by
    rw [← cAcross.d₂, hAcross, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
      squareTriangle_faces.1, ← hSides.left, Equiv.apply_symm_apply]
  have her_edge : er.edge = (lTopEdge hr).edge := by
    rw [← cAcross.d₀, hAcross, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
      squareTriangle_faces.2.1, ← hSides.bottom, Equiv.apply_symm_apply]
  have hv₀₀ : v₀₀ = lTopVertex X₀ :=
    ei.src_eq.symm.trans ((congrArg ((LTop.{u} : SSet.{u + 2}).δ 1) hei_edge).trans
      (lTopEdge hi).src_eq)
  have hv₁₀ : v₁₀ = lTopVertex Y₀ :=
    eg.tgt_eq.symm.trans ((congrArg ((LTop.{u} : SSet.{u + 2}).δ 0) heg_edge).trans
      (lTopEdge hg).tgt_eq)
  have hv₀₁ : v₀₁ = lTopVertex M₀ :=
    ei.tgt_eq.symm.trans ((congrArg ((LTop.{u} : SSet.{u + 2}).δ 0) hei_edge).trans
      (lTopEdge hi).tgt_eq)
  have hv₁₁ : v₁₁ = lTopVertex D₀ :=
    ek.tgt_eq.symm.trans ((congrArg ((LTop.{u} : SSet.{u + 2}).δ 0) hek_edge).trans
      (lTopEdge hk).tgt_eq)
  subst hv₀₀ hv₁₀ hv₀₁ hv₁₁
  obtain rfl : eg = lTopEdge hg := Edge.ext heg_edge
  obtain rfl : ei = lTopEdge hi := Edge.ext hei_edge
  obtain rfl : er = lTopEdge hr := Edge.ext her_edge
  obtain rfl : ek = lTopEdge hk := Edge.ext hek_edge
  exact isLeftAdjointableSquare_strictComm_eqToHom_iff
    (congrArg Subtype.val (vertexEquiv_lTopVertex X₀))
    (congrArg Subtype.val (vertexEquiv_lTopVertex Y₀))
    (congrArg Subtype.val (vertexEquiv_lTopVertex M₀))
    (congrArg Subtype.val (vertexEquiv_lTopVertex D₀))
    (edgeInverseImage_lTopEdge hg) (edgeInverseImage_lTopEdge hi)
    (edgeInverseImage_lTopEdge hr) (edgeInverseImage_lTopEdge hk) w' w

/-- Canonical `lTopEdge` triangular `CompStruct`s on `lTopSquare hg hi hr hk w`. -/
private def lTopSquareDownEdgeComp {X₀ Y₀ M₀ D₀ : LTopStrict.{u}}
    {g : X₀.val.1 ⟶ Y₀.val.1} {i : X₀.val.1 ⟶ M₀.val.1}
    {r : Y₀.val.1 ⟶ D₀.val.1} {k : M₀.val.1 ⟶ D₀.val.1}
    (hg : IsInverseImageFunctor g) (hi : IsInverseImageFunctor i)
    (hr : IsInverseImageFunctor r) (hk : IsInverseImageFunctor k) (w : g ≫ r = i ≫ k) :
    Edge.CompStruct (lTopEdge hi) (lTopEdge hk) (lTopEdge (hi.comp hk)) :=
  Edge.CompStruct.mk (SSet.yonedaEquiv (squareDown ≫ lTopSquare hg hi hr hk w))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, squareTriangle_faces.2.2.2.1,
        ← (isSquareWithSides_lTopSquare hg hi hr hk w).top, Equiv.apply_symm_apply])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, squareTriangle_faces.2.2.2.2.1,
        ← (isSquareWithSides_lTopSquare hg hi hr hk w).right, Equiv.apply_symm_apply])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, squareTriangle_faces.2.2.2.2.2,
        lTopSquare_diag_eq hg hi hr hk w, Equiv.apply_symm_apply])

private def lTopSquareAcrossEdgeComp {X₀ Y₀ M₀ D₀ : LTopStrict.{u}}
    {g : X₀.val.1 ⟶ Y₀.val.1} {i : X₀.val.1 ⟶ M₀.val.1}
    {r : Y₀.val.1 ⟶ D₀.val.1} {k : M₀.val.1 ⟶ D₀.val.1}
    (hg : IsInverseImageFunctor g) (hi : IsInverseImageFunctor i)
    (hr : IsInverseImageFunctor r) (hk : IsInverseImageFunctor k) (w : g ≫ r = i ≫ k) :
    Edge.CompStruct (lTopEdge hg) (lTopEdge hr) (lTopEdge (hi.comp hk)) :=
  Edge.CompStruct.mk (SSet.yonedaEquiv (squareAcross ≫ lTopSquare hg hi hr hk w))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, squareTriangle_faces.1,
        ← (isSquareWithSides_lTopSquare hg hi hr hk w).left, Equiv.apply_symm_apply])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, squareTriangle_faces.2.1,
        ← (isSquareWithSides_lTopSquare hg hi hr hk w).bottom, Equiv.apply_symm_apply])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, squareTriangle_faces.2.2.1,
        lTopSquare_diag_eq hg hi hr hk w, Equiv.apply_symm_apply])

/-- Specialization of `strictLegIso_lTopSquare_eq_strictComm` to `lTopSqComparisonIso` and
`IsLeftAdjointableLTopSquare`. -/
private theorem lTopSqComparisonIso_lTopSquare
    {X₀ Y₀ M₀ D₀ : LTopStrict.{u}}
    {g : X₀.val.1 ⟶ Y₀.val.1} {i : X₀.val.1 ⟶ M₀.val.1}
    {r : Y₀.val.1 ⟶ D₀.val.1} {k : M₀.val.1 ⟶ D₀.val.1}
    (hg : IsInverseImageFunctor g) (hi : IsInverseImageFunctor i)
    (hr : IsInverseImageFunctor r) (hk : IsInverseImageFunctor k) (w : g ≫ r = i ≫ k) :
    let s := lTopSquare hg hi hr hk w
    ∃ w' : edgeInverseImage (lTopSqHoriz s 0) ≫ edgeInverseImage (lTopSqVert s 1) =
        edgeInverseImage (lTopSqVert s 0) ≫ edgeInverseImage (lTopSqHoriz s 1),
      lTopSqComparisonIso s = eqToIso (strictComm w') ∧
      (IsLeftAdjointableLTopSquare s ↔
        IsLeftAdjointableSquare (p' := g) (q' := i) (p := k) (q := r)
          (eqToIso (strictComm w))) :=
  strictLegIso_lTopSquare_eq_strictComm hg hi hr hk w
    (lTopSqDownComp (lTopSquare hg hi hr hk w))
    (lTopSqAcrossComp (lTopSquare hg hi hr hk w)) rfl rfl

/-- On the strict `LTop` pushout square `s = lTopSquare ... w` of `StrictMate.exists_strictMate`,
the actual comparison natural isomorphism obtained by composing the two coherent-nerve
triangular isomorphisms agrees with `eqToIso (strictComm w)` (both directly on `(X, Y, M, D)`
and in the `legIso` / `edgeInverseImage` presentation), so the checked left-adjointability of
`StrictMate` applies to the actual square `s` alongside `StrictTransfer`'s pushout comparison. -/
private theorem exists_strictMateWitness
    {X Y : SSet.{u + 1}} [Y.Quasicategory]
    (f : GeometricMorphism.{u, u + 1} Y X)
    {U : X _⦋0⦌}
    [(sliceOver U).Quasicategory]
    [(sliceOver (f.inverseImage.app (op ⦋0⦌) U)).Quasicategory]
    (π : GeometricMorphism.{u, u + 1} (sliceOver U) X)
    (η : AdjunctionUnitTransformation (sliceProj U) π.inverseImage)
    (hη : η.IsUnit)
    (ρ : GeometricMorphism.{u, u + 1} (sliceOver (f.inverseImage.app (op ⦋0⦌) U)) Y)
    (θ : AdjunctionUnitTransformation (sliceProj (f.inverseImage.app (op ⦋0⦌) U)) ρ.inverseImage)
    (hθ : θ.IsUnit) :
    ∃ (M : SSet.{u + 1}) (hM : IsInfinityTopos.{u, u + 1} M) (i : X ⟶ M)
      (t : M ⟶ sliceOver U)
      (k : M ⟶ sliceOver (f.inverseImage.app (op ⦋0⦌) U))
      (hi : IsInverseImageFunctor i) (hk : IsInverseImageFunctor k)
      (w : f.inverseImage ≫ ρ.inverseImage = i ≫ k) (o : M _⦋0⦌) (α : Edge o (i.app (op ⦋0⦌) U)),
      let s := lTopSquare (X := .of π.targetTopos) (Y := .of ρ.targetTopos)
        (M := .of hM) (D := .of ρ.sourceTopos) (.of_geometricMorphism f) hi
        (.of_geometricMorphism ρ) hk w
      Mono i ∧ trivialKanFibrations t ∧ i ≫ t = π.inverseImage ∧ IsFinal M o ∧
        t.app (op ⦋1⦌) α.edge = (sliceUnitSection η).edge ∧
        k.app (op ⦋1⦌) α.edge = (sliceUnitSection θ).edge ∧
        IsPushoutSquare s ∧
        (lTopSquareDownNatIso (X₀ := .of π.targetTopos) (Y₀ := .of ρ.targetTopos)
            (M₀ := .of hM) (D₀ := .of ρ.sourceTopos) (.of_geometricMorphism f) hi
            (.of_geometricMorphism ρ) hk w ≪≫
          (lTopSquareAcrossNatIso (X₀ := .of π.targetTopos) (Y₀ := .of ρ.targetTopos)
            (M₀ := .of hM) (D₀ := .of ρ.sourceTopos) (.of_geometricMorphism f) hi
            (.of_geometricMorphism ρ) hk w).symm =
          eqToIso (strictComm w)) ∧
        IsLeftAdjointableSquare (p' := f.inverseImage) (q' := i) (p := k)
          (q := ρ.inverseImage)
          (lTopSquareDownNatIso (X₀ := .of π.targetTopos) (Y₀ := .of ρ.targetTopos)
            (M₀ := .of hM) (D₀ := .of ρ.sourceTopos) (.of_geometricMorphism f) hi
            (.of_geometricMorphism ρ) hk w ≪≫
            (lTopSquareAcrossNatIso (X₀ := .of π.targetTopos) (Y₀ := .of ρ.targetTopos)
              (M₀ := .of hM) (D₀ := .of ρ.sourceTopos) (.of_geometricMorphism f) hi
              (.of_geometricMorphism ρ) hk w).symm) ∧
        (∃ w' : edgeInverseImage (lTopSqHoriz s 0) ≫ edgeInverseImage (lTopSqVert s 1) =
            edgeInverseImage (lTopSqVert s 0) ≫ edgeInverseImage (lTopSqHoriz s 1),
          lTopSqComparisonIso s = eqToIso (strictComm w')) ∧
        IsLeftAdjointableLTopSquare s ∧
        (∀ {v₀₀ v₁₀ v₀₁ v₁₁ : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
          {eg : Edge v₀₀ v₁₀} {ei : Edge v₀₀ v₀₁} {er : Edge v₁₀ v₁₁} {ek : Edge v₀₁ v₁₁}
          {ed : Edge v₀₀ v₁₁}
          (cDown : Edge.CompStruct ei ek ed) (cAcross : Edge.CompStruct eg er ed),
          cDown.simplex = SSet.yonedaEquiv (squareDown ≫ s) →
          cAcross.simplex = SSet.yonedaEquiv (squareAcross ≫ s) →
          (∃ w' : edgeInverseImage eg ≫ edgeInverseImage er =
              edgeInverseImage ei ≫ edgeInverseImage ek,
            strictLegIso cDown ≪≫ (strictLegIso cAcross).symm = eqToIso (strictComm w')) ∧
          IsLeftAdjointableSquare (p' := edgeInverseImage eg) (q' := edgeInverseImage ei)
            (p := edgeInverseImage ek) (q := edgeInverseImage er)
            (strictLegIso cDown ≪≫ (strictLegIso cAcross).symm)) ∧
        (∀ t' : Sq ⟶ (LTop.{u} : SSet.{u + 2}), IsPushoutSquare t' →
          horiz 0 ≫ s = horiz 0 ≫ t' → vert 0 ≫ s = vert 0 ≫ t' → Compared s t') := by
  obtain ⟨M, hM, i, t, k, hi, hk, w, o, α, hmono, ht, hit, ho, htα, hkα, hpo, hm, hcmp⟩ :=
    exists_strictMateComparison f π η hη ρ θ hθ
  have hNat := lTopSquare_natIso_eq_strictComm (X₀ := .of π.targetTopos)
    (Y₀ := .of ρ.targetTopos) (M₀ := .of hM) (D₀ := .of ρ.sourceTopos)
    (.of_geometricMorphism f) hi (.of_geometricMorphism ρ) hk w
  obtain ⟨wSq, hSqEq, hSqIff⟩ := lTopSqComparisonIso_lTopSquare (X₀ := .of π.targetTopos)
    (Y₀ := .of ρ.targetTopos) (M₀ := .of hM) (D₀ := .of ρ.sourceTopos)
    (.of_geometricMorphism f) hi (.of_geometricMorphism ρ) hk w
  refine ⟨M, hM, i, t, k, hi, hk, w, o, α, hmono, ht, hit, ho, htα, hkα, hpo,
    hNat, hNat.symm ▸ hm, ⟨wSq, hSqEq⟩, hSqIff.2 hm, ?_, hcmp⟩
  intro v₀₀ v₁₀ v₀₁ v₁₁ eg ei er ek ed cDown cAcross hD hA
  obtain ⟨w', hw'Eq, hw'Iff⟩ := strictLegIso_lTopSquare_eq_strictComm
    (X₀ := .of π.targetTopos) (Y₀ := .of ρ.targetTopos)
    (M₀ := .of hM) (D₀ := .of ρ.sourceTopos)
    (.of_geometricMorphism f) hi (.of_geometricMorphism ρ) hk w
    cDown cAcross hD hA
  exact ⟨⟨w', hw'Eq⟩, hw'Iff.2 hm⟩

end
end HigherToposTheory.ShiftSection
