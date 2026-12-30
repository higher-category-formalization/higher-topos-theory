module

import all HigherToposTheory.Chapter6.EtaleRepresentabilityAssembly
import all HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import all HigherToposTheory.Chapter5.FreeCocompletionCriterion
import all HigherToposTheory.Chapter6.EtaleRepresentabilityTransport
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ActionReflection
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ActionPath
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ActionSquareHelpers
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.EtaleSliceData
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.EtaleSliceSectionEquiv
import all HigherToposTheory.Chapter6.TopologicalLocalizations.DiscreteSheafTest
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.TautologicalSquare
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.TautologicalRestriction
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.SliceCharts
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ChartPoints
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.RepresentableUnitIsoCore
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.TwoCylinderCoherence
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Fibers
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter2.CartesianMorphisms
import all LeanFormalizations.Quasicategories.ArrowHomotopyFull
import all LeanFormalizations.Quasicategories.FunctionSpaceVertices
import all HigherToposTheory.Chapter6.SheavesOnDisjointFamilies
import all HigherToposTheory.Chapter6.SquareCorners

section
open CategoryTheory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.EtaleRepresentabilityClassifier
open HigherToposTheory.EtaleRepresentabilityAssembly
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.ProperGeometricMorphisms
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleRepresentabilityAssembly
set_option backward.isDefEq.respectTransparency false

private theorem sliceIso (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌)
    (hY : IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv v.val).1)
    {T : (catInfinity.vertexEquiv v.val).1 _⦋0⦌} (ht : IsFinal _ T) :
    Nonempty (SSet.HomotopyCategory.mk
      ((etaleSliceFunctor hY).app (op ⦋0⦌) (etaleSliceVertex T)) ≅
      SSet.HomotopyCategory.mk v) := by
  have h := EtaleSliceFunctor.etaleSliceFunctor_at_final_isIso hY ht
  let e := EtaleSliceFunctor.undercategoryVertexEdge (EtaleSliceFunctor.etaleVertex hY)
    ((EtaleSliceFunctor.etaleSliceFunctor hY).app (op ⦋0⦌) (etaleSliceVertex T))
  have : IsIso (homMk e) := h
  have i := (mapHomotopyCategory EtaleSliceFunctor.lTopEt.{u}.ι).mapIso (asIso (homMk e))
  have hp := congrArg (fun (k : (EtaleSliceFunctor.sliceBase (catInfinity.vertexEquiv v.val).1).op ⟶
      (EtaleSliceFunctor.lTopEt.{u} : SSet.{u + 2})) ↦ k.app (op ⦋0⦌) (etaleSliceVertex T))
    (EtaleSliceFunctor.etaleSliceFunctor_comp_projection hY)
  have hv : lTopVertex (LTopStrict.of hY) = v := by
    apply Subtype.ext
    apply catInfinity.vertexEquiv.injective
    exact vertexEquiv_lTopVertex (LTopStrict.of hY)
  have hc := (EtaleSliceFunctor.classifiesCartesianFibration_sliceClassifier hY).classifiesLarge
  rw [← Category.assoc] at hc
  obtain ⟨j⟩ := (areHomotopic_etaleSliceFunctor hY hc).nonempty_mapHomotopyCategory_iso
  refine ⟨(j.app (SSet.HomotopyCategory.mk (etaleSliceVertex T))).symm ≪≫ ?_⟩
  change SSet.HomotopyCategory.mk
    (EtaleSliceFunctor.lTopEt.{u}.ι.app (op ⦋0⦌) ((EtaleSliceFunctor.sliceClassifier hY).app (op ⦋0⦌)
      (etaleSliceVertex T))) ≅ _
  rw [← hp]
  exact i.symm ≪≫ eqToIso (congrArg SSet.HomotopyCategory.mk hv)

end HigherToposTheory.EtaleRepresentabilityAssembly

end

section
/-! HTT 6.3.5.25, pp. 630–631. The tautological square used at the
representing object of the fiber, with its actual two components. -/

open CategoryTheory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.UniversalToposSheafMorphisms
open HigherToposTheory.SliceClassification
open HigherToposTheory.SiteSheaves (uliftEdge)
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleRepresentableUniversal
noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
  {U T : X _⦋0⦌} (f : X.Edge U T)

private abbrev pasteBase25 := SSet.yonedaEquiv.symm (uliftEdge f).edge

private abbrev pasteLeft25 := pasteBase25 f ≫ smallToLargeSheaves.{u} X

private abbrev pasteRep25 := pasteBase25 f ≫ etaleSliceOpFunctor hX ≫ lTopYoneda

/-- Restrict the single tautological transformation to the given arrow. -/
private def pasteChart25 :
    functorHomotopyObj (pasteLeft25 f) ⟶
      functorHomotopyObj (pasteRep25 hX f ≫ lTopSheafRestriction hX) :=
  natTransWhiskerLeft (pasteBase25 f) rfl rfl (tautSliceNatTrans hX)

private theorem pasteCartesian25 :
    IsCartesianHom (arrowEndpoint (largeSheaves.{u} X : SSet) 1) (pasteChart25 hX f) :=
  tautCartesian26 finalTautTest26 hX (pasteBase25 f)

omit [X.Quasicategory] in
private theorem pasteZero25 :
    (pasteBase25 f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = ULift.up U := by
  have h := (uliftEdge f).δ_one_yonedaEquiv_symm
  rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h
  have h' := congrArg SSet.yonedaEquiv h
  rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'

omit [X.Quasicategory] in
private theorem pasteOne25 :
    (pasteBase25 f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = ULift.up T :=
  one26 (uliftEdge f)

/-- Express the evaluated arrow in the coordinates of the original vertex.
This also fixes which way the two endpoint identifications are used. -/
private theorem pasteEval25 (i : (Δ[1] : SSet.{u + 2}) _⦋0⦌)
    (V : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X) _⦋0⦌)
    (hi : (pasteBase25 f).app (op ⦋0⦌) i = V) :
    evalNatTrans (pasteChart25 hX f) i =
      eqToHom (congrArg (fun x ↦ HomotopyCategory.mk
        ((smallToLargeSheaves.{u} X).app (op ⦋0⦌) x)) hi) ≫
      evalNatTrans (tautSliceNatTrans hX) V ≫
      eqToHom (congrArg (fun x ↦ HomotopyCategory.mk
        ((sliceRepresentableSheafFunctor hX).app (op ⦋0⦌) x)) hi.symm) := by
  unfold pasteChart25
  rw [evalNatTrans_natTransWhiskerLeft]
  subst V
  simp

private abbrev pasteObj25 (V : X _⦋0⦌) :=
  (etaleSliceOpFunctor hX ≫ lTopYoneda).app (op ⦋0⦌) (ULift.up V)

private abbrev pasteUnit25 (V : X _⦋0⦌) :
    HomotopyCategory.mk (j26 V) ⟶
      HomotopyCategory.mk ((lTopSheafRestriction hX).app (op ⦋0⦌) (pasteObj25 hX V)) :=
  evalNatTrans (tautSliceNatTrans hX) (ULift.up V)

/-- The class used by the chart calculation is invertible after Yoneda
identification. No identity normalization of that class is assumed. -/
private theorem pasteUnitIso25 (V : X _⦋0⦌) :
    IsIso (chartEquiv26 hX V ((etaleSliceOpFunctor hX).app (op ⦋0⦌) (ULift.up V))
      (pasteUnit25 hX V)) :=
  tautIso26 hX V

/-- Read a component of a square with these two side arrows at a specified
vertex of the original topos. -/
private def pasteAt25
    (c : functorHomotopyObj (pasteLeft25 f) ⟶
      functorHomotopyObj (pasteRep25 hX f ≫ lTopSheafRestriction hX))
    {i : (Δ[1] : SSet.{u + 2}) _⦋0⦌} {V : X _⦋0⦌}
    (hi : (pasteBase25 f).app (op ⦋0⦌) i = ULift.up V) :
    HomotopyCategory.mk (j26 V) ⟶
      HomotopyCategory.mk ((lTopSheafRestriction hX).app (op ⦋0⦌) (pasteObj25 hX V)) :=
  eqToHom (congrArg (fun x ↦ HomotopyCategory.mk
    ((smallToLargeSheaves.{u} X).app (op ⦋0⦌) x)) hi.symm) ≫
  evalNatTrans c i ≫
  eqToHom (congrArg (fun x ↦ HomotopyCategory.mk
    ((sliceRepresentableSheafFunctor hX).app (op ⦋0⦌) x)) hi)

private theorem pasteAtChart25 {i : (Δ[1] : SSet.{u + 2}) _⦋0⦌} {V : X _⦋0⦌}
    (hi : (pasteBase25 f).app (op ⦋0⦌) i = ULift.up V) :
    pasteAt25 hX f (pasteChart25 hX f) hi = pasteUnit25 hX V := by
  unfold pasteAt25
  rw [pasteEval25 hX f i _ hi]
  unfold pasteUnit25
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]

private theorem pasteEndpoints25 :
    pasteAt25 hX f (pasteChart25 hX f) (pasteZero25 f) = pasteUnit25 hX U ∧
    pasteAt25 hX f (pasteChart25 hX f) (pasteOne25 f) = pasteUnit25 hX T :=
  ⟨pasteAtChart25 hX f (pasteZero25 f), pasteAtChart25 hX f (pasteOne25 f)⟩

omit [X.Quasicategory] in
private theorem pasteObjEq25 (V : X _⦋0⦌) :
    pasteObj25 hX V = lTopRepresentable (etaleSliceObj hX V) := by
  unfold lTopRepresentable
  rw [lTopVertex_etaleSliceObj]
  rfl

omit [X.Quasicategory] in
/-- Identify the edge before restriction. The same opposite-edge calculation
as in the restricted square of .26 applies before composing with R. -/
private theorem pasteRepEq25 :
    pasteRep25 hX f =
      lTopRepresentableEdge (X := etaleSliceObj hX T) (Y := etaleSliceObj hX U)
        (isInverseImageFunctor_etaleSliceMap hX f) := by
  rw [lTopRepresentableEdge_eq, lTopEdge_etaleSliceMap, yonedaEquiv_symm_etaleSliceEdge,
    opLiftedEdgeMap, liftEdge26, Category.assoc _ _ (etaleSliceFunctor hX)]
  exact (Category.assoc (pasteBase25 f) (etaleSliceOpFunctor hX) lTopYoneda).symm.trans
    (congrArg (· ≫ lTopYoneda)
      (reverseEdge _ _ (opFunctor_map_etaleSliceOpFunctor_eq hX) (pasteBase25 f)).symm)

omit [X.Quasicategory] in
private theorem pasteRepresented25 : IsRepresentableByEtaleMorphism (pasteRep25 hX f) := by
  obtain ⟨π, hπ, het⟩ := isEtaleLeftGeometricMorphism_etaleSliceMap hX f
  refine ⟨_, _, π, het, ?_⟩
  have hrep : lTopRepresentableEdge (X := etaleSliceObj hX T) (Y := etaleSliceObj hX U)
      (.of_geometricMorphism π) = lTopRepresentableEdge (X := etaleSliceObj hX T)
        (Y := etaleSliceObj hX U) (isInverseImageFunctor_etaleSliceMap hX f) := by
    unfold lTopRepresentableEdge
    simp only [hπ]
  rw [pasteRepEq25, ← hrep]
  exact AreHomotopic.refl _

omit [X.Quasicategory] in
end
end HigherToposTheory.EtaleRepresentableUniversal

end

section
open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.SliceClassification
open HigherToposTheory.SiteSheaves (uliftEdge)
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleRepresentabilityAssembly
noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! HTT 6.3.5.25, pp. 630–631. Identify the chosen fiber with its
representable before lifting the tautological point. The second edge of
the composition triangle below is the curry of the given pullback itself. -/

/-- The comparison with the fiber projection, followed by the original
square. Recording the composition triangle keeps the path in the square. -/
private def FiberFactorization25 {C : SSet.{u}} {a b t : C _⦋0⦌}
    (δ : Edge a b) (π : Edge b t) (q : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (s : Edge v w) : Prop :=
  let m := functionSpaceVertexEquiv _ C (SSet.yonedaEquiv.symm π.edge)
  ∃ (e : Edge v m) (D : Edge m w),
    IsIso (homMk e) ∧ (e.map (arrowEndpoint C 0)).edge = δ.edge ∧
    (e.map (arrowEndpoint C 1)).edge = (Edge.id t).edge ∧
    SSet.yonedaEquiv.symm D.edge = curry q ∧
    homMk e ≫ homMk D = homMk s ∧ Nonempty (Edge.CompStruct e D s)

/-- Precompose the given pullback by the equivalence over the identity.
Choose a representative of the composite with the prescribed bottom edge. -/
private theorem squareOverSection25 {C : SSet.{u}} [C.Quasicategory]
    {a b t x y : C _⦋0⦌} {π : Edge b t} {k : Edge b x} {η : Edge t y} {r : Edge x y}
    {q : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hs : IsSquareWithSides q π k η r) (hp : IsPullbackSquare q)
    (p : Edge a t) (δ : Edge a b) (hi : IsIso (homMk δ))
    (h : homMk p = homMk δ ≫ homMk π)
    {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    (hv : p.edge = (arrowVertexEdge v).edge) (hw : r.edge = (arrowVertexEdge w).edge) :
    ∃ s : Edge v w, IsCartesianHom (arrowEndpoint C 1) (homMk s) ∧
      (s.map (arrowEndpoint C 1)).edge = η.edge ∧
      (∃ top : Edge a x, (s.map (arrowEndpoint C 0)).edge = top.edge ∧
        homMk top = homMk δ ≫ homMk k) ∧ FiberFactorization25 δ π q s := by
  have := functorSimplicialSet_quasicategory (Δ[1] : SSet.{u}) C
  let : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  let m := functionSpaceVertexEquiv _ C (SSet.yonedaEquiv.symm π.edge)
  have hm : π.edge = (arrowVertexEdge m).edge := by
    unfold m
    rw [arrowVertexEdge_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
  obtain ⟨_, ht⟩ := exists_square_of_comp_eq p δ (Edge.id t) π
    (by rw [HomotopyCategory.homMk_id, Category.comp_id, h])
  obtain ⟨v', m', e, -, hv', he₀, he₁, hm'⟩ := HigherToposTheory.exists_edge_of_square
    ht.left ht.top ht.bottom ht.right
  have hv'eq : v' = v := arrowVertex_ext (hv'.symm.trans hv)
  subst v'
  have hm'eq : m' = m := arrowVertex_ext (hm'.symm.trans hm)
  subst m'
  have he : IsIso (homMk e) := isIso_arrowHom _
    (isIso_homMk_of_edge_eq δ (e.map (arrowEndpoint C 0)) he₀ hi)
    (isIso_of_edge_eq_id (f := e.map (arrowEndpoint C 1)) he₁)
  obtain ⟨m'', w', D, hD, hm'', hD₀, hD₁, hw'⟩ := HigherToposTheory.exists_edge_of_square
    hs.left hs.top hs.bottom hs.right
  have hm''eq : m'' = m := arrowVertex_ext (hm''.symm.trans hm)
  subst m''
  have hw'eq : w' = w := arrowVertex_ext (hw'.symm.trans hw)
  subst w'
  have cart : IsCartesianHom (arrowEndpoint C 1) (homMk D) := by
    rw [isCartesianHom_homMk_iff, hD, isCartesianEdge_arrowTarget_iff_isPullbackSquare,
      uncurry_curry]
    exact hp
  obtain ⟨z, hz⟩ := SliceClassification.exists_homMk_eq (homMk e ≫ homMk D)
  have h₁ : t = (arrowEndpoint C 1).app (op ⦋0⦌) v := by
    rw [← p.tgt_eq, hv, (arrowVertexEdge v).tgt_eq]
  have h₂ : y = (arrowEndpoint C 1).app (op ⦋0⦌) w := by
    rw [← r.tgt_eq, hw, (arrowVertexEdge w).tgt_eq]
  obtain ⟨s, hsz, hs₁⟩ := exists_edge_map_eq (arrowEndpoint C 1) z (η.ofEq h₁ h₂) (by
    rw [← mapHomotopyCategory_map_homMk, hz, Functor.map_comp]
    exact (homMk_comp_of_edge_eq_id (d := e.map (arrowEndpoint C 1))
      (g := D.map (arrowEndpoint C 1)) (f := η.ofEq h₁ h₂) he₁ hD₁).symm)
  have hcomp := (hsz.trans hz).symm
  obtain ⟨τ⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcomp
  refine ⟨s, ?_, congrArg Edge.edge hs₁, ?_, e, D, he, he₀.symm, he₁.symm, hD, hcomp, ⟨τ⟩⟩
  · rw [← hcomp]
    exact cart.comp_iff.2 (isCartesianHom_of_isIso he)
  · have ha : (arrowEndpoint C 0).app (op ⦋0⦌) v = a := by
      rw [← p.src_eq, hv, (arrowVertexEdge v).src_eq]
    have hx : (arrowEndpoint C 0).app (op ⦋0⦌) w = x := by
      rw [← r.src_eq, hw, (arrowVertexEdge w).src_eq]
    let top := (s.map (arrowEndpoint C 0)).ofEq ha hx
    let σ := τ.map (arrowEndpoint C 0)
    have htop : Edge.CompStruct δ k top :=
      ⟨σ.simplex, σ.d₂.trans he₀.symm, σ.d₀.trans hD₀.symm, σ.d₁⟩
    exact ⟨top, rfl, (HomotopyCategory.homMk_comp_homMk htop).symm⟩

/-- The Cartesian input to the lift of the tautological point in HTT 6.3.5.25.
The source is the image of the specified map to the final object. The bottom
edge is literally the chosen section, and the top represents the chosen point. -/
private theorem genericSquare25
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    {X : SSet.{u + 1}} [X.Quasicategory] {hX : IsInfinityTopos.{u, u + 1} X}
    {T : X _⦋0⦌} (ht : IsFinal X T)
    {η : Edge (smallToLargeSheavesObj.{u} X T)
      ((lTopSheafRestriction hX).app (op ⦋0⦌) (edgeTgt α))}
    (d : EtaleFiberData α hX (smallToLargeSheavesObj X T) η) (f : X.Edge d.repObj T) :
    let C := (largeSheaves.{u} X : SSet.{u + 2})
    let v := functionSpaceVertexEquiv _ C
      (SSet.yonedaEquiv.symm (uliftEdge f).edge ≫ smallToLargeSheaves.{u} X)
    let w := ((ihom Δ[1]).map (lTopSheafRestriction hX)).app (op ⦋0⦌)
      (functionSpaceVertexEquiv _ _ α)
    ∃ s : Edge v w, IsCartesianHom (arrowEndpoint C 1) (homMk s) ∧
      (s.map (arrowEndpoint C 1)).edge = η.edge ∧
      (∃ top : Edge (smallToLargeSheavesObj X d.repObj)
          ((lTopSheafRestriction hX).app (op ⦋0⦌) (edgeSrc α)),
        (s.map (arrowEndpoint C 0)).edge = top.edge ∧
        homMk top = homMk d.δX ≫ homMk d.topEdge) ∧
      FiberFactorization25 d.δX d.proj d.square s := by
  obtain ⟨a⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2
    (isFinal_smallToLargeSheavesObj hX ht)).isTerminal_homotopyCategory
  let p := (uliftEdge f).map (smallToLargeSheaves.{u} X)
  have h : homMk p = homMk d.δX ≫ homMk d.proj := a.hom_ext _ _
  intro C v w
  refine squareOverSection25 d.sides d.isPullback p d.δX d.isIso_δX h
    (v := v) (w := w) ?_ ?_
  · dsimp only [v, C, p]
    rw [arrowVertexEdge_functionSpaceVertexEquiv, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Edge.map_edge]
  · dsimp only [w]
    rw [functionSpaceVertexEquiv_post, arrowVertexEdge_functionSpaceVertexEquiv,
      SSet.yonedaEquiv_comp, lTopEdgeRestricted, Edge.map_edge, Edge.mk'_edge]


end
end HigherToposTheory.EtaleRepresentabilityAssembly

end

section
/-! HTT 6.3.5.25, pp. 630–631. The equivalence giving the section is
fixed before the fiber is represented. Use that same edge at the bottom
of the comparison, and supply the triangle for the literal two squares. -/

open CategoryTheory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.UniversalToposSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.EtaleRepresentableUniversal
open HigherToposTheory.SliceClassification
open scoped Simplicial

universe u v

namespace HigherToposTheory.EtaleRepresentabilityAssembly
noncomputable section

set_option backward.isDefEq.respectTransparency false

section Endpoints

variable {C D : SSet.{v}} (R : C ⟶ D) {p : (Δ[1] : SSet.{v}) ⟶ D}
  {ρ : (Δ[1] : SSet.{v}) ⟶ C}

private abbrev triangleVertex25 {A : SSet.{v}} (r : (Δ[1] : SSet.{v}) ⟶ A) :=
  functionSpaceVertexEquiv _ _ r

private abbrev triangleTarget25 {A : SSet.{v}} (r : (Δ[1] : SSet.{v}) ⟶ A) :=
  (arrowEndpoint A 1).app (op ⦋0⦌) (triangleVertex25 r)

private abbrev trianglePost25 (r : (Δ[1] : SSet.{v}) ⟶ C) :=
  ((ihom Δ[1]).map R).app (op ⦋0⦌) (triangleVertex25 r)

/-- Change only the target vertex of the chart to the one used by the lift. -/
private abbrev chartForLift25 (c : Edge (triangleVertex25 p) (triangleVertex25 (ρ ≫ R))) :
    Edge (triangleVertex25 p) (trianglePost25 R ρ) :=
  c.ofEq rfl (functionSpaceVertexEquiv_post ρ R).symm

/-- Evaluation at 1, with the target identified by postcomposition as in
`GenericLift.component`. The underlying 1-simplex is unchanged. -/
private abbrev triangleBottom25 (s : Edge (triangleVertex25 p) (trianglePost25 R ρ)) :
    Edge (triangleTarget25 p) (R.app (op ⦋0⦌) (triangleTarget25 ρ)) :=
  (s.map (arrowEndpoint D 1)).ofEq rfl
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (LeanFormalizations.Quasicategories.arrowEndpoint_postcomp 1 R) (op ⦋0⦌))
      (triangleVertex25 ρ))

private theorem triangleTargetEq25 {A : SSet.{v}} (r : (Δ[1] : SSet.{v}) ⟶ A) :
    triangleTarget25 r = r.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) :=
  eval_functorHomotopyObj r _

/-- Read the class of an actual bottom edge after identifying the two
vertices of the diagram. -/
private theorem triangleEval25 [D.Quasicategory] {q : (Δ[1] : SSet.{v}) ⟶ D}
    (c : Edge (triangleVertex25 p) (triangleVertex25 q))
    {a b : D _⦋0⦌} (k : Edge a b)
    (ha : p.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = a)
    (hb : q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b)
    (hk : (c.map (arrowEndpoint D 1)).edge = k.edge) :
    eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫
      evalNatTrans (F := p) (G := q) (homMk c) (stdSimplex.obj₀Equiv.symm 1) ≫
      eqToHom (congrArg HomotopyCategory.mk hb) = homMk k := by
  unfold evalNatTrans
  rw [mapHomotopyCategory_map_homMk]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  exact EtaleRepresentableUniversal.eqToHom_homMk_eqToHom
    (c.map (arrowEndpoint D 1)) k hk _ _

end Endpoints

variable {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
  {X : SSet.{u + 1}} [X.Quasicategory] {hX : IsInfinityTopos.{u, u + 1} X}
  {U T : X _⦋0⦌} {η : Edge (smallToLargeSheavesObj.{u} X T)
    ((lTopSheafRestriction hX).app (op ⦋0⦌) (edgeTgt α))}

private theorem triangleRight25 (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})) :
    α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = edgeTgt α := by
  have h := one26 (Edge.mk' (SSet.yonedaEquiv α))
  rw [Edge.mk'_edge, Equiv.symm_apply_apply] at h
  exact h

private theorem triangleLeft25 (f : X.Edge U T) :
    (pasteLeft25 f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      smallToLargeSheavesObj X T :=
  congrArg ((smallToLargeSheaves.{u} X).app (op ⦋0⦌)) (pasteOne25 f)

/-- The chart representative is arbitrary. Only its class enters the
calculation, but the triangle has its literal bottom edge as first side. -/
private theorem triangleOfSection25 (f : X.Edge U T)
    (g₀ : Edge (pasteObj25 hX T) (edgeTgt α)) (hi : IsIso (homMk g₀))
    (hη : homMk η = pasteUnit25 hX T ≫ (mapHomotopyCategory (lTopSheafRestriction hX)).map
      (homMk g₀))
    (c : Edge (triangleVertex25 (pasteLeft25 f))
      (triangleVertex25 (pasteRep25 hX f ≫ lTopSheafRestriction hX)))
    (hc : homMk c = pasteChart25 hX f)
    (s : Edge (triangleVertex25 (pasteLeft25 f)) (trianglePost25 (lTopSheafRestriction hX) α))
    (hb : (s.map (arrowEndpoint (largeSheaves.{u} X : SSet) 1)).edge = η.edge) :
    let R := lTopSheafRestriction hX
    ∃ g : Edge (triangleTarget25 (pasteRep25 hX f)) (triangleTarget25 α),
      g.edge = g₀.edge ∧ IsIso (homMk g) ∧
      Nonempty (Edge.CompStruct (triangleBottom25 R (chartForLift25 R c))
        (g.map R) (triangleBottom25 R s)) := by
  intro R
  have hρ : (pasteRep25 hX f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = pasteObj25 hX T :=
    congrArg ((etaleSliceOpFunctor hX ≫ lTopYoneda).app (op ⦋0⦌)) (pasteOne25 f)
  let g := g₀.ofEq ((triangleTargetEq25 _).trans hρ).symm
    ((triangleTargetEq25 α).trans (triangleRight25 α)).symm
  let k := (triangleBottom25 R (chartForLift25 R c)).ofEq
    ((triangleTargetEq25 _).trans (triangleLeft25 f))
    (congrArg (R.app (op ⦋0⦌)) ((triangleTargetEq25 _).trans hρ))
  have hk : homMk k = pasteUnit25 hX T := by
    have h := triangleEval25 c k (triangleLeft25 f) (congrArg (R.app (op ⦋0⦌)) hρ) rfl
    rw [hc] at h
    exact h.symm.trans (pasteEndpoints25 hX f).2
  have he : homMk k ≫ homMk (g₀.map R) = homMk η := by
    rw [hk, hη, mapHomotopyCategory_map_homMk]
  obtain ⟨τ⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq he
  exact ⟨g, rfl, isIso_homMk_of_edge_eq g₀ g rfl hi,
    ⟨⟨τ.simplex, τ.d₂, τ.d₀, τ.d₁.trans hb.symm⟩⟩⟩

/-- Supply the lower triangle for the lift, retaining the Cartesian square,
its two evaluations and its factorization through the chosen fiber. -/
private theorem genericTriangle25 (ht : IsFinal X T)
    (d : EtaleFiberData α hX (smallToLargeSheavesObj X T) η) (f : X.Edge d.repObj T)
    (g₀ : Edge (pasteObj25 hX T) (edgeTgt α)) (hi : IsIso (homMk g₀))
    (hη : homMk η = pasteUnit25 hX T ≫ (mapHomotopyCategory (lTopSheafRestriction hX)).map
      (homMk g₀))
    (c : Edge (triangleVertex25 (pasteLeft25 f))
      (triangleVertex25 (pasteRep25 hX f ≫ lTopSheafRestriction hX)))
    (hc : homMk c = pasteChart25 hX f) :
    let R := lTopSheafRestriction hX
    let D := (largeSheaves.{u} X : SSet.{u + 2})
    ∃ s : Edge (triangleVertex25 (pasteLeft25 f)) (trianglePost25 R α),
      IsCartesianHom (arrowEndpoint D 1) (homMk s) ∧
      (s.map (arrowEndpoint D 1)).edge = η.edge ∧
      (∃ top : Edge (smallToLargeSheavesObj X d.repObj) (R.app (op ⦋0⦌) (edgeSrc α)),
        (s.map (arrowEndpoint D 0)).edge = top.edge ∧
        homMk top = homMk d.δX ≫ homMk d.topEdge) ∧
      FiberFactorization25 d.δX d.proj d.square s ∧
      eqToHom (congrArg HomotopyCategory.mk (triangleLeft25 f).symm) ≫
        evalNatTrans (F := pasteLeft25 f) (G := α ≫ R)
          (homMk (s.ofEq rfl (functionSpaceVertexEquiv_post α R))) (stdSimplex.obj₀Equiv.symm 1) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (congrArg (R.app (op ⦋0⦌)) (triangleRight25 α))) = homMk η ∧
      ∃ g : Edge (triangleTarget25 (pasteRep25 hX f)) (triangleTarget25 α),
        g.edge = g₀.edge ∧ IsIso (homMk g) ∧
        Nonempty (Edge.CompStruct (triangleBottom25 R (chartForLift25 R c))
          (g.map R) (triangleBottom25 R s)) := by
  intro R D
  obtain ⟨s, hcart, hb, htop, hfac⟩ := genericSquare25 ht d f
  refine ⟨s, hcart, hb, htop, hfac, ?_, triangleOfSection25 f g₀ hi hη c hc s hb⟩
  exact triangleEval25 (p := pasteLeft25 f) (q := α ≫ R)
    (s.ofEq rfl (functionSpaceVertexEquiv_post α R)) η (triangleLeft25 f)
    (congrArg (R.app (op ⦋0⦌)) (triangleRight25 α)) hb


end
end HigherToposTheory.EtaleRepresentabilityAssembly

end
