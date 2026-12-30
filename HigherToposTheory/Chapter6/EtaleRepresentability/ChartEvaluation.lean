module

import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import LeanFormalizations.Quasicategories.KanReplacement
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter6.SquareCorners
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.ArrowPullbacks
import HigherToposTheory.Chapter6.SquareShapeComparison
import HigherToposTheory.Chapter7.PullbackSquareFibres
import LeanFormalizations.Quasicategories.CylinderMappingFiber
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import HigherToposTheory.Chapter1.CoherentRealizationHoms
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter6.EtaleRepresentabilityTransport
import HigherToposTheory.Chapter6.LTopUniversalSheafMorphisms
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter3.PointedSpacesClassifier
import HigherToposTheory.Chapter5.LocallySmallYoneda
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.YonedaValueUniverse
import HigherToposTheory.Chapter6.LTopSubcategory
import HigherToposTheory.Chapter7.YonedaPathComponents
import LeanFormalizations.Quasicategories.FunctionSpaceVertices

section
section
open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial
universe u
namespace HigherToposTheory.EtaleGroupoidResolution
noncomputable section
set_option backward.isDefEq.respectTransparency false
private abbrev liftedValue (x : spaces.{u+1} _⦋0⦌) :=
  toKanHomotopyCategory.obj ((SSet.uliftFunctor.{u+2,u+1}).obj (spaces.vertexEquiv x).obj)
end
end HigherToposTheory.EtaleGroupoidResolution
end

section
open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial
universe u
namespace HigherToposTheory.EtaleGroupoidResolution
open SliceClassification
noncomputable section
set_option backward.isDefEq.respectTransparency false
private abbrev Sq (C : SSet.{u}) := (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C

/-- A composition in the arrow category over the specified bottom triangle. -/
private def Pasted {C : SSet.{u}} (s t o : Sq C) (σ : C _⦋2⦌) : Prop :=
  ∃ P : (Δ[2] : SSet.{u}) ⟶ (ihom Δ[1]).obj C,
    stdSimplex.δ 2 ≫ P = curry s ∧ stdSimplex.δ 0 ≫ P = curry t ∧
    stdSimplex.δ 1 ≫ P = curry o ∧ P ≫ arrowEndpoint C 1 = SSet.yonedaEquiv.symm σ

private theorem fillOver {A C : SSet.{u}} (p : A ⟶ C) [InnerFibration p]
    (l r : (Δ[1] : SSet.{u}) ⟶ A) (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (join : stdSimplex.δ (0 : Fin 2) ≫ l = stdSimplex.δ (1 : Fin 2) ≫ r)
    (hl : l ≫ p = stdSimplex.δ 2 ≫ σ) (hr : r ≫ p = stdSimplex.δ 0 ≫ σ) :
    ∃ P : (Δ[2] : SSet.{u}) ⟶ A, stdSimplex.δ 2 ≫ P = l ∧ stdSimplex.δ 0 ≫ P = r ∧ P ≫ p = σ := by
  let a' := horn₂₁.isPushout.desc (l) (r) join
  have h₂ : horn₂₁.ι₀₁ ≫ a' = l := horn₂₁.isPushout.inl_desc _ _ _
  have h₀ : horn₂₁.ι₁₂ ≫ a' = r := horn₂₁.isPushout.inr_desc _ _ _
  have d₂ : horn₂₁.ι₀₁.{u} ≫ (horn 2 1).ι = stdSimplex.δ (2 : Fin 3) := by simp
  have d₀ : horn₂₁.ι₁₂.{u} ≫ (horn 2 1).ι = stdSimplex.δ (0 : Fin 3) := by simp
  have sq : CommSq a' (horn 2 1).ι p (σ) := ⟨by
    apply horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, h₂, ← Category.assoc, d₂, hl]
    · rw [← Category.assoc, h₀, ← Category.assoc, d₀, hr]⟩
  have hi := innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)
  obtain ⟨P⟩ := ((hi p (mem_innerFibrations p)).sq_hasLift sq).exists_lift
  have hL : stdSimplex.δ (2 : Fin 3) ≫ P.l = l := by rw [← d₂, Category.assoc, P.fac_left, h₂]
  have hR : stdSimplex.δ (0 : Fin 3) ≫ P.l = r := by rw [← d₀, Category.assoc, P.fac_left, h₀]
  exact ⟨P.l,hL,hR,P.fac_right⟩

private theorem pasteOver {C : SSet.{u}} [C.Quasicategory] {s t : Sq C}
    {x a b c y d : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c}
    {bc : Edge b c} {by' : Edge b y} {cd : Edge c d} {yd : Edge y d} {ad : Edge a d}
    (ps : IsPullbackSquare s) (pt : IsPullbackSquare t)
    (hs : IsSquareWithSides s xa xb ac bc) (ht : IsSquareWithSides t bc by' cd yd)
    (σ : Edge.CompStruct ac cd ad) :
    ∃ (o : Sq C) (xy : Edge x y), IsPullbackSquare o ∧
      IsSquareWithSides o xa xy ad yd ∧ Pasted s t o σ.simplex := by
  let p := arrowEndpoint C 1
  let : InnerFibration p := arrowTarget_innerFibration
  obtain ⟨v,w,F,hF,hv,_,hf,hw⟩ := HigherToposTheory.exists_edge_of_square hs.left hs.top hs.bottom hs.right
  obtain ⟨w₁,z,G,hG,hw₁,_,hg,hz⟩ := HigherToposTheory.exists_edge_of_square ht.left ht.top ht.bottom ht.right
  obtain rfl : w = w₁ := arrowVertex_ext (hw.symm.trans hw₁)
  have join : stdSimplex.δ (0 : Fin 2) ≫ curry s = stdSimplex.δ (1 : Fin 2) ≫ curry t := by
    rw [← hF, ← hG, F.δ_zero_yonedaEquiv_symm, G.δ_one_yonedaEquiv_symm]
  obtain ⟨P,hL,hR,hP⟩ := fillOver p _ _ (SSet.yonedaEquiv.symm σ.simplex) join
    (by rw [← hF, stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₂, hf, Edge.map_edge,
      ← SSet.yonedaEquiv_symm_comp])
    (by rw [← hG, stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₀, hg, Edge.map_edge,
      ← SSet.yonedaEquiv_symm_comp])
  have hc := (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1)
    P (by
      rw [hR]
      exact (isCartesianEdge_arrowTarget_iff_isPullbackSquare (curry t)).2 (by rwa [uncurry_curry]))).1 (by
        rw [hL]
        exact (isCartesianEdge_arrowTarget_iff_isPullbackSquare (curry s)).2 (by rwa [uncurry_curry]))
  let k := stdSimplex.δ (1 : Fin 3) ≫ P
  have hk : k ≫ p = SSet.yonedaEquiv.symm ad.edge := by
    unfold k
    rw [Category.assoc, hP, stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₁]
  have kv : stdSimplex.δ (1 : Fin 2) ≫ k = SSet.const v := by
    unfold k
    rw [← Category.assoc, (show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) from
        CosimplicialObject.δ_comp_δ_self stdSimplex (i := 1)), Category.assoc,
      hL, ← hF, F.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have kz : stdSimplex.δ (0 : Fin 2) ≫ k = SSet.const z := by
    unfold k
    rw [← Category.assoc, ← (show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) from
        CosimplicialObject.δ_comp_δ_self stdSimplex (i := 0)), Category.assoc,
      hR, ← hG, G.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  let K : Edge v z := ⟨SSet.yonedaEquiv k,
    (stdSimplex.yonedaEquiv_δ_comp k (1 : Fin 2)).symm.trans (by rw [kv, SSet.yonedaEquiv_const]),
    (stdSimplex.yonedaEquiv_δ_comp k (0 : Fin 2)).symm.trans (by rw [kz, SSet.yonedaEquiv_const])⟩
  have hK : SSet.yonedaEquiv.symm K.edge = k := Equiv.symm_apply_apply _ _
  have hx := (arrowVertexEdge v).src_eq.symm.trans ((congrArg (C.δ 1) hv.symm).trans xa.src_eq)
  have hy := (arrowVertexEdge z).src_eq.symm.trans ((congrArg (C.δ 1) hz.symm).trans yd.src_eq)
  refine ⟨uncurry k, (K.map (arrowEndpoint C 0)).ofEq hx hy,
    (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).1 hc, ?_, P,hL,hR,(curry_uncurry _).symm,hP⟩
  rw [← hK]
  apply HigherToposTheory.isSquareWithSides_uncurry K hv rfl _ hz
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hK]
  exact hk.symm
end
end HigherToposTheory.EtaleGroupoidResolution
end

section
open CategoryTheory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleRepresentabilityAssembly

noncomputable section
local notation "mk₀" => SSet.HomotopyCategory.mk
variable {X : SSet.{u + 1}} {H : (lTopSheaves.{u} : SSet.{u + 2}) _⦋0⦌}
/-- Restrict an ambient Yoneda equivalence at the actual slice vertex to sheaves.
This keeps the value universe u+1 even though LTop has universe u+2. -/
def restrictSliceYoneda (hX : IsInfinityTopos.{u, u + 1} X) (U : X _⦋0⦌)
    (A : (mapHomotopyCategory (evalAtVertex
      ((etaleSliceFunctor hX).app (op ⦋0⦌) (etaleSliceVertex U)) spaces.{u + 1}) ⋙
      spacesπ₀.{u + 1}).CorepresentableBy (mk₀ H.val)) :
    (mapHomotopyCategory (lTopSheafRestriction hX) ⋙
      evalLargeSheafπ₀ X U).CorepresentableBy (mk₀ H) := by
  let I := mapHomotopyCategory lTopSheaves.{u}.ι
  let V := evalAtVertex ((etaleSliceFunctor hX).app (op ⦋0⦌) (etaleSliceVertex U))
    spaces.{u + 1}
  have hFF : SimplicialMap.IsFullyFaithful lTopSheaves.{u}.ι := by
    unfold lTopSheaves UniversalToposSheafMorphisms.sheavesOnLTop
    apply isFullyFaithful_fullSubcategory_ι
  let ff := hFF.ordinary.some
  have h : I ⋙ (mapHomotopyCategory V ⋙ spacesπ₀.{u+1}) =
      mapHomotopyCategory (lTopSheafRestriction hX) ⋙ evalLargeSheafπ₀ X U := by
    dsimp only [I, V, evalLargeSheafπ₀]
    rw [← Functor.assoc, ← Functor.assoc]
    have hc : ∀ {B C D : SSet.{u + 2}} (f : B ⟶ C) (k : C ⟶ D),
        mapHomotopyCategory f ⋙ mapHomotopyCategory k = mapHomotopyCategory (f ≫ k) := by
      intro B C D f k
      change (hoFunctor.map f).toFunctor ⋙ (hoFunctor.map k).toFunctor =
        (hoFunctor.map (f ≫ k)).toFunctor
      rw [hoFunctor.map_comp]
      rfl
    rw [hc, hc, lTopSheafRestriction_comp_evalLargeSheaf]
  refine Functor.CorepresentableBy.ofIso ?_ (eqToIso h)
  exact {
    homEquiv := ff.homEquiv.trans A.homEquiv
    homEquiv_comp := by
      intro B C k f
      have hnat := A.homEquiv_comp (I.map k) (I.map f)
      exact (congrArg (A.homEquiv (Y := I.obj C)) (I.map_comp f k)).trans hnat }
end
end HigherToposTheory.EtaleRepresentabilityAssembly
end

section
open CategoryTheory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
universe u
namespace HigherToposTheory.LTopRepresentableSheaves
noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem lift_point :
    spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up (spaces.ofKan onePointSpace.{u})) =
      spaces.ofKan onePointSpace.{u+1} := by
  have h := spacesValueUniverseLift_point.{u}
  have hp : onePointSpaceVertex.{u} = SSet.const (spaces.ofKan onePointSpace.{u}) := (spaces.yonedaEquiv_symm_ofKan _).symm
  have hq : onePointSpaceVertex.{u+1} = SSet.const (spaces.ofKan onePointSpace.{u+1}) := (spaces.yonedaEquiv_symm_ofKan _).symm
  rw [hp, hq] at h
  exact ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)

private abbrev enlarge :=
  homotopyCategoryULiftUp.{u + 2} spaces.{u} ⋙ mapHomotopyCategory spacesValueUniverseLift.{u}

private def liftComponents (s : spaces.{u} _⦋0⦌) :
    π₀ (spaces.vertexEquiv s).obj ≃ spacesπ₀.obj (enlarge.obj (HomotopyCategory.mk s)) :=
  (spacesπ₀CorepresentableBy.homEquiv (Y := HomotopyCategory.mk s)).symm.trans
    ((((homotopyCategoryULiftEquivalence.{u+2} spaces.{u}).fullyFaithfulInverse.comp
      spacesValueUniverseLift_isFullyFaithful.ordinary.some).homEquiv).trans
        ((Iso.homCongr (eqToIso (congrArg HomotopyCategory.mk lift_point)) (Iso.refl _)).trans
          spacesπ₀CorepresentableBy.homEquiv))

private theorem liftComponents_map {s t : spaces.{u} _⦋0⦌} (e : Edge s t)
    (p : π₀ (spaces.vertexEquiv s).obj) :
    liftComponents t (mapπ₀ (spacesHom e).hom p) =
      spacesπ₀.map (enlarge.map (homMk e)) (liftComponents s p) := by
  rw [← spacesπ₀_map_homMk]
  let i : enlarge.obj (HomotopyCategory.mk (spaces.ofKan onePointSpace.{u})) ≅
      HomotopyCategory.mk (spaces.ofKan onePointSpace.{u+1}) :=
    eqToIso (congrArg HomotopyCategory.mk lift_point)
  change spacesπ₀CorepresentableBy.homEquiv
      (i.inv ≫ enlarge.map (spacesπ₀CorepresentableBy.homEquiv.symm
        (spacesπ₀.map (homMk e) p)) ≫ 𝟙 _) =
    spacesπ₀.map (enlarge.map (homMk e)) (spacesπ₀CorepresentableBy.homEquiv
      (i.inv ≫ enlarge.map ((spacesπ₀CorepresentableBy.homEquiv (Y := HomotopyCategory.mk s)).symm p) ≫ 𝟙 _))
  rw [Category.comp_id, Category.comp_id,
    ← spacesπ₀CorepresentableBy.homEquiv_symm_comp (Y := HomotopyCategory.mk s) p (homMk e),
    Functor.map_comp, ← Category.assoc, spacesπ₀CorepresentableBy.homEquiv_comp]

private theorem value_eq (G : ((ihom (LTop.{u} : SSet.{u+2})).obj spaces.{u+1}) _⦋0⦌) (x : (LTop.{u} : SSet.{u+2}) _⦋0⦌) :
    (evalAtVertex x spaces.{u+1}).app (op ⦋0⦌) G =
      ((functionSpaceVertexEquiv _ _).symm G).app (op ⦋0⦌) x := by
  rw [← evalAtVertex_app_functionSpaceVertexEquiv ((functionSpaceVertexEquiv _ _).symm G) x, Equiv.apply_symm_apply]

/-- Action on the actual evaluation vertices used by the marked prism. -/
def pointAction (G : ((ihom (LTop.{u} : SSet.{u+2})).obj spaces.{u+1}) _⦋0⦌) {x v : (LTop.{u} : SSet.{u+2}) _⦋0⦌} (e : Edge x v) :
    Edge ((evalAtVertex x spaces.{u+1}).app (op ⦋0⦌) G)
      ((evalAtVertex v spaces.{u+1}).app (op ⦋0⦌) G) :=
  let a := e.map ((functionSpaceVertexEquiv _ _).symm G)
  Edge.mk a.edge (a.src_eq.trans (value_eq G x).symm) (a.tgt_eq.trans (value_eq G v).symm)
end
end HigherToposTheory.LTopRepresentableSheaves
end

end
