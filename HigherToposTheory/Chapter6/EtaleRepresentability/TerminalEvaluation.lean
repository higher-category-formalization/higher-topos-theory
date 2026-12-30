module

import HigherToposTheory.Chapter6.AdjunctionCounits
import all HigherToposTheory.Chapter6.EtaleRepresentability.TerminalChart
import all HigherToposTheory.Chapter6.EtaleRepresentability.ChartEvaluation
import all HigherToposTheory.Chapter6.EtaleRepresentability.YonedaFamily
import HigherToposTheory.Chapter6.EtaleRepresentabilityAssembly
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import all HigherToposTheory.Chapter5.FreeCocompletionCriterion
import all HigherToposTheory.Chapter6.EtaleRepresentabilityTransport
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter6.LTopUniversalSheafMorphisms
import HigherToposTheory.Chapter6.LTopRepresentableSheaves
import all HigherToposTheory.Chapter6.EtaleRepresentability.YonedaCoordinates
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import all HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import HigherToposTheory.Chapter5.FactorizationHelpers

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

open HigherToposTheory.SliceClassification (homEdge)
open HigherToposTheory.LTopRepresentableSheaves
local notation "mkₕ" => SSet.HomotopyCategory.mk

private theorem finalComponent {s : spaces.{u + 1} _⦋0⦌} (hs : IsFinal _ s)
    (p q : spacesπ₀.obj (mkₕ s)) : p = q := by
  obtain ⟨t⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hs).isTerminal_homotopyCategory
  exact spacesπ₀CorepresentableBy.homEquiv.symm.injective (t.hom_ext _ _)

variable {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
  {X Y : SSet.{u + 1}} {f : GeometricMorphism.{u, u + 1} Y X}
  {tX : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
  {η : (largeSheaves.{u} X : SSet.{u + 2}).Edge tX
    ((lTopSheafRestriction.{u} f.targetTopos).app (op ⦋0⦌) (edgeTgt α))}
  {d : EtaleFiberData.{u} α f.targetTopos tX η}

/-- HTT 6.3.5.25 p. 631. Evaluate the bottom composite at f*1 using the
adjunct of the chosen direct-image comparison. -/
theorem EtaleTransportData.bottomAtFinal (tr : EtaleTransportData α f d)
    (ht : IsFinal _ tX) {U : X _⦋0⦌} (hu : IsFinal _ U)
    (q : (evalLargeSheafπ₀ X U).obj (mkₕ tX)) :
    let V := f.inverseImage.app (op ⦋0⦌) U
    ∀ pt, (evalLargeSheafπ₀ Y V).map (homMk tr.botComp) pt =
      cast (congrArg (fun E ↦ E.obj (mkₕ
        ((lTopSheafRestriction f.sourceTopos).app (op ⦋0⦌) (edgeTgt α))))
        (largeDirectImage_comp_evalLargeSheafπ₀ f U))
        ((evalLargeSheafπ₀ X U).map (homMk (homEdge (lTopDirectImageComparison f) (edgeTgt α)))
          ((evalLargeSheafπ₀ X U).map (homMk η) q)) := by
  intro V pt
  let : X.Quasicategory := f.targetTopos.quasicategory
  obtain ⟨a⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
  obtain ⟨b⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2
    (isFinal_smallToLargeSheavesObj f.targetTopos hu)).isTerminal_homotopyCategory
  obtain ⟨R⟩ := nonempty_corepresentableBy_of_iso_smallToLargeSheaves (U := U) (a.uniqueUpToIso b)
  have hq : ∀ B : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌,
      Function.Bijective (fun h : mkₕ tX ⟶ mkₕ B ↦ (evalLargeSheafπ₀ X U).map h q) := by
    intro B
    have he : q = R.homEquiv (𝟙 _) := finalComponent (isFinal_evalLargeSheaf X U ht) _ _
    rw [he]
    simpa only [← R.homEquiv_comp, Category.id_comp] using
      (R.homEquiv (Y := mkₕ B)).bijective
  obtain ⟨r, -, -, h⟩ := exists_transportedGenerator_corepresentable_and_tautological f q hq
  have hp : pt = r := finalComponent (isFinal_evalLargeSheaf Y V tr.isFinal_LtX) _ _
  rw [hp, tr.homMk_botComp]
  exact h (edgeTgt α) (homMk η)


noncomputable section
private abbrev Tops := (LTop.{u} : SSet.{u + 2})
private abbrev Sh := (lTopSheaves.{u} : SSet.{u + 2})
private abbrev base (x : Tops.{u} _⦋0⦌) := (catInfinity.vertexEquiv x.val).1

private def directAt (g : GeometricMorphism.{u,u+1} Y X) (U : X _⦋0⦌) (G : Sh.{u} _⦋0⦌)
    (p : (evalLargeSheafπ₀ X U).obj (mkₕ ((lTopSheafRestriction g.targetTopos).app (op ⦋0⦌) G))) :
    (evalLargeSheafπ₀ Y (g.inverseImage.app (op ⦋0⦌) U)).obj
      (mkₕ ((lTopSheafRestriction g.sourceTopos).app (op ⦋0⦌) G)) :=
  cast (congrArg (fun E ↦ E.obj (mkₕ ((lTopSheafRestriction g.sourceTopos).app (op ⦋0⦌) G)))
    (largeDirectImage_comp_evalLargeSheafπ₀ g U))
    ((evalLargeSheafπ₀ X U).map (homMk (homEdge (lTopDirectImageComparison g) G)) p)

private theorem cast_natural {C : Type*} [Category* C] {F G : C ⥤ Type (u+1)}
    (h : F = G) {A B : C} (k : A ⟶ B) (p : F.obj A) :
    cast (congrArg (fun E ↦ E.obj B) h) (F.map k p) =
      G.map k (cast (congrArg (fun E ↦ E.obj A) h) p) := by
  subst h
  rfl

private theorem directAt_natural (g : GeometricMorphism.{u,u+1} Y X) (U : X _⦋0⦌)
    {A B : Sh.{u} _⦋0⦌} (k : Edge A B)
    (p : (evalLargeSheafπ₀ X U).obj (mkₕ ((lTopSheafRestriction g.targetTopos).app (op ⦋0⦌) A))) :
    directAt g U B ((evalLargeSheafπ₀ X U).map (homMk (k.map (lTopSheafRestriction g.targetTopos))) p) =
      (evalLargeSheafπ₀ Y (g.inverseImage.app (op ⦋0⦌) U)).map
        (homMk (k.map (lTopSheafRestriction g.sourceTopos))) (directAt g U A p) := by
  have h := SliceClassification.homEdge_naturality (lTopDirectImageComparison g) k
  unfold directAt
  rw [← cast_natural (largeDirectImage_comp_evalLargeSheafπ₀ g U),
    ← ConcreteCategory.comp_apply, ← Functor.map_comp, h, Functor.map_comp]
  rfl

end
end HigherToposTheory.EtaleRepresentabilityAssembly

end

section
open CategoryTheory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport

open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleRepresentabilityAssembly
open HigherToposTheory.SliceClassification (homEdge)

open HigherToposTheory.LTopRepresentableSheaves
local notation "mkₕ" => SSet.HomotopyCategory.mk
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace MarkDirect

private abbrev valAt (G : Sh.{u} _⦋0⦌) (x : Tops.{u} _⦋0⦌) :=
  (evalAtVertex x spaces.{u+1}).app (op ⦋0⦌) G.val

private abbrev raw (G : Sh.{u} _⦋0⦌) :=
  (functionSpaceVertexEquiv Tops.{u} spaces.{u+1}).symm G.val

private abbrev components (G : Sh.{u} _⦋0⦌) :=
  mapHomotopyCategory (raw G) ⋙ spacesπ₀

private abbrev pts (s : spaces.{u+1} _⦋0⦌) := spacesπ₀.obj (mkₕ s)

private theorem edgeCast {a b c d : spaces.{u+1} _⦋0⦌} (k : Edge a b) (l : Edge c d)
    (h : k.edge = l.edge) (ha : a = c) (hb : b = d) (p : pts a) :
    cast (congrArg pts hb) (spacesπ₀.map (homMk k) p) =
      spacesπ₀.map (homMk l) (cast (congrArg pts ha) p) := by
  subst c d
  rw [Edge.ext h]
  rfl

section
variable {X Y : SSet.{u+1}} (hX : IsInfinityTopos.{u,u+1} X)
  (T : X _⦋0⦌) (G : Sh.{u} _⦋0⦌)

private abbrev slice :=
  (etaleSliceFunctor hX).app (op ⦋0⦌) (etaleSliceVertex T)

private abbrev restricted :=
  (evalLargeSheaf X T).app (op ⦋0⦌) ((lTopSheafRestriction hX).app (op ⦋0⦌) G)

private theorem restriction_eq : restricted hX T G = (raw G).app (op ⦋0⦌) (slice hX T) :=
  (congrArg (fun k ↦ k.app (op ⦋0⦌) G)
    (lTopSheafRestriction_comp_evalLargeSheaf hX T)).trans (value_eq G.val _)

private def coord : pts (restricted hX T G) ≃ (components G).obj (mkₕ (slice hX T)) :=
  Equiv.cast (congrArg pts (restriction_eq hX T G))

private abbrev sliceEdge (f : GeometricMorphism.{u,u+1} Y X) :
    Edge (slice f.targetTopos T) (slice f.sourceTopos (f.inverseImage.app (op ⦋0⦌) T)) :=
  homEdge (etaleSliceComparison f) (etaleSliceVertex T)

/-- The direct comparison acts covariantly on the actual slice edge. -/
private theorem direct_coord (f : GeometricMorphism.{u,u+1} Y X)
    (c : pts (restricted f.targetTopos T G)) :
    coord f.sourceTopos (f.inverseImage.app (op ⦋0⦌) T) G (directAt f T G c) =
      (components G).map (homMk (sliceEdge T f)) (coord f.targetTopos T G c) := by
  have h := congrArg (fun k ↦ k.app (op ⦋0⦌)
    ((lTopSheafRestriction f.sourceTopos).app (op ⦋0⦌) G))
    (largeDirectImage_comp_evalLargeSheaf f T)
  have H := edgeCast _ _ (directImageComparison_evalLargeSheaf_edge f G T)
    (restriction_eq f.targetTopos T G)
    (h.trans (restriction_eq f.sourceTopos _ G)) c
  unfold coord directAt
  simp only [Equiv.cast_apply, cast_cast, components, Functor.comp_map,
    mapHomotopyCategory_map_homMk, evalLargeSheafπ₀]
  exact H

end

variable {X : SSet.{u+1}} (hX : IsInfinityTopos.{u,u+1} X) (G : Sh.{u} _⦋0⦌)
variable {x v : Tops.{u} _⦋0⦌}

private def atVertex (x : Tops.{u} _⦋0⦌) :
    pts (valAt G x) ≃ (components G).obj (mkₕ x) :=
  Equiv.cast (congrArg pts (value_eq G.val x))

private theorem action_coord (e : Edge x v) (p : pts (valAt G x)) :
    atVertex G v (spacesπ₀.map (homMk (pointAction G.val e)) p) =
      (components G).map (homMk e) (atVertex G x p) := by
  unfold components
  rw [Functor.comp_map, mapHomotopyCategory_map_homMk]
  exact edgeCast (pointAction G.val e) (e.map (raw G)) rfl (value_eq G.val x) (value_eq G.val v) p

end MarkDirect
end
end HigherToposTheory.EtaleRepresentabilityAssembly

end

section
open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport

open SSet.HomotopyCategory (homMk)
open scoped Simplicial
universe u
namespace HigherToposTheory.EtaleRepresentabilityAssembly

noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "mk₀" => SSet.HomotopyCategory.mk

variable {X : SSet.{u+1}} (hX : IsInfinityTopos.{u,u+1} X)
  {T : X _⦋0⦌} (ht : IsFinal X T)
  {tX : (largeSheaves.{u} X : SSet.{u+2}) _⦋0⦌}
  (htX : IsFinal (largeSheaves.{u} X : SSet.{u+2}) tX)
  (b : mk₀ (rep hX) ≅ mk₀ (rep hX))

/-- HTT 6.3.5.25, p. 630. Evaluate the actual section before changing
from the terminal slice to X. The correction acts on the right. -/
private theorem correctedAtFinal (q : (evalLargeSheafπ₀ X T).obj (mk₀ tX)) :
    (evalLargeSheafπ₀ X T).map (homMk (correctedSection hX ht htX b)) q =
      (terminalYoneda hX ht).homEquiv b.hom := by
  let Y := finalYoneda hX ht htX
  have hq : q = Y.homEquiv (𝟙 _) := finalComponent (isFinal_evalLargeSheaf X T htX) _ _
  have hc := (LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (homMk (identitySection hX ht htX) ≫ (res hX).map b.hom)).choose_spec
  erw [hq, ← Y.homEquiv_comp, Category.id_comp, correctedSection, hc, Y.homEquiv_comp]
  have hi : Y.homEquiv (homMk (identitySection hX ht htX)) = atIdentity hX T ht :=
    (existsIdentitySection hX ht htX).choose_spec
  rw [hi]
  exact ((terminalYoneda hX ht).homEquiv_eq b.hom).symm

end
end HigherToposTheory.EtaleRepresentabilityAssembly

end

section
open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleRepresentabilityAssembly.MarkDirect
open LargeUniverseToposSheaves LTopUniversalSheafMorphisms EtaleRepresentabilityTransport
open SliceClassification (homEdge homEdge_yoneda homotopyPrecomp homEdge_homotopyPrecomp)
local notation "mkₕ" => SSet.HomotopyCategory.mk

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The edge computation underlying `exists_natTrans_evalAtVertex`, before
passing to the homotopy category. -/
private theorem evaluation_edge {Z C : SSet.{u}} {z w : Z _⦋0⦌} (a : Edge z w)
    (F : ((ihom Z).obj C) _⦋0⦌) :
    (homEdge (evaluationHomotopy (C := C) a) F).edge =
      (a.map ((functionSpaceVertexEquiv Z C).symm F)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [homEdge_yoneda, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  have h := slice_uncurry (𝟙 ((ihom Z).obj C)) F
  rw [uncurry_id_eq_ev] at h
  refine Eq.trans ?_ (congrArg (SSet.yonedaEquiv.symm a.edge ≫ ·) h)
  change _ ≫ (β_ _ _).hom ≫ _ ≫ _ = _
  simp only [← Category.assoc]
  congr 1

variable {X : SSet.{u+1}} (h : IsInfinityTopos.{u,u+1} X) (T : X _⦋0⦌)
  {v : Tops.{u} _⦋0⦌}

/-- HTT 6.3.5.25, p. 631. Restrict evaluation along the specified slice
edge to sheaves, retaining its value at every sheaf. -/
private theorem exists_evaluation (a : Edge (slice h T) v) :
    ∃ H : SSet.Homotopy (lTopSheafRestriction h ≫ evalLargeSheaf X T)
        (lTopSheaves.{u}.ι ≫ evalAtVertex v spaces.{u+1}),
      ∀ G : Sh.{u} _⦋0⦌, (homEdge H G).edge = (a.map (raw G)).edge := by
  rw [lTopSheafRestriction_comp_evalLargeSheaf]
  refine ⟨homotopyPrecomp lTopSheaves.{u}.ι (evaluationHomotopy a), ?_⟩
  intro G
  rw [homEdge_homotopyPrecomp]
  exact evaluation_edge a G.val


open LTopRepresentableSheaves

variable (i : mkₕ (slice h T) ≅ mkₕ v)

/-- Use the given identification of the slice, including its action on points. -/
private def explicitEvaluation :
    SSet.Homotopy (lTopSheafRestriction h ≫ evalLargeSheaf X T)
      (lTopSheaves.{u}.ι ≫ evalAtVertex v spaces.{u+1}) :=
  (exists_evaluation h T (exists_edge_of_homotopyCategory_hom i.hom).choose).choose

private theorem explicitEvaluation_coord (G : Sh.{u} _⦋0⦌) (p : pts (restricted h T G)) :
    atVertex G v (spacesπ₀.map (homMk (homEdge (explicitEvaluation h T i) G)) p) =
      (components G).map i.hom (coord h T G p) := by
  let a := (exists_edge_of_homotopyCategory_hom i.hom).choose
  have ha : homMk a = i.hom := (exists_edge_of_homotopyCategory_hom i.hom).choose_spec
  unfold components
  rw [← ha, Functor.comp_map, mapHomotopyCategory_map_homMk]
  exact edgeCast (homEdge (explicitEvaluation h T i) G) (a.map (raw G))
    ((exists_evaluation h T a).choose_spec G) (restriction_eq h T G) (value_eq G.val v) p

private theorem explicitEvaluation_isIso (G : Sh.{u} _⦋0⦌) :
    IsIso (homMk (homEdge (explicitEvaluation h T i) G)) := by
  let a := (exists_edge_of_homotopyCategory_hom i.hom).choose
  have ha : homMk a = i.hom := (exists_edge_of_homotopyCategory_hom i.hom).choose_spec
  apply isIso_homMk_of_edge_eq (a.map (raw G)) _ ((exists_evaluation h T a).choose_spec G).symm
  rw [← mapHomotopyCategory_map_homMk, ha]
  infer_instance


end
end HigherToposTheory.EtaleRepresentabilityAssembly.MarkDirect

end
