module

public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter5.KappaSmallLimitsOfSmallSpaces

import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter4.PointedColimitGeometricConverse
import HigherToposTheory.Chapter4.SmallSubcomplexIndex
import HigherToposTheory.Chapter5.FilteredStageUnion
import HigherToposTheory.Chapter6.CompactSubobjectStability.SmallKanModel
import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex
import HigherToposTheory.Chapter7.SheafSectionsMapClasses
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.FilteredColimitKanReplacement
import all HigherToposTheory.Chapter4.FilteredPointedRightCones
import all HigherToposTheory.Chapter5.StrictArrowDiagrams

/-!
# Compact spaces are essentially small

Let `τ` be an uncountable regular cardinal. We show that a `τ`-compact object of the
infinity-category `spaces` is essentially `τ`-small, that is, homotopy equivalent to a Kan complex
with fewer than `τ` nondegenerate simplices. This is one implication of the comparison of compact
and essentially small spaces in
[HTT Corollary 5.4.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=439).

## Proof

A Kan complex `X` is the `τ`-filtered union of its `τ`-small simplicial subsets `A`. After a
functorial Kan replacement `R`, it is the colimit in `spaces` of the spaces `R(A)`. If `X` is
`τ`-compact, then the equivalence `X ⟶ colim R(A)` factors through some `R(A)`, so `X` is a
retract of `R(A)` up to homotopy. A retract of an essentially `τ`-small space is essentially
`τ`-small (`exists_isKappaSmall_kanModel_of_retract`).

## Main results

* `isEssentiallyCardinalSmallSpace_iff_exists_kanModel`: a space is essentially `τ`-small if and
  only if there is a homotopy equivalence from a `τ`-small Kan complex.
* `IsEssentiallyCardinalSmallSpace.of_triangle` and `IsEssentiallyCardinalSmallSpace.of_iso`:
  stability under retracts and equivalences.
* `IsKappaCompactObject.isEssentiallyCardinalSmallSpace`: the theorem above.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-- A space is essentially `τ`-small exactly when it receives a homotopy equivalence from a
`τ`-small Kan complex. -/
theorem isEssentiallyCardinalSmallSpace_iff_exists_kanModel {τ : Cardinal.{v}}
    {x : spaces.{u} _⦋0⦌} :
    IsEssentiallyCardinalSmallSpace τ x ↔ ∃ M : SSet.{u}, M.KanComplex ∧ IsKappaSmall M τ ∧
      ∃ m : M ⟶ (spaces.vertexEquiv x).obj, HasSimplicialHomotopyInverse m := by
  have := (spaces.vertexEquiv x).property
  constructor
  · rintro ⟨M, hM, ⟨e⟩⟩
    have := M.property
    have : ((SSet.uliftFunctor.{u + 1, u}).obj (spaces.vertexEquiv x).obj).KanComplex :=
      kanComplex_ulift _
    obtain ⟨f, hf⟩ := surjective_map_into_kan_of_geometric_localization
      toKanHomotopyCategory.{u + 1} e.hom
    let g : M.obj ⟶ (spaces.vertexEquiv x).obj := fullyFaithfulSSetULift.{u, u + 1}.preimage f
    have hg : (SSet.uliftFunctor.{u + 1, u}).map g = f :=
      fullyFaithfulSSetULift.{u, u + 1}.map_preimage f
    refine ⟨M.obj, inferInstance, hM, g, (isIso_toKanHomotopyCategory_map_iff_of_kan g).1 ?_⟩
    rw [← simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
      ← simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u, u + 1}, hg,
      simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map, hf]
    infer_instance
  · rintro ⟨M, hMKan, hM, m, hm⟩
    have h : IsIso (toKanHomotopyCategory.{u + 1}.map ((SSet.uliftFunctor.{u + 1, u}).map m)) := by
      rw [← simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
        simplicialGeometricWeakEquivalences_uliftFunctor_map_iff]
      exact simplicialGeometricWeakEquivalences_of_homotopyInverse hm
    exact ⟨⟨M, hMKan⟩, hM, ⟨asIso (toKanHomotopyCategory.{u + 1}.map
      ((SSet.uliftFunctor.{u + 1, u}).map m))⟩⟩

/-- Suppose that an equivalence `g : x ⟶ y` of spaces factors through `a`. If `a` is essentially
`τ`-small, then so is `x`. -/
theorem IsEssentiallyCardinalSmallSpace.of_triangle {τ : Cardinal.{v}} {x a y : spaces.{u} _⦋0⦌}
    (ha : IsEssentiallyCardinalSmallSpace τ a) {i : Edge x a} {r : Edge a y} {g : Edge x y}
    (t : Edge.CompStruct i r g) (hg : HasSimplicialHomotopyInverse (spacesHom g).hom) :
    IsEssentiallyCardinalSmallSpace τ x := by
  have := (spaces.vertexEquiv x).property
  have := (spaces.vertexEquiv a).property
  have := (spaces.vertexEquiv y).property
  obtain ⟨M, _, hM, m, hm⟩ := isEssentiallyCardinalSmallSpace_iff_exists_kanModel.1 ha
  let K := toKanHomotopyCategory.{u}
  have hmIso : IsIso (K.map m) := (isIso_toKanHomotopyCategory_map_iff_of_kan m).2 hm
  have hgIso : IsIso (K.map (spacesHom g).hom) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hg
  have hcomp : K.map (spacesHom i).hom ≫ K.map (spacesHom r).hom = K.map (spacesHom g).hom := by
    rw [← K.map_comp]
    exact (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2
      ((simplicialMapClass_eq_iff_homotopy _ _).1 (simplicialMapClass_spacesHom_comp t))
  let ρ : Retract (K.obj (spaces.vertexEquiv x).obj) (K.obj M) :=
    { i := K.map (spacesHom i).hom ≫ inv (K.map m)
      r := K.map m ≫ K.map (spacesHom r).hom ≫ inv (K.map (spacesHom g).hom)
      retract := by
        rw [Category.assoc, IsIso.inv_hom_id_assoc, reassoc_of% hcomp, IsIso.hom_inv_id] }
  obtain ⟨N, hN, ⟨e⟩⟩ := exists_isKappaSmall_kanModel_of_retract hM ⟨ρ⟩
  have := N.property
  obtain ⟨n, hn⟩ := surjective_map_into_kan_of_geometric_localization K e.hom
  refine isEssentiallyCardinalSmallSpace_iff_exists_kanModel.2
    ⟨N.obj, inferInstance, hN, n, (isIso_toKanHomotopyCategory_map_iff_of_kan n).1 ?_⟩
  change IsIso (K.map n)
  rw [hn]
  infer_instance

/-- Being essentially `τ`-small is invariant under equivalence of spaces. -/
theorem IsEssentiallyCardinalSmallSpace.of_iso {τ : Cardinal.{v}} {x y : spaces.{u} _⦋0⦌}
    (hy : IsEssentiallyCardinalSmallSpace τ y) (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    IsEssentiallyCardinalSmallSpace τ x := by
  obtain ⟨(i : Edge x y), (hi : HomotopyCategory.homMk i = e.hom)⟩ :=
    exists_edge_of_homotopyCategory_hom e.hom
  obtain ⟨(r : Edge y x), (hr : HomotopyCategory.homMk r = e.inv)⟩ :=
    exists_edge_of_homotopyCategory_hom e.inv
  obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (e := i) (f := r) (g := Edge.id x) (by
      rw [hi, hr, e.hom_inv_id]
      exact (HomotopyCategory.homMk_id x).symm)
  have h : HasSimplicialHomotopyInverse (spacesHom (Edge.id x)).hom := by
    rw [spacesHom_id]
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (MorphismProperty.rlp_of_isIso _ _)
  exact hy.of_triangle t h

/-- The Kan replacement of a `τ`-small simplicial set is an essentially `τ`-small space. -/
private theorem isEssentiallyCardinalSmallSpace_kanReplacement {τ : Cardinal.{v}}
    (hτ : τ.IsRegular) (hτ₀ : Cardinal.aleph0 < τ) {A : SSet.{u}} (hA : IsKappaSmall A τ) :
    IsEssentiallyCardinalSmallSpace τ
      (spaces.ofKan ⟨_, kanComplex_filteredColimitKanReplacement A⟩) := by
  have := kanComplex_filteredColimitKanReplacement A
  let K := toKanHomotopyCategory.{u}
  have h₁ : IsIso (K.map (smallKanReplacementUnit A)) :=
    isIso_toKanHomotopyCategory_map_of_anodyneExtensions
      (anodyneExtensions_smallKanReplacementUnit A)
  have h₂ : IsIso (K.map (filteredColimitKanReplacementUnit.app A)) :=
    isIso_toKanHomotopyCategory_map_of_anodyneExtensions
      (anodyneExtensions_filteredColimitKanReplacementUnit A)
  obtain ⟨n, hn⟩ := surjective_map_into_kan_of_geometric_localization
    (Y := filteredColimitKanReplacement.obj A) K
      (inv (K.map (smallKanReplacementUnit A)) ≫ K.map (filteredColimitKanReplacementUnit.app A))
  rw [isEssentiallyCardinalSmallSpace_iff_exists_kanModel, spaces.vertexEquiv_ofKan]
  refine ⟨smallKanReplacement A, inferInstance, isKappaSmall_smallKanReplacement hτ hτ₀ hA, n,
    (isIso_toKanHomotopyCategory_map_iff_of_kan n).1 ?_⟩
  change IsIso (K.map n)
  rw [hn]
  infer_instance

/-- The cone point of the diagram of spaces of a strict cocone. -/
private theorem strictKanCoconeNerve_apex {C : Type u} [SmallCategory C] {F : C ⥤ SSet.{u}}
    (c : Cocone F) (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    simplicialRightConePoint.app _ ≫ strictKanCoconeNerve c hF hc =
      SSet.const (spaces.ofKan ⟨c.pt, hc⟩) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
  change (strictKanDiagramNerve _ _).app (op ⦋0⦌)
    ((liftedOrdinaryRightConeIso C).inv.app (op ⦋0⦌) (simplicialRightConeVertex _)) = _
  rw [liftedOrdinaryRightConeIso_apex]
  exact strictKanDiagramNerve_vertex _ _ _

/-- The leg of a cone at `k` starts at the value of the diagram at `k`. -/
private theorem coneLeg_source {K C : SSet.{u}} (k : K _⦋0⦌) (q : simplicialRightCone K ⟶ C) :
    stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
        simplicialRightConeFunctor.map (SSet.const k) ≫ q =
      SSet.const k ≫ simplicialRightConeDiagram.app K ≫ q := by
  have h : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (1 : Fin 2) :=
    (simplicialJoinStdIso_inl 0 0).trans (congrArg stdSimplex.map (by decide))
  rw [← h, Category.assoc, Iso.hom_inv_id_assoc]
  exact ((simplicialRightConeDiagram.{u}).naturality_assoc (SSet.const k) q).symm

/-- The leg of a strict cocone at `a` starts at the value of the diagram at `a`. -/
private theorem strictKanCoconeNerve_leg_source {C : Type u} [SmallCategory C] {F : C ⥤ SSet.{u}}
    (c : Cocone F) (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) (a : C) :
    SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
        simplicialRightConeFunctor.map (SSet.const (liftedNerveVertex a)) ≫
          strictKanCoconeNerve c hF hc) = spaces.ofKan ⟨F.obj a, hF a⟩ := by
  rw [coneLeg_source, strictKanCoconeNerve_base, SSet.const_comp, SSet.yonedaEquiv_const]
  exact strictKanDiagramNerve_vertex _ _ a

/-- **Compact spaces are essentially small.** Let `τ` be an uncountable regular cardinal. A
`τ`-compact object of `spaces` is homotopy equivalent to a Kan complex with fewer than `τ`
nondegenerate simplices. -/
theorem IsKappaCompactObject.isEssentiallyCardinalSmallSpace {τ : Cardinal.{v}}
    (hτ : τ.IsRegular) (hτ₀ : Cardinal.aleph0 < τ) {x : spaces.{u} _⦋0⦌}
    (hx : IsKappaCompactObject.{u + 1, v, u} τ x) : IsEssentiallyCardinalSmallSpace τ x := by
  obtain ⟨Z, rfl⟩ := spaces.vertexEquiv.symm.surjective x
  let X := Z.obj
  have hXKan : X.KanComplex := Z.property
  let R := filteredColimitKanReplacement.{u}
  have hR (A : SSet.{u}) : (R.obj A).KanComplex := kanComplex_filteredColimitKanReplacement A
  let P := SmallSubcomplex X τ
  have hP : IsKappaFiltered (nerve P) τ := SmallSubcomplex.isKappaFiltered_nerve hτ
  have : CategoryTheory.IsFiltered P := isFiltered_poset_of_isKappaFiltered_nerve hP
  have hmono : Monotone (Subtype.val : P → X.Subcomplex) := fun _ _ h ↦ h
  let c := R.mapCocone (subcomplexUnionCocone hmono)
  have := preservesColimitsOfShape_filteredColimitKanReplacement (J := P)
  have hc : IsColimit c :=
    isColimitOfPreserves R
      (isColimit_subcomplexUnionCocone hmono (SmallSubcomplex.iSup_eq_top X hτ))
  let q := strictKanCoconeNerve c (fun _ ↦ hR _) (hR X)
  have hq : IsColimitDiagram q := by
    refine (isColimitDiagram_strictKanCoconeNerve_iff_geometric c _ _).2 ?_
    have : IsIso (colimit.desc _ c) :=
      (hc.coconePointUniqueUpToIso (colimit.isColimit _)).isIso_inv
    exact MorphismProperty.of_isIso _ _
  let y := spaces.ofKan ⟨R.obj X, hR X⟩
  let g : Edge (spaces.ofKan Z) y :=
    spacesEdgeOfHom (ObjectProperty.homMk (filteredColimitKanReplacementUnit.app X))
  have hg : HasSimplicialHomotopyInverse (spacesHom g).hom := by
    have := hR X
    rw [spacesHom_spacesEdgeOfHom]
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan (X := X) (Y := R.obj X) _).1
      (isIso_toKanHomotopyCategory_map_of_anodyneExtensions
        (anodyneExtensions_filteredColimitKanReplacementUnit X))
  let N := (SSet.uliftFunctor.{u + 1, u}).obj (nerve P)
  have : FunctorToTypes.Small.{u} N := fun d ↦ inferInstanceAs (Small.{u} (ULift.{u + 1} _))
  have hN : IsKappaFiltered N τ := (isKappaFiltered_iff_shared _ _).2
    ((isKappaFiltered_ulift_iff _ _).2 ((isKappaFiltered_iff_shared _ _).1 hP))
  obtain ⟨⟨k⟩, T, h₀, h₁⟩ := hx.exists_triangle_along_filteredConeLeg hN q hq
    (strictKanCoconeNerve_apex c _ _) g
  -- The middle vertex of the triangle is the stage `R(A)`.
  obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective k
  have hA : IsEssentiallyCardinalSmallSpace τ (spaces.ofKan ⟨R.obj A.val, hR _⟩) :=
    isEssentiallyCardinalSmallSpace_kanReplacement hτ hτ₀ A.property
  let t := SSet.yonedaEquiv T
  have hg' : spaces.{u}.δ 1 t = g.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₁]
    exact Equiv.apply_symm_apply _ _
  have hr : spaces.{u}.δ 1 (spaces.{u}.δ 0 t) = spaces.ofKan ⟨R.obj A.val, hR _⟩ := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, h₀]
    exact strictKanCoconeNerve_leg_source c _ _ A
  let r : Edge (spaces.ofKan ⟨R.obj A.val, hR _⟩) y := Edge.mk (spaces.{u}.δ 0 t) hr
    ((spaces.{u}.δ_comp_δ_apply (i := 0) (j := 0) le_rfl t).symm.trans
      ((congrArg (spaces.{u}.δ 0) hg').trans g.tgt_eq))
  let i : Edge (spaces.ofKan Z) (spaces.ofKan ⟨R.obj A.val, hR _⟩) :=
    Edge.mk (spaces.{u}.δ 2 t)
      ((spaces.{u}.δ_comp_δ_apply (i := 1) (j := 1) le_rfl t).trans
        ((congrArg (spaces.{u}.δ 1) hg').trans g.src_eq))
      ((spaces.{u}.δ_comp_δ_apply (i := 0) (j := 1) (by decide) t).trans hr)
  exact hA.of_triangle (Edge.CompStruct.mk t rfl rfl hg' : Edge.CompStruct i r g) hg

end

end HigherToposTheory
