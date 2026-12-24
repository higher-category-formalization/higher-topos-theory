module

public import HigherToposTheory.Chapter5.ColimitFunctorLimitDiagrams
public import HigherToposTheory.Chapter5.SiftedSpaceLimits
public import HigherToposTheory.Chapter5.SiftedSimplicialSets
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
import all HigherToposTheory.Chapter5.ColimitFunctorLimitDiagrams
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter7.FunctorFilteredColimits
import HigherToposTheory.Chapter1.SimplicialJoinStructure
import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import HigherToposTheory.Chapter2.MinimalModels
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.KappaSmallColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.LocalizationColimits
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter5.RightExact
import HigherToposTheory.Chapter5.SiftedColimitProducts
import HigherToposTheory.Chapter7.InfinityToposConnectivity

/-!
# Sifted colimits in an ∞-topos preserve finite products

[HTT Remark 5.5.8.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=526), April 2017, printed
p. 508. The remark says that Lemma 5.5.8.11 applies to every ∞-topos `X`. We prove the conclusion of
that lemma: colimits in `X` indexed by a sifted simplicial set preserve finite products.

* `IsInfinityTopos.exists_colimitFunctor_isProductDiagram_of_sifted`: there is a colimit functor
  `Fun(K, X) ⟶ X`, and it carries finite products to products.
* `IsInfinityTopos.isProductDiagram_colimitFunctorFromSection_of_sifted`: this holds for each choice
  of the colimit functor.
* `IsInfinityTopos.isProductDiagram_colimitConeApex_of_sifted`: the form for a colimit of functors
  `S ⟶ X` and a product cone in `S`.

HTT refers to its Lemma 6.1.3.14 for the hypothesis that products preserve colimits separately in
each variable. That hypothesis is verified in `HigherToposTheory.Chapter7.UniversalColimitProducts`.
It is not used here, because the route is different. For spaces the result is
`isProductDiagram_colimitConeApex_of_sifted`, and for presheaves of spaces it follows by evaluation.
An ∞-topos is a left exact localization of such a presheaf ∞-category. A colimit in `X` is the
localization of the colimit of the underlying presheaves, and the localization functor preserves
finite products.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open FunctorFilteredColimits

set_option backward.isDefEq.respectTransparency false

private theorem uncurry_comp_map {V K X Y : SSet.{u}} (p : V ⟶ (ihom K).obj X) (F : X ⟶ Y) :
    p ≫ (ihom K).map F = curry (uncurry p ≫ F) := by
  apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_right]

/-- Homotopic functors act on families of diagrams by homotopic maps. -/
private theorem areHomotopic_comp_map {V K X Y : SSet.{u}} [Y.Quasicategory]
    (p : V ⟶ (ihom K).obj X) {F G : X ⟶ Y} (h : AreHomotopic F G) :
    AreHomotopic (p ≫ (ihom K).map F) (p ≫ (ihom K).map G) := by
  have : ((ihom K).obj Y).Quasicategory := functorSimplicialSet_quasicategory K Y
  rw [uncurry_comp_map, uncurry_comp_map]
  exact (areHomotopic_iff_areLeftHomotopic (C := (ihom K).obj Y) _ _).2
    ((areLeftHomotopic_curry_iff _ _).2
      ((areHomotopic_iff_areLeftHomotopic _ _).1 (h.comp_left (uncurry p))))

/-- The counit of an adjunction with fully faithful right adjoint is an equivalence. -/
private theorem areHomotopic_counit {C X : SSet.{u}} {L : C ⟶ X} {R : X ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R) :
    AreHomotopic (R ≫ L) (𝟙 X) := by
  have : C.Quasicategory := by obtain ⟨M, -, -⟩ := hAdj; exact M.sourceQuasicategory
  have : X.Quasicategory := by obtain ⟨M, -, -⟩ := hAdj; exact M.targetQuasicategory
  have : C.op.Quasicategory := quasicategory_op
  have : X.op.Quasicategory := quasicategory_op
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj.op
  have hE := η.isEquivalenceCylinder_whisker_opCounit hη hR (𝟙 X)
  have h := functionSpaceIsoClass_eq_of_cylinder _ fun t ↦
    (isIso_homMk_iff_nonempty_invStruct _).1
      ((EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff _).1 hE t)
  rw [SSet.ι₀_comp_assoc, SSet.ι₁_comp_assoc, η.opCounit.h₀, η.opCounit.h₁] at h
  exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h

private theorem transposeFamily_map {I T X Y : SSet.{u}} (f : T ⟶ (ihom I).obj X) (F : X ⟶ Y) :
    transposeFamily (f ≫ (ihom I).map F) = transposeFamily f ≫ (ihom T).map F := by
  apply uncurry_injective
  rw [transposeFamily, uncurry_curry, uncurry_natural_right, uncurry_natural_right,
    transposeFamily, uncurry_curry, Category.assoc]

private theorem diagram_post {J X Y : SSet.{u}} (z : ((ihom J).obj X) _⦋0⦌) (F : X ⟶ Y) :
    (functionSpaceVertexEquiv J Y).symm (((ihom J).map F).app (op ⦋0⦌) z) =
      (functionSpaceVertexEquiv J X).symm z ≫ F := by
  have h := vertexEquiv_post z F
  rwa [diagramVertexEquiv_eq, diagramVertexEquiv_eq] at h

private theorem apex_post {K X Y : SSet.{u}} (q : simplicialRightCone K ⟶ X) (F : X ⟶ Y) :
    colimitConeApex (q ≫ F) = F.app (op ⦋0⦌) (colimitConeApex q) := by
  unfold colimitConeApex
  rw [← SSet.yonedaEquiv_comp, Category.assoc]

section Localization

variable {T X K : SSet.{u + 1}} {L : (ihom T).obj spaces.{u} ⟶ X}
  {R : X ⟶ (ihom T).obj spaces.{u}}

/-- The result for a left exact localization of `Fun(T, 𝒮)` with finite limits. -/
private theorem isProductDiagram_of_localization (hAdj : IsQuasicategoryLeftAdjoint L R)
    (hR : SimplicialMap.IsFullyFaithful R) (hL : IsLeftExact L)
    (hX : ∀ (B : SSet.{u + 1}) [B.Finite] (d : B ⟶ X), ∃ q : simplicialLeftCone B ⟶ X,
      simplicialLeftConeDiagram.app B ≫ q = d ∧ IsLimitDiagram q)
    [FunctorToTypes.Small.{u} K] (hK : Nonempty (K _⦋0⦌)) (hdiag : IsCofinal (lift (𝟙 K) (𝟙 K)))
    {s : functorSimplicialSet K X ⟶ (colimitDiagrams K X : SSet.{u + 1})}
    (hs : s ≫ colimitDiagramRestriction K X = 𝟙 _) {A : Type (u + 1)} [Finite A]
    (p : simplicialLeftCone (nerve (Discrete A)) ⟶ functorSimplicialSet K X)
    (hp : IsProductDiagram p) : IsProductDiagram (p ≫ colimitFunctorFromSection s) := by
  let B : SSet.{u + 1} := nerve (Discrete A)
  let J := simplicialLeftCone B
  let P := (ihom T).obj spaces.{u}
  have : P.Quasicategory := functorSimplicialSet_quasicategory _ _
  have : X.Quasicategory := by obtain ⟨M, -, -⟩ := hAdj; exact M.targetQuasicategory
  have : B.Quasicategory := inferInstanceAs (nerve (Discrete A)).Quasicategory
  have : (Δ[0] : SSet.{u + 1}).Quasicategory := inferInstance
  have : J.Quasicategory := quasicategory_simplicialJoin (Δ[0] : SSet.{u + 1}) B
  have : B.Finite := (isKappaSmall_aleph0_iff.{u + 1, 0} B).1
    (hasCardinalLT_discreteNerve_nonDegenerate ((hasCardinalLT_aleph0_iff A).2 inferInstance))
  have : FunctorToTypes.Small.{u} B := fun _ ↦ inferInstance
  change J ⟶ (ihom K).obj X at p
  have hpt (k : K _⦋0⦌) : IsLimitDiagram (p ≫ evalAtVertex k X) :=
    (isLimitDiagram_functor_iff p fun k ↦ hX B _).1 hp k
  let p' : J ⟶ (ihom K).obj P := p ≫ (ihom K).map R
  obtain ⟨e, he, hec⟩ := exists_colimitDiagram_functorSimplicialSet (K := K) (S := J) (D := P)
    (transposeFamily p') fun j ↦ exists_colimitDiagram_functorSimplicialSet _
      fun t ↦ exists_colimitDiagram_spaces _
  have hex (x : J _⦋0⦌) : IsColimitDiagram (e ≫ evalAtVertex x P) :=
    (isColimitDiagram_functorSimplicialSet_iff e fun j ↦
      exists_colimitDiagram_functorSimplicialSet _ fun t ↦ exists_colimitDiagram_spaces _).1 hec x
  let a : J ⟶ P := (functionSpaceVertexEquiv J P).symm (colimitConeApex e)
  have ha : IsLimitDiagram a := isLimitDiagram_functor_of_pointwise a fun t ↦ by
    let c : simplicialRightCone K ⟶ (ihom J).obj spaces.{u} :=
      e ≫ (ihom J).map (evalAtVertex t spaces.{u})
    have hc : IsColimitDiagram c := (isColimitDiagram_functorSpaces_iff c).2 fun x ↦ by
      dsimp only [c]
      rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc]
      exact (isColimitDiagram_functorSpaces_iff _).1 (hex x) t
    have h := isProductDiagram_colimitConeApex_of_sifted hK hdiag hc (𝟙 J) fun v ↦ by
      have hv : (functionSpaceVertexEquiv J spaces.{u}).symm
          ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) v) =
            ((p ≫ evalAtVertex v X) ≫ R) ≫ evalAtVertex t spaces.{u} := by
        dsimp only [c]
        rw [← Category.assoc, he]
        change (functionSpaceVertexEquiv J spaces.{u}).symm (((ihom J).map _).app (op ⦋0⦌)
          ((transposeFamily p').app (op ⦋0⦌) v)) = _
        rw [diagram_post, ← transposeFamily_apply, transposeFamily_twice, Category.assoc p,
          ihom_map_comp_evalAtVertex, ← Category.assoc p]
      refine (congrArg (fun f : J ⟶ spaces.{u} ↦ IsLimitDiagram f)
        ((Category.id_comp _).trans hv)).mpr ?_
      exact (isLimitDiagram_functor_iff _ fun t ↦ by
        obtain ⟨q, hq, -, hq'⟩ := exists_limitDiagram_spaces (K := B)
          ((simplicialLeftConeDiagram.app B ≫ (p ≫ evalAtVertex v X) ≫ R) ≫
            evalAtVertex t spaces.{u})
        exact ⟨q, hq, hq'⟩).1 (hAdj.isLimitDiagram_comp _ (hpt v)) t
    have hv : (functionSpaceVertexEquiv J spaces.{u}).symm (colimitConeApex c) =
        a ≫ evalAtVertex t spaces.{u} :=
      (congrArg _ (apex_post e _)).trans (diagram_post _ _)
    exact (congrArg (fun f : J ⟶ spaces.{u} ↦ IsLimitDiagram f)
      ((Category.id_comp _).trans hv)).mp h
  let e' : simplicialRightCone K ⟶ (ihom J).obj X := e ≫ (ihom J).map L
  have he' (x : J _⦋0⦌) : IsColimitDiagram (e' ≫ evalAtVertex x X) := by
    dsimp only [e']
    rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc]
    exact hAdj.isColimitDiagram_comp _ (hex x)
  have h := areHomotopic_apex_transpose hs e' he'
  have hbase : transposeFamily (simplicialRightConeDiagram.app K ≫ e') =
      p ≫ (ihom K).map (R ≫ L) := by
    dsimp only [e']
    rw [← Category.assoc, he, transposeFamily_map, transposeFamily_twice, Functor.map_comp]
    exact Category.assoc _ _ _
  have hapex : (functionSpaceVertexEquiv J X).symm (colimitConeApex e') = a ≫ L :=
    (congrArg _ (apex_post e _)).trans (diagram_post _ _)
  rw [hbase, hapex] at h
  have h' := (areHomotopic_comp_map p (areHomotopic_counit hAdj hR)).comp_right
    (colimitFunctorFromSection s)
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h'
  exact (isLimitDiagram_iff_of_areHomotopic (h.trans h')).1
    (hL.isLimitDiagram_postcomp inferInstance ha)

/-- A localization of `Fun(T, 𝒮)` has small colimits. -/
private theorem exists_colimitDiagram_of_localization (hAdj : IsQuasicategoryLeftAdjoint L R)
    (hR : SimplicialMap.IsFullyFaithful R) [FunctorToTypes.Small.{u} K] (d : K ⟶ X) :
    ∃ c : simplicialRightCone K ⟶ X, simplicialRightConeDiagram.app K ≫ c = d ∧
      IsColimitDiagram c := by
  obtain ⟨q, hq, hc⟩ := exists_colimitDiagram_functorSimplicialSet (d ≫ R)
    fun t ↦ exists_colimitDiagram_spaces _
  obtain ⟨-, -, -, E, -, -, -, hE, hcol⟩ := hAdj.localizationColimit hR d q hq hc
  exact ⟨_, hE, hcol⟩

end Localization

/-- An ∞-topos is a left exact localization of an ∞-category `Fun(T, 𝒮)`. -/
private theorem IsInfinityTopos.exists_localization {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) : ∃ (T : SSet.{u + 1})
      (L : (ihom T).obj spaces.{u} ⟶ X) (R : X ⟶ (ihom T).obj spaces.{u}),
      IsQuasicategoryLeftAdjoint L R ∧ SimplicialMap.IsFullyFaithful R ∧ IsLeftExact L := by
  have := hX.connectivityAmbient.quasicategory
  obtain ⟨C, hC, L, R, hAdj, hR, hL, -⟩ := hX
  let e : PresheafAmbient.presheaves.{u, u + 1} C ≅ printedPresheaves C :=
    uliftFunctorSelfIso.{u + 1} _
  let T : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let D := (ihom T).obj spaces.{u}
  have : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory := by
    obtain ⟨M, -, -⟩ := hAdj; exact M.sourceQuasicategory
  change PresheafAmbient.presheaves.{u, u + 1} C ≅ D at e
  have he : IsLeftExact e.inv := by
    have : D.op.Quasicategory := quasicategory_op
    have : (PresheafAmbient.presheaves.{u, u + 1} C).op.Quasicategory := quasicategory_op
    exact (isKappaLeftExact_iff_op _ _).2
      (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map e.inv))
  exact ⟨T, e.inv ≫ L, R ≫ e.hom,
    hAdj.of_endpointIso e.symm (Iso.refl X) (by simp) (by simp),
    SimplicialMap.IsFullyFaithful.comp hR ((SimplicialFunctor.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom)).1, he.comp hL⟩

/-- **HTT Remark 5.5.8.12, given a colimit functor.** Let `X` be an ∞-topos and let `K` be sifted
and degreewise `u`-small. Then each colimit functor `Fun(K, X) ⟶ X`, given by a choice `s` of
colimit diagrams, carries finite products to products. -/
theorem IsInfinityTopos.isProductDiagram_colimitFunctorFromSection_of_sifted {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (hK : HigherToposTheory.IsSifted K)
    {s : functorSimplicialSet K X ⟶ (colimitDiagrams K X : SSet.{u + 1})}
    (hs : s ≫ colimitDiagramRestriction K X = 𝟙 _) {A : Type (u + 1)} [Finite A]
    (p : simplicialLeftCone (nerve (Discrete A)) ⟶ functorSimplicialSet K X)
    (hp : IsProductDiagram p) : IsProductDiagram (p ≫ colimitFunctorFromSection s) := by
  obtain ⟨T, L, R, hAdj, hR, hL⟩ := hX.exists_localization
  exact isProductDiagram_of_localization hAdj hR hL hX.connectivityAmbient.exists_isLimitDiagram
    hK.nonempty hK.isCofinal_diag hs p hp

/-- **HTT Remark 5.5.8.12.** The conclusion of HTT Lemma 5.5.8.11 for an ∞-topos `X` and a sifted,
degreewise `u`-small simplicial set `K`: there is a colimit functor `Fun(K, X) ⟶ X`, and it carries
finite products to products. -/
theorem IsInfinityTopos.exists_colimitFunctor_isProductDiagram_of_sifted {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (hK : HigherToposTheory.IsSifted K) :
    ∃ s : functorSimplicialSet K X ⟶ (colimitDiagrams K X : SSet.{u + 1}),
      s ≫ colimitDiagramRestriction K X = 𝟙 _ ∧
        ∀ (A : Type (u + 1)) [Finite A]
          (p : simplicialLeftCone (nerve (Discrete A)) ⟶ functorSimplicialSet K X),
          IsProductDiagram p → IsProductDiagram (p ≫ colimitFunctorFromSection s) := by
  have := hX.connectivityAmbient.quasicategory
  obtain ⟨T, L, R, hAdj, hR, hL⟩ := hX.exists_localization
  obtain ⟨s, hs⟩ := exists_colimitDiagramSection_of_colimits (K := K)
    (exists_colimitDiagram_of_localization hAdj hR)
  exact ⟨s, hs, fun A _ p hp ↦
    hX.isProductDiagram_colimitFunctorFromSection_of_sifted hK hs p hp⟩

/-- **HTT Remark 5.5.8.12 for a colimit of functors.** Let `X` be an ∞-topos, let `K` be sifted
and degreewise `u`-small, and let `c` be a colimit diagram of functors `S ⟶ X` indexed by `K`. If
the functors indexed by `K` carry a finite product cone `q` of `S` to a product, then so does the
colimit. -/
theorem IsInfinityTopos.isProductDiagram_colimitConeApex_of_sifted {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {S K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (hK : HigherToposTheory.IsSifted K) {c : simplicialRightCone K ⟶ functorSimplicialSet S X}
    (hc : IsColimitDiagram c) {A : Type (u + 1)} [Finite A]
    (q : simplicialLeftCone (nerve (Discrete A)) ⟶ S)
    (hq : ∀ v : K _⦋0⦌, IsProductDiagram (q ≫ (functionSpaceVertexEquiv S X).symm
      ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) v))) :
    IsProductDiagram (q ≫ (functionSpaceVertexEquiv S X).symm (colimitConeApex c)) := by
  have := hX.connectivityAmbient.quasicategory
  obtain ⟨T, L, R, hAdj, hR, hL⟩ := hX.exists_localization
  obtain ⟨s, hs, h⟩ := hX.exists_colimitFunctor_isProductDiagram_of_sifted hK
  exact isLimitDiagram_comp_of_colimitFunctorFromSection hs (h A) q c
    (fun x ↦ (isColimitDiagram_functorSimplicialSet_iff c fun _ ↦
      exists_colimitDiagram_of_localization hAdj hR _).1 hc _) hq

end

end HigherToposTheory
