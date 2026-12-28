module

public import HigherToposTheory.Chapter7.CompactArrowPointComma
import all HigherToposTheory.Chapter7.CompactArrowPointComma

import HigherToposTheory.Chapter5.CompactlyGeneratedEquivalence
import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter6.CanonicalTopologies
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.SlicewiseEquivalences
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence

/-!
# Effective-epimorphic locality of compact étale charts

An iterated small cover can be flattened into a single cover: a monomorphism through which every
composite chart factors first contains the image of each inner cover, then the outer cover.
The iterated slice at each inner chart compares to the slice at its original projected vertex.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.SliceClassification (sliceOver sliceProj)
open LeanFormalizations.Quasicategories (IsFinal simplicialJoinInl simplicialJoinInr)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem small_discreteNerve {I : Type (u + 1)} [Small.{u} I] :
    FunctorToTypes.Small.{u} (nerve (Discrete I)) := by
  intro d
  exact small_of_injective
    (f := fun s : (nerve (Discrete I)).obj d ↦ (s.obj 0).as)
    (fun s t h ↦ by
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      have hs : (s.obj 0).as = (s.obj i).as :=
        Discrete.eq_of_hom (s.map (homOfLE (Fin.zero_le i)))
      have ht : (t.obj 0).as = (t.obj i).as :=
        Discrete.eq_of_hom (t.map (homOfLE (Fin.zero_le i)))
      exact Discrete.ext (hs.symm.trans (h.trans ht)))

private theorem exists_discreteNerve_vertex {I : Type (u + 1)} (j : (nerve (Discrete I)) _⦋0⦌) :
    ∃ i : I, SSet.yonedaEquiv (discreteNerveVertex I i) = j := by
  let j' : ComposableArrows (Discrete I) 0 := j
  exact ⟨(j'.obj 0).as, (Equiv.apply_symm_apply SSet.yonedaEquiv _).trans
    (ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (by subsingleton))⟩

private theorem homMk_comp_of_same_edges {Z : SSet.{u + 1}}
    {x y z x' y' z' : Z _⦋0⦌}
    {a : Z.Edge x y} {b : Z.Edge y z} {c : Z.Edge x z}
    {a' : Z.Edge x' y'} {b' : Z.Edge y' z'} {c' : Z.Edge x' z'}
    (ha : a.edge = a'.edge) (hb : b.edge = b'.edge) (hc : c.edge = c'.edge)
    (h : homMk a ≫ homMk b = homMk c) : homMk a' ≫ homMk b' = homMk c' := by
  obtain rfl : x = x' := a.src_eq.symm.trans ((congrArg (Z.δ 1) ha).trans a'.src_eq)
  obtain rfl : y = y' := a.tgt_eq.symm.trans ((congrArg (Z.δ 0) ha).trans a'.tgt_eq)
  obtain rfl : z = z' := b.tgt_eq.symm.trans ((congrArg (Z.δ 0) hb).trans b'.tgt_eq)
  rwa [← Edge.ext ha, ← Edge.ext hb, ← Edge.ext hc]

private theorem exists_flattenedCover {Z : SSet.{u + 1}} [Z.Quasicategory]
    (hZ : IsInfinityTopos.{u, u + 1} Z)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (c : simplicialRightCone K ⟶ Z) (hc : IsColimitDiagram c) {t : Z _⦋0⦌}
    (e : Z.Edge (colimitConeApex c) t) (he : IsEffectiveEpimorphism e)
    (L : K _⦋0⦌ → SSet.{u + 1}) (hL : ∀ k, FunctorToTypes.Small.{u} (L k))
    (d : ∀ k, simplicialRightCone (L k) ⟶ Z) (hd : ∀ k, IsColimitDiagram (d k))
    (f : ∀ k, Z.Edge (colimitConeApex (d k)) ((simplicialRightConeDiagram.app K ≫ c).app _ k))
    (hf : ∀ k, IsEffectiveEpimorphism (f k)) :
    ∃ (J : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} J)
      (q : simplicialRightCone J ⟶ Z) (_ : IsColimitDiagram q)
      (p : Z.Edge (colimitConeApex q) t), IsEffectiveEpimorphism p ∧
      ∀ j : J _⦋0⦌, ∃ (k : K _⦋0⦌) (l : (L k) _⦋0⦌),
        (simplicialRightConeDiagram.app J ≫ q).app _ j =
          (simplicialRightConeDiagram.app (L k) ≫ d k).app _ l := by
  have hU := hZ.connectivityAmbient.hasUniversalColimitsOfShape
  have hColim := hZ.connectivityAmbient.exists_isInfinityColimit
  have hSmallColim (M : SSet.{u + 1}) [FunctorToTypes.Small.{u} M] :
      ∀ r : M ⟶ Z, ∃ v, IsInfinityColimit r v := by
    intro r
    obtain ⟨q, hq, hc⟩ := hZ.exists_smallColimitDiagram r
    refine ⟨(simplicialUndercategoryVertexEquiv r).symm ⟨q, hq⟩,
      (isInfinityColimit_iff_isColimitDiagram r _).2 ?_⟩
    rwa [Equiv.apply_symm_apply]
  let I := Σ k : K _⦋0⦌, (L k) _⦋0⦌
  let : ∀ k, Small.{u} ((L k) _⦋0⦌) := fun k ↦ hL k _
  have : Small.{u} I := inferInstance
  let J : SSet.{u + 1} := nerve (Discrete I)
  have : FunctorToTypes.Small.{u} J := small_discreteNerve
  let v (i : I) := (simplicialRightConeDiagram.app (L i.1) ≫ d i.1).app _ i.2
  let a (k : K _⦋0⦌) := (joinConeLeg c k).comp e
  let g (i : I) : Z.Edge (v i) t := ((joinConeLeg (d i.1) i.2).comp (f i.1)).comp (a i.1)
  have hA (k : K _⦋0⦌) :
      homMk (joinConeLeg c k) ≫ homMk e = homMk (a k) :=
    SSet.HomotopyCategory.homMk_comp_homMk ((joinConeLeg c k).compStruct e)
  have hG (i : I) :
      (homMk (joinConeLeg (d i.1) i.2) ≫ homMk (f i.1)) ≫ homMk (a i.1) =
        homMk (g i) := by
    rw [SSet.HomotopyCategory.homMk_comp_homMk ((joinConeLeg (d i.1) i.2).compStruct (f i.1))]
    exact SSet.HomotopyCategory.homMk_comp_homMk
      (((joinConeLeg (d i.1) i.2).comp (f i.1)).compStruct (a i.1))
  obtain ⟨q, hq, hqColim⟩ := hZ.exists_smallColimitDiagram (simplicialJoinInl J Δ[0] ≫ edgeFamilyCone g)
  obtain ⟨p₀, hp₀⟩ := exists_edge_joinConeLeg_comp_of_isColimitDiagram hqColim hq.symm
  let p : Z.Edge (colimitConeApex q) t :=
    p₀.ofEq rfl (yonedaEquiv_simplicialJoinInr_comp_edgeFamilyCone g)
  have hLeg (i : I) : ∃ ℓ : Z.Edge (v i) (colimitConeApex q),
      homMk ℓ ≫ homMk p = homMk (g i) := by
    let j := SSet.yonedaEquiv (discreteNerveVertex I i)
    obtain ⟨ℓ, -, hℓ⟩ := hp₀ j
    let ℓ' := ℓ.ofEq (edgeFamilyCone_app_discreteNerveVertex g i) rfl
    have hEq := joinConeLeg_edgeFamilyCone_edge g i
    refine ⟨ℓ', ?_⟩
    exact homMk_comp_of_same_edges (a := ℓ) (b := p₀)
      (c := joinConeLeg (edgeFamilyCone g) j) (b' := p) (c' := g i) rfl rfl hEq hℓ
  refine ⟨J, inferInstance, q, hqColim, p, ?_, ?_⟩
  · refine (isEffectiveEpimorphism_iff_forall_isIso hU hColim p).2 fun m ⟨r, hr⟩ ↦ ?_
    refine (isEffectiveEpimorphism_iff_forall_joinConeLeg_comp hU hColim
      (hZ.hasSmallUniversalColimits K) (hSmallColim K) hc e).1 he m fun k ↦ ?_
    let m' := InfinityMonoOver.pullback hU.1 (a k) m
    have : FunctorToTypes.Small.{u} (L k) := hL k
    have hIso : IsIso (homMk m'.hom) := by
      refine (isEffectiveEpimorphism_iff_forall_joinConeLeg_comp hU hColim
        (hZ.hasSmallUniversalColimits (L k)) (hSmallColim (L k)) (hd k) (f k)).1 (hf k) m' fun l ↦ ?_
      refine (InfinityMonoOver.exists_comp_pullback_iff hU.1 (a k) m _).2 ?_
      obtain ⟨ℓ, hℓ⟩ := hLeg ⟨k, l⟩
      refine ⟨homMk ℓ ≫ r, ?_⟩
      rw [Category.assoc, hr]
      exact hℓ.trans (hG ⟨k, l⟩).symm
    obtain ⟨s, hs⟩ := (InfinityMonoOver.exists_comp_pullback_iff hU.1 (a k) m
      (𝟙 _)).1 ⟨inv (homMk m'.hom), IsIso.inv_hom_id _⟩
    exact ⟨s, by rw [hs, Category.id_comp, hA]⟩
  · intro j
    obtain ⟨i, rfl⟩ := exists_discreteNerve_vertex j
    refine ⟨i.1, i.2, ?_⟩
    refine (congrArg (fun r : J ⟶ Z ↦ r.app (op ⦋0⦌)
      (SSet.yonedaEquiv (discreteNerveVertex I i))) hq).trans ?_
    exact edgeFamilyCone_app_discreteNerveVertex g i

attribute [local instance] quasicategory_simplicialOvercategory

private theorem exists_projected_compactChart {Z : SSet.{u + 1}} [Z.Quasicategory]
    {x U : Z _⦋0⦌} (V : (sliceOver U) _⦋0⦌)
    (π : GeometricMorphism.{u, u + 1} (sliceOver U) Z)
    (hπ : IsQuasicategoryLeftAdjoint (sliceProj U) π.inverseImage)
    (ρ : GeometricMorphism.{u, u + 1} (sliceOver V) (sliceOver U))
    (hρ : IsQuasicategoryLeftAdjoint (sliceProj V) ρ.inverseImage)
    (q : GeometricMorphism.{u, u + 1} (sliceOver V) spaces.{u})
    (C : spaces.{u} _⦋0⦌)
    (hC : Nonempty ((mapHomotopyCategory ρ.inverseImage).obj
      (HomotopyCategory.mk (π.inverseImage.app (op ⦋0⦌) x)) ≅
      (mapHomotopyCategory q.inverseImage).obj (HomotopyCategory.mk C))) :
    let W := (sliceProj U).app (op ⦋0⦌) V
    ∃ (π' : GeometricMorphism.{u, u + 1} (sliceOver W) Z)
      (_ : IsQuasicategoryLeftAdjoint (sliceProj W) π'.inverseImage)
      (q' : GeometricMorphism.{u, u + 1} (sliceOver W) spaces.{u}),
      Nonempty ((mapHomotopyCategory π'.inverseImage).obj (HomotopyCategory.mk x) ≅
        (mapHomotopyCategory q'.inverseImage).obj (HomotopyCategory.mk C)) := by
  let W := (sliceProj U).app (op ⦋0⦌) V
  let E : sliceOver V ⟶ sliceOver W :=
    simplicialOvercategoryPostcomp (SSet.const V) (sliceProj U) ≫
      eqToHom (congrArg simplicialOvercategory (SSet.const_comp V (sliceProj U)))
  have hE : categoricalEquivalences E := categoricalEquivalences.comp_mem _ _
    ((isSlicewiseEquivalence_simplicialOvercategoryProjection (SSet.const U)) (SSet.const V))
    (categoricalEquivalences.of_isIso _)
  have changeProjection {p r : (Δ[0] : SSet.{u + 1}) ⟶ Z} (h : p = r) :
      eqToHom (congrArg simplicialOvercategory h) ≫ simplicialOvercategoryProjection r =
        simplicialOvercategoryProjection p := by
    subst r
    simp
  have hProj : E ≫ sliceProj W = sliceProj V ≫ sliceProj U := by
    dsimp only [E, W, sliceProj]
    rw [Category.assoc, changeProjection (SSet.const_comp V (sliceProj U)),
      simplicialOvercategoryPostcomp_projection]
  obtain ⟨E', hEE', hE'E⟩ := PresheafToposCotensors.exists_homotopyInverse hE
  obtain ⟨π', hπ', -⟩ := π.targetTopos.exists_geometricMorphism_slice W
  obtain ⟨ψ, hψ, -⟩ := EtaleSliceFibration.isEtaleLeftGeometricMorphism_of_categoricalEquivalences
    ρ.sourceTopos π'.sourceTopos hE
  have hComp := isQuasicategoryLeftAdjoint_comp (sliceProj V) (sliceProj U)
    ρ.inverseImage π.inverseImage hρ hπ
  have hAdj := isQuasicategoryLeftAdjoint_comp E (sliceProj W) E' π'.inverseImage
    (isQuasicategoryLeftAdjoint_of_areHomotopic_id hEE' hE'E) hπ'
  rw [hProj] at hAdj
  have hTransport : AreHomotopic π'.inverseImage ((π.inverseImage ≫ ρ.inverseImage) ≫ E) := by
    have h := hE'E.comp_left π'.inverseImage
    rw [Category.comp_id, ← Category.assoc] at h
    exact h.symm.trans ((hAdj.areHomotopic_rightAdjoint hComp).comp_right E)
  obtain ⟨iso⟩ := CompactlyGeneratedEquivalence.homotopyCategory_iso_of_areHomotopic hTransport x
  obtain ⟨isoC⟩ := hC
  refine ⟨π', hπ', ψ.comp q, ⟨?_⟩⟩
  change _ ≅ HomotopyCategory.mk ((q.inverseImage ≫ ψ.inverseImage).app _ C)
  rw [hψ]
  exact iso ≪≫ (mapHomotopyCategory E).mapIso isoC

/-- Local constancy with compact values descends along a small effective-epimorphic cover.
The cover may have any small simplicial indexing shape. At each vertex, the hypothesis concerns
the actual inverse image right adjoint to the slice projection. -/
theorem IsEtaleLocallyConstantCompact.of_effectiveEpimorphicCover
    {Z : SSet.{u + 1}} [Z.Quasicategory] (hZ : IsInfinityTopos.{u, u + 1} Z)
    {x : Z _⦋0⦌} {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (c : simplicialRightCone K ⟶ Z) (hc : IsColimitDiagram c)
    {t : Z _⦋0⦌} (ht : IsFinal Z t)
    (e : Z.Edge (colimitConeApex c) t) (he : IsEffectiveEpimorphism e)
    (hCharts : ∀ k : K _⦋0⦌,
      let U := (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k
      ∃ (π : GeometricMorphism.{u, u + 1} (sliceOver U) Z)
        (_ : IsQuasicategoryLeftAdjoint (sliceProj U) π.inverseImage),
        IsEtaleLocallyConstantCompact (π.inverseImage.app (op ⦋0⦌) x)) :
    IsEtaleLocallyConstantCompact x := by
  let U (k : K _⦋0⦌) := (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k
  choose π hπ hπx using hCharts
  simp only [IsEtaleLocallyConstantCompact] at hπx
  choose L hL d hd t' ht' f hf hV using hπx
  let d' (k : K _⦋0⦌) := d k ≫ sliceProj (U k)
  have hd' (k : K _⦋0⦌) : IsColimitDiagram (d' k) := by
    have : FunctorToTypes.Small.{u} (L k) := hL k
    exact (preservesSmallColimits_simplicialOvercategoryProjection hZ.admitsSmallColimits
      (SSet.const (U k))) (d k) (hd k)
  let b (k : K _⦋0⦌) : Z.Edge ((sliceProj (U k)).app _ (t' k)) (U k) :=
    overVertexEdgeStruct (U k) (t' k)
  have hb (k : K _⦋0⦌) : IsIso (homMk (b k)) := by
    have hid := isFinal_overcategoryVertex_id (U k)
    obtain ⟨s⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 (ht' k)).isTerminal_homotopyCategory
    obtain ⟨t⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hid).isTerminal_homotopyCategory
    let i := (overHomotopyFunctor (U k)).mapIso (s.uniqueUpToIso t)
    rw [overHomotopyFunctor_obj_mk, overHomotopyFunctor_obj_mk] at i
    have : IsIso i.hom.left := Functor.map_isIso (Over.forget _) i.hom
    have : IsIso (homMk (overVertexEdgeStruct (U k) (overcategoryVertex (Edge.id (U k))))) :=
      isIso_homMk_of_edge_eq (Edge.id (U k)) _
        (overVertexEdgeStruct_overcategoryVertex _).symm (by rw [HomotopyCategory.homMk_id]; infer_instance)
    have hw := i.hom.w
    change i.hom.left ≫ homMk (overVertexEdgeStruct (U k) (overcategoryVertex (Edge.id (U k)))) =
      homMk (overVertexEdgeStruct (U k) (t' k)) at hw
    change IsIso (homMk (overVertexEdgeStruct (U k) (t' k)))
    rw [← hw]
    exact IsIso.comp_isIso
  let f' (k : K _⦋0⦌) : Z.Edge (colimitConeApex (d' k)) (U k) :=
    ((f k).map (sliceProj (U k))).comp (b k)
  have hf' (k : K _⦋0⦌) : IsEffectiveEpimorphism (f' k) := by
    have hProj := (isEffectiveEpimorphism_iff_map_sliceProjection (SSet.const (U k))
      hZ.connectivityAmbient.exists_isInfinityColimit (f k)).1 (hf k)
    exact isEffectiveEpimorphism_comp hZ.connectivityAmbient.hasUniversalColimitsOfShape
      hZ.connectivityAmbient.exists_isInfinityColimit
      (SSet.HomotopyCategory.homMk_comp_homMk (((f k).map (sliceProj (U k))).compStruct (b k)))
      hProj (isEffectiveEpimorphism_of_isIso _ (hb k))
  obtain ⟨J, hJ, D, hD, p, hp, hJv⟩ := exists_flattenedCover hZ c hc e he L hL d' hd' f' hf'
  refine ⟨J, hJ, D, hD, t, ht, p, hp, fun j ↦ ?_⟩
  obtain ⟨k, l, hl⟩ := hJv j
  dsimp only
  rw [hl]
  obtain ⟨ρ, hρ, q, C, hC, hi⟩ := hV k l
  obtain ⟨π', hπ', q', hi'⟩ := exists_projected_compactChart _ (π k) (hπ k) ρ hρ q C hi
  exact ⟨π', hπ', q', C, hC, hi'⟩

end

end HigherToposTheory
