module

import HigherToposTheory

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open HigherToposTheory
open scoped Simplicial

universe u

noncomputable section

private abbrev baseVertex (i : Fin 3) : (Δ[2] : SSet.{u}) _⦋0⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋2⦌ i)

private theorem baseVertex_injective : Function.Injective (baseVertex.{u}) := by
  intro i j h
  exact congrArg (fun k : ⦋0⦌ ⟶ ⦋2⦌ ↦ k.toOrderHom 0)
    (SSet.stdSimplex.objEquiv.symm.injective h)

private abbrev keep (x : (Δ[2] : SSet.{u}).HomotopyCategory) : Prop :=
  HomotopyCategory.objEquiv x ≠ baseVertex 2

private abbrev twoVertices := fullSubcategory (Δ[2] : SSet.{u}) keep.{u}

private def included (i : Fin 2) : (twoVertices.{u} : SSet.{u}) _⦋0⦌ :=
  ⟨baseVertex i.castSucc, (mem_fullSubcategory_obj_zero keep.{u} _).2
    (fun h ↦ (Fin.ne_of_lt i.castSucc_lt_last : (i.castSucc : Fin 3) ≠ 2) (baseVertex_injective h))⟩

private abbrev oldInclusion := twoVertices.{u}.ι

private abbrev repeatedImage :
    ((twoVertices.{u} : SSet.{u}) ⊗ coherentIso.{u}) ⟶ (Δ[2] : SSet.{u}) :=
  fst _ _ ≫ oldInclusion.{u}

private abbrev addVertex : (Δ[2] : SSet.{u}) ⟶ (Δ[3] : SSet.{u}) := stdSimplex.δ (0 : Fin 4)

private abbrev endpointSection :
    (twoVertices.{u} : SSet.{u}) ⟶ (twoVertices.{u} : SSet.{u}) ⊗ coherentIso.{u} :=
  lift (𝟙 _) (SSet.const coherentIso.x₀)

private abbrev oldArrow := Arrow.mk oldInclusion.{u}

private abbrev movedArrow := Arrow.mk (repeatedImage.{u} ≫ addVertex.{u})

private def movingSquare : oldArrow.{u} ⟶ movedArrow.{u} :=
  Arrow.homMk endpointSection.{u} addVertex.{u} (by
    change endpointSection ≫ (fst _ _ ≫ oldInclusion) ≫ addVertex = oldInclusion ≫ addVertex
    rw [← Category.assoc, ← Category.assoc, lift_fst, Category.id_comp])

private theorem repeatedImage_fullyFaithful : SimplicialMap.IsFullyFaithful repeatedImage.{u} := by
  let : (Δ[2] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 2
  have h : categoricalEquivalences (fst (twoVertices.{u} : SSet.{u}) coherentIso.{u}) := by
    apply categoricalEquivalences.of_precomp endpointSection.{u} _
      (SSet.coherentIso.categoricalEquivalence_cylinder_endpoint _ _)
    rw [lift_fst]
    exact categoricalEquivalences.id_mem _
  exact ((SimplicialMap.isGeometricEquivalence_iff _).1
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 h)).1.comp
      (isFullyFaithful_fullSubcategory_ι keep.{u})

-- The source repeats the vertex through the walking isomorphism. The target
-- image contains two distinct vertices and misses the third.
example :
    ¬ Function.Injective (repeatedImage.{u}.app (op ⦋0⦌)) ∧
      baseVertex.{u} 0 ∈ Set.range (repeatedImage.{u}.app (op ⦋0⦌)) ∧
      baseVertex.{u} 1 ∈ Set.range (repeatedImage.{u}.app (op ⦋0⦌)) ∧
      baseVertex.{u} 2 ∉ Set.range (repeatedImage.{u}.app (op ⦋0⦌)) ∧
      SimplicialMap.IsCategoricalEquivalence (toFullVertexImagePullback repeatedImage.{u}) ∧
      SimplicialMap.IsFullyFaithful (repeatedImage.{u} ⊗ₘ oldInclusion.{u}) := by
  let : (Δ[2] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 2
  let : InnerFibration oldInclusion.{u} := innerFibration_fullSubcategory_ι keep.{u}
  let : (twoVertices.{u} : SSet.{u}).Quasicategory :=
    SSet.quasicategory_of_innerFibration oldInclusion.{u}
  let : ((twoVertices.{u} : SSet.{u}) ⊗ coherentIso.{u}).Quasicategory :=
    SSet.quasicategory_of_innerFibration (snd (twoVertices.{u} : SSet.{u}) coherentIso.{u})
  refine ⟨?_, ⟨(included 0, coherentIso.x₀), rfl⟩, ⟨(included 1, coherentIso.x₀), rfl⟩, ?_,
    (fullyFaithful_fullVertexImagePullbackFactorization repeatedImage_fullyFaithful).1,
    SimplicialMap.IsFullyFaithful.tensorHom repeatedImage_fullyFaithful
      (isFullyFaithful_fullSubcategory_ι keep.{u})⟩
  · intro h
    have he : (included.{u} 0, coherentIso.x₀.{u}) = (included 0, coherentIso.x₁) := h rfl
    exact coherentIso_x₀_ne_x₁ (congrArg Prod.snd he)
  · rintro ⟨z, hz⟩
    exact ((mem_fullSubcategory_obj_zero keep.{u} z.1.val).1 z.1.property) hz

-- Both legs of the canonical nerve pullback use the actual maps of this square.
example :
    fullVertexImagePullbackMap movingSquare.{u} ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ addVertex.{u} ∧
    fullVertexImagePullbackMap movingSquare.{u} ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ nerveMap (fullVertexImageHomotopyMap movingSquare.{u}) :=
  ⟨fullVertexImagePullbackMap_fst movingSquare.{u}, fullVertexImagePullbackMap_snd movingSquare.{u}⟩

example :
    toFullVertexImage oldInclusion.{u} ≫ fullVertexImageMap movingSquare.{u} =
      endpointSection.{u} ≫ toFullVertexImage (repeatedImage.{u} ≫ addVertex.{u}) :=
  toFullVertexImage_naturality movingSquare.{u}

example :
    toFullVertexImagePullback oldArrow.{u}.hom ≫ fullVertexImagePullbackMap movingSquare.{u} =
      movingSquare.{u}.left ≫ toFullVertexImagePullback movedArrow.{u}.hom :=
  toFullVertexImagePullback_naturality movingSquare.{u}

example (Z : SSet.{u}) :
    (MonoidalClosed.pre addVertex.{u}).app Z ≫ (MonoidalClosed.pre (fullVertexImage oldInclusion.{u}).ι).app Z =
      (MonoidalClosed.pre (fullVertexImage (repeatedImage.{u} ≫ addVertex.{u})).ι).app Z ≫
        (MonoidalClosed.pre (fullVertexImageMap movingSquare.{u})).app Z :=
  fullVertexImageMap_precomp movingSquare.{u} Z
