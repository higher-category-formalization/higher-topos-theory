module

import HigherToposTheory.Chapter6.GeometricMorphismCategories
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.EffectiveEpimorphisms
import all Examples.GeometricMorphismHomotopyDimension
import all HigherToposTheory.Chapter6.SubterminalPresheaves

/-!
# Examples for HTT Definition 6.3.1.10 and Remark 6.3.1.11

Non-trivial witnesses and negative examples for `Fun_*(X, Y)`, `Fun^*(Y, X)`, and their canonical
antiequivalence:

1. **The ∞-topos of spaces**: `𝟙 spaces` belongs to both `Fun_*(spaces, spaces)` and
   `Fun^*(spaces, spaces)`, edges correspond to simplicial homotopies, and the canonical
   antiequivalence restricts from Proposition 5.2.6.2 and can be chosen to match `𝟙 spaces`
   strictly.
2. **Slice ∞-topos `spaces_{/∅}` (strictness of `Fun^* ⊂ Fun^L` and `Fun_* ⊂ Fun^R`)**:
   By HTT Proposition 6.3.5.1, `spaces_{/∅}` is an ∞-topos and there is an adjoint triple
   `π_! ⊣ π^* ⊣ π_*` with `π_! : spaces_{/∅} ⟶ spaces` the slice projection and `π` a geometric
   morphism from `spaces_{/∅}` to `spaces`.
   * `π_* ∈ Fun_*(spaces_{/∅}, spaces)` and `π^* ∈ Fun^*(spaces, spaces_{/∅})`, matched strictly
     by an antiequivalence `Fun_*(spaces_{/∅}, spaces) ⟶ Fun^*(spaces, spaces_{/∅})ᵒᵖ`.
   * `π_!` is a left adjoint (`π_! ∈ Fun^L(spaces_{/∅}, spaces)`), yet `π_!` fails to preserve the
     final object (every object of `spaces_{/∅}` maps to `∅`, so its projection is empty), hence
     `π_! ∉ Fun^*(spaces_{/∅}, spaces)`.
   * Dually, `π^*` is a right adjoint (`π^* ∈ Fun^R(spaces, spaces_{/∅})`), yet `π^* ∉
     Fun_*(spaces, spaces_{/∅})` because its left adjoint `π_!` is not left exact.
   Thus both inclusions `Fun^* ⊆ Fun^L` and `Fun_* ⊆ Fun^R` are strict for ∞-topoi.
3. **Functors excluded from the geometric direct images**: the constant functor at the empty space
   `Δ[0] ⟶ spaces` is excluded from `Fun_*(Δ[0], spaces)`, and the projection `spaces ⟶ Δ[0]`
   belongs to `Fun^*(spaces, Δ[0])` (and is a right adjoint) but not to `Fun_*(spaces, Δ[0])`.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.AdjointFunctorCategories (FunLeft FunRight)
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension
open scoped Simplicial

namespace HigherToposTheoryExamples.GeometricMorphismCategories

noncomputable section

/-! ### 1. The ∞-topos of spaces -/

-- `Fun_*(spaces, spaces)` and `Fun^*(spaces, spaces)` are quasicategories containing `𝟙 spaces`,
-- with a canonical antiequivalence restricting Proposition 5.2.6.2 and matching `𝟙 spaces`.
example :
    (funGeometricMorphisms.{0, 1} spaces.{0} spaces.{0} : SSet).Quasicategory ∧
    (funInverseImages.{0, 1} spaces.{0} spaces.{0} : SSet).Quasicategory ∧
    (functorSimplicialSetVertexEquiv spaces.{0} spaces.{0}).symm (𝟙 spaces.{0}) ∈
      (funGeometricMorphisms.{0, 1} spaces.{0} spaces.{0}).obj (op ⦋0⦌) ∧
    (functorSimplicialSetVertexEquiv spaces.{0} spaces.{0}).symm (𝟙 spaces.{0}) ∈
      (funInverseImages.{0, 1} spaces.{0} spaces.{0}).obj (op ⦋0⦌) ∧
    (∃ F : (funInverseImages.{0, 1} spaces.{0} spaces.{0} : SSet) ⟶
        (funGeometricMorphisms.{0, 1} spaces.{0} spaces.{0} : SSet).op,
      SSet.categoricalEquivalences F ∧
      F.app (op ⦋0⦌) identity.inverseImageVertex =
        SSet.opObjEquiv.symm identity.pushforwardVertex) ∧
    (∃ (F : (FunLeft spaces.{0} spaces.{0} : SSet) ⟶ (FunRight spaces.{0} spaces.{0} : SSet).op)
      (F_geom : (funInverseImages.{0, 1} spaces.{0} spaces.{0} : SSet) ⟶
        (funGeometricMorphisms.{0, 1} spaces.{0} spaces.{0} : SSet).op),
      SSet.categoricalEquivalences F ∧ SSet.categoricalEquivalences F_geom ∧
      F_geom ≫ SSet.opFunctor.map (funGeometricMorphismsToFunRight.{0, 1} spaces.{0} spaces.{0}) =
        funInverseImagesToFunLeft.{0, 1} spaces.{0} spaces.{0} ≫ F) := by
  refine ⟨spacesTopos.quasicategory_funGeometricMorphisms spaces.{0},
    spacesTopos.quasicategory_funInverseImages spaces.{0},
    (mem_funGeometricMorphisms_symm_iff _).2 ⟨identity, rfl⟩,
    (mem_funInverseImages_symm_iff _).2 ⟨identity, rfl⟩, ?_, ?_⟩
  · obtain ⟨F, hF, hpt, _⟩ := exists_funInverseImages_antiequivalence_at identity
    exact ⟨F, hF, hpt⟩
  · obtain ⟨F, F_geom, hF, hFg, hcomm, _⟩ :=
      exists_adjointFunctorEquivalence_restricts_geometricMorphisms spacesTopos spacesTopos
    exact ⟨F, F_geom, hF, hFg, hcomm⟩

-- Edges in `Fun_*(spaces, spaces)` and `Fun^*(spaces, spaces)` correspond to simplicial homotopies.
example :
    let H : SSet.Homotopy (𝟙 spaces.{0}) (𝟙 spaces.{0}) :=
      { h := CartesianMonoidalCategory.fst spaces.{0} (Δ[1] : SSet.{1})
        h₀ := by simp
        h₁ := by simp
        rel := ((SSet.Subcomplex.isInitialBot (X := spaces.{0})).isInitialObj
          (MonoidalCategory.tensorRight (Δ[1] : SSet.{1}))).hom_ext _ _ }
    (identity.pushforwardEdgeEquiv identity ((identity.pushforwardEdgeEquiv identity).symm H)).h =
        CartesianMonoidalCategory.fst spaces.{0} (Δ[1] : SSet.{1}) ∧
    (identity.inverseImageEdgeEquiv identity ((identity.inverseImageEdgeEquiv identity).symm H)).h =
        CartesianMonoidalCategory.fst spaces.{0} (Δ[1] : SSet.{1}) := by
  intro H
  exact ⟨congrArg SSet.RelativeMorphism.Homotopy.h (Equiv.apply_symm_apply _ H),
    congrArg SSet.RelativeMorphism.Homotopy.h (Equiv.apply_symm_apply _ H)⟩

/-! ### 2. Slice ∞-topos `spaces_{/∅}`: strictness of `Fun^* ⊂ Fun^L` and `Fun_* ⊂ Fun^R` -/

private abbrev emptyObj : spaces.{0} _⦋0⦌ := spaces.ofKan presheaves.emptySpace.{0}

private abbrev sliceEmpty : SSet.{1} :=
  simplicialOvercategory (SSet.const emptyObj : (Δ[0] : SSet.{1}) ⟶ spaces.{0})

private abbrev sliceEmptyProj : sliceEmpty ⟶ spaces.{0} :=
  simplicialOvercategoryProjection (SSet.const emptyObj : (Δ[0] : SSet.{1}) ⟶ spaces.{0})

/-- Every vertex of `spaces_{/∅}` projects to a space admitting an edge to `∅` in `spaces`,
hence cannot be a final object of `spaces`. -/
private theorem not_isFinal_sliceEmptyProj_app (v : sliceEmpty _⦋0⦌) :
    ¬ IsFinal spaces.{0} (sliceEmptyProj.app (op ⦋0⦌) v) := by
  intro hfin
  let p := (simplicialOvercategoryVertexEquiv
    (SSet.const emptyObj : (Δ[0] : SSet.{1}) ⟶ spaces.{0}) v)
  let σ : (Δ[1] : SSet.{1}) ⟶ spaces.{0} := (simplicialJoinStdIso 0 0).inv ≫ p.val
  have hsrc : (spaces.{0}).δ 1 (SSet.yonedaEquiv σ) = sliceEmptyProj.app (op ⦋0⦌) v := by
    change (spaces.{0}).map (SimplexCategory.δ (1 : Fin 2)).op (SSet.yonedaEquiv σ) = _
    rw [SSet.yonedaEquiv_naturality]
    have hδ1 : SimplexCategory.δ (1 : Fin 2) = AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ := by
      apply SimplexCategory.Hom.ext
      ext i
      fin_cases i
      rfl
    have h0 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{1}) Δ[0] := by
      rw [Iso.comp_inv_eq]
      exact (congrArg SSet.stdSimplex.map hδ1).trans (simplicialJoinStdIso_inl 0 0).symm
    change SSet.yonedaEquiv ((stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv) ≫ p.val) = _
    rw [h0]
    have hproj : SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) Δ[0] ≫ p.val) =
        sliceEmptyProj.app (op ⦋0⦌) v := by
      have h := simplicialOvercategoryProjection_homEquiv
        (SSet.const emptyObj : (Δ[0] : SSet.{1}) ⟶ spaces.{0}) (SSet.yonedaEquiv.symm v)
      have h' := congrArg SSet.yonedaEquiv h
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h'
      exact h'.symm
    exact hproj
  have htgt : (spaces.{0}).δ 0 (SSet.yonedaEquiv σ) = emptyObj := by
    change (spaces.{0}).map (SimplexCategory.δ (0 : Fin 2)).op (SSet.yonedaEquiv σ) = _
    rw [SSet.yonedaEquiv_naturality]
    have hδ0 : SimplexCategory.δ (0 : Fin 2) = AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ := by
      apply SimplexCategory.Hom.ext
      ext i
      fin_cases i
      rfl
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{1}) Δ[0] := by
      rw [Iso.comp_inv_eq]
      exact (congrArg SSet.stdSimplex.map hδ0).trans (simplicialJoinStdIso_inr 0 0).symm
    change SSet.yonedaEquiv ((stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv) ≫ p.val) = _
    rw [h1, p.property, SSet.yonedaEquiv_const]
  let e : SSet.Edge (sliceEmptyProj.app (op ⦋0⦌) v) emptyObj :=
    SSet.Edge.mk (SSet.yonedaEquiv σ) hsrc htgt
  obtain ⟨x⟩ := presheaves.spaceNonempty_of_edge e (nonempty_vertex_of_isFinal_spaces hfin)
  exact x.elim

/-- The slice projection `π_! : spaces_{/∅} ⟶ spaces` is a left adjoint between ∞-topoi that is
NOT left exact. Consequently:
* `π_! ∈ Fun^L(spaces_{/∅}, spaces)` but `π_! ∉ Fun^*(spaces_{/∅}, spaces)`.
* Its right adjoint `π^* : spaces ⟶ spaces_{/∅}` satisfies `π^* ∈ Fun^R(spaces, spaces_{/∅})`
  and `π^* ∈ Fun^*(spaces, spaces_{/∅})`, yet `π^* ∉ Fun_*(spaces, spaces_{/∅})`.
* Meanwhile `π_* ∈ Fun_*(spaces_{/∅}, spaces)` and the canonical antiequivalence
  `Fun_*(spaces_{/∅}, spaces) ⟶ Fun^*(spaces, spaces_{/∅})ᵒᵖ` matches `π_*` strictly with `π^*`. -/
example :
    ∃ π : GeometricMorphism.{0, 1} sliceEmpty spaces.{0},
      -- Positive membership in `Fun_*` and `Fun^*`
      (functorSimplicialSetVertexEquiv sliceEmpty spaces.{0}).symm π.pushforward ∈
        (funGeometricMorphisms.{0, 1} sliceEmpty spaces.{0}).obj (op ⦋0⦌) ∧
      (functorSimplicialSetVertexEquiv spaces.{0} sliceEmpty).symm π.inverseImage ∈
        (funInverseImages.{0, 1} spaces.{0} sliceEmpty).obj (op ⦋0⦌) ∧
      -- Strictness of `Fun^* ⊂ Fun^L`: `π_!` is a left adjoint but not left exact
      (functorSimplicialSetVertexEquiv sliceEmpty spaces.{0}).symm sliceEmptyProj ∈
        (FunLeft sliceEmpty spaces.{0}).obj (op ⦋0⦌) ∧
      (functorSimplicialSetVertexEquiv sliceEmpty spaces.{0}).symm sliceEmptyProj ∉
        (funInverseImages.{0, 1} sliceEmpty spaces.{0}).obj (op ⦋0⦌) ∧
      -- Strictness of `Fun_* ⊂ Fun^R`: `π^*` is a right adjoint but not a geometric morphism
      (functorSimplicialSetVertexEquiv spaces.{0} sliceEmpty).symm π.inverseImage ∈
        (FunRight spaces.{0} sliceEmpty).obj (op ⦋0⦌) ∧
      (functorSimplicialSetVertexEquiv spaces.{0} sliceEmpty).symm π.inverseImage ∉
        (funGeometricMorphisms.{0, 1} spaces.{0} sliceEmpty).obj (op ⦋0⦌) ∧
      -- Canonical antiequivalence matching `π_*` strictly with `π^*`
      ∃ G : (funGeometricMorphisms.{0, 1} sliceEmpty spaces.{0} : SSet) ⟶
          (funInverseImages.{0, 1} spaces.{0} sliceEmpty : SSet).op,
        SSet.categoricalEquivalences G ∧
        G.app (op ⦋0⦌) π.pushforwardVertex = SSet.opObjEquiv.symm π.inverseImageVertex := by
  obtain ⟨π, hproj, _⟩ := spacesTopos.exists_geometricMorphism_slice emptyObj
  have hnotlex : ¬ IsLeftExact sliceEmptyProj := by
    intro hlex
    have hfinSlice : IsFinal sliceEmpty (π.inverseImage.app (op ⦋0⦌) (spaces.ofKan onePointSpace)) :=
      hproj.isFinal_map isFinal_onePointSpace
    exact not_isFinal_sliceEmptyProj_app _ (hlex.isFinal_image hfinSlice)
  refine ⟨π,
    (mem_funGeometricMorphisms_symm_iff _).2 ⟨π, rfl⟩,
    (mem_funInverseImages_symm_iff _).2 ⟨π, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_fullSubcategory_obj_zero]
    exact ⟨π.inverseImage, by
      change IsQuasicategoryLeftAdjoint
        (functorSimplicialSetVertexEquiv sliceEmpty spaces.{0}
          ((functorSimplicialSetVertexEquiv sliceEmpty spaces.{0}).symm sliceEmptyProj))
        π.inverseImage
      rwa [Equiv.apply_symm_apply]⟩
  · rw [mem_funInverseImages_symm_iff]
    rintro ⟨ψ, hψ⟩
    exact hnotlex (hψ ▸ ψ.leftExact)
  · rw [mem_fullSubcategory_obj_zero]
    exact ⟨sliceEmptyProj, by
      change IsQuasicategoryLeftAdjoint sliceEmptyProj
        (functorSimplicialSetVertexEquiv spaces.{0} sliceEmpty
          ((functorSimplicialSetVertexEquiv spaces.{0} sliceEmpty).symm π.inverseImage))
      rwa [Equiv.apply_symm_apply]⟩
  · rw [mem_funGeometricMorphisms_symm_iff]
    rintro ⟨ψ, hψ⟩
    exact hnotlex (ψ.leftExact.of_commonRightAdjoint (hψ ▸ ψ.adjunction) hproj)
  · obtain ⟨G, hG, hpt, _⟩ := exists_funGeometricMorphisms_antiequivalence_at π
    exact ⟨G, hG, hpt⟩

section

local instance : spaces.{0}.Quasicategory := spacesTopos.quasicategory_ambient
local instance : sliceEmpty.Quasicategory := quasicategory_simplicialOvercategory _

-- The actual slice comparison is canonical for independently supplied sections
-- of each of the two geometric-morphism projections.
example
    {s₁ s₂ : (funInverseImages.{0, 1} spaces.{0} sliceEmpty : SSet) ⟶
      (pairedGeometricMorphisms.{0, 1} sliceEmpty spaces.{0} : SSet)}
    {t₁ t₂ : (funGeometricMorphisms.{0, 1} sliceEmpty spaces.{0} : SSet).op ⟶
      (pairedGeometricMorphisms.{0, 1} sliceEmpty spaces.{0} : SSet)}
    (hs₁ : s₁ ≫ pairedGeometricMorphismsLeft.{0, 1} sliceEmpty spaces.{0} = 𝟙 _)
    (hs₂ : s₂ ≫ pairedGeometricMorphismsLeft.{0, 1} sliceEmpty spaces.{0} = 𝟙 _)
    (ht₁ : t₁ ≫ pairedGeometricMorphismsRight.{0, 1} sliceEmpty spaces.{0} = 𝟙 _)
    (ht₂ : t₂ ≫ pairedGeometricMorphismsRight.{0, 1} sliceEmpty spaces.{0} = 𝟙 _) :
    AreHomotopic (s₁ ≫ pairedGeometricMorphismsRight.{0, 1} sliceEmpty spaces.{0})
      (s₂ ≫ pairedGeometricMorphismsRight.{0, 1} sliceEmpty spaces.{0}) ∧
    AreHomotopic (t₁ ≫ pairedGeometricMorphismsLeft.{0, 1} sliceEmpty spaces.{0})
      (t₂ ≫ pairedGeometricMorphismsLeft.{0, 1} sliceEmpty spaces.{0}) := by
  exact ⟨areHomotopic_of_sections_pairedGeometricMorphismsLeft hs₁ hs₂,
    areHomotopic_of_sections_pairedGeometricMorphismsRight ht₁ ht₂⟩

end

/-! ### 3. Functors excluded from the geometric direct images -/

-- The constant functor `Δ[0] ⟶ spaces` picking out `∅` is not in `Fun_*(Δ[0], spaces)`,
-- and `toPoint : spaces ⟶ Δ[0]` is in `Fun^*(spaces, Δ[0])` but not in `Fun_*(spaces, Δ[0])`.
example :
    (functorSimplicialSetVertexEquiv (Δ[0] : SSet.{1}) spaces.{0}).symm (SSet.const emptyObj) ∉
      (funGeometricMorphisms.{0, 1} (Δ[0] : SSet.{1}) spaces.{0}).obj (op ⦋0⦌) ∧
    (functorSimplicialSetVertexEquiv spaces.{0} (Δ[0] : SSet.{1})).symm toPoint ∈
      (funInverseImages.{0, 1} spaces.{0} (Δ[0] : SSet.{1})).obj (op ⦋0⦌) ∧
    (functorSimplicialSetVertexEquiv spaces.{0} (Δ[0] : SSet.{1})).symm toPoint ∉
      (funGeometricMorphisms.{0, 1} spaces.{0} (Δ[0] : SSet.{1})).obj (op ⦋0⦌) := by
  refine ⟨?_, (mem_funInverseImages_symm_iff _).2 ⟨trivial, rfl⟩, ?_⟩
  · rw [mem_funGeometricMorphisms_symm_iff]
    rintro ⟨φ, hφ⟩
    have hf := φ.adjunction.isFinal_map (isFinal_point (SSet.yonedaEquiv (𝟙 _)))
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, hφ, SSet.yonedaEquiv_const] at hf
    obtain ⟨v⟩ := nonempty_vertex_of_isFinal_spaces hf
    exact v.elim
  · rw [mem_funGeometricMorphisms_symm_iff]
    rintro ⟨φ, hφ⟩
    have := quasicategory_stdSimplex.{1} 0
    let pt : (Δ[0] : SSet.{1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let x := φ.inverseImage.app (op ⦋0⦌) pt
    have hx : IsFinal spaces.{0} x := φ.leftExact.isFinal_image (isFinal_point pt)
    obtain ⟨adj⟩ := φ.adjunction.nonempty_adjunction
    have hy : pt = φ.pushforward.app (op ⦋0⦌) emptyObj :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    let a : HomotopyCategory.mk x ⟶ HomotopyCategory.mk emptyObj :=
      (adj.homEquiv (HomotopyCategory.mk pt) (HomotopyCategory.mk emptyObj)).symm
        (eqToHom (congrArg HomotopyCategory.mk hy))
    obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom a
    obtain ⟨v⟩ := presheaves.spaceNonempty_of_edge e (nonempty_vertex_of_isFinal_spaces hx)
    exact v.elim

end

end HigherToposTheoryExamples.GeometricMorphismCategories
