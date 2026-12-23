module

public import HigherToposTheory.Chapter4.EnrichedChunkHomotopyClasses

/-!
# Enlarging a chunk without changing its localized image

The actual inclusion of bifibrant objects is a Bergner weak equivalence
when the enlargement has the same essential image in the model localization.
-/

public section

open CategoryTheory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedChunkPathObject
open LeanFormalizations.Quasicategories.SimplicialComponents

universe s a h

namespace HigherToposTheory.StrictSimplicialDiagrams

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory

variable {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A]
  [ModelCategory A] {U V : ObjectProperty A}
  (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A)
  (hT : T.IsModelCompatible)

local notation "L" => (weakEquivalences A).Q

include R hT in
/-- Two bifibrant objects of a chunk which are isomorphic in the original
model localization are isomorphic in the component category of the chunk. -/
theorem nonempty_bifibrantComponentIso_of_localizedIso (K : SimplicialChunk V)
    (X Y : BifibrantChunk V) (e : (L).obj X.obj ≅ (L).obj Y.obj) : Nonempty (of X ≅ of Y) := by
  let : IsCofibrant X.obj := X.property.2.1
  let : IsFibrant Y.obj := Y.property.2.2
  obtain ⟨f, hf⟩ := map_surjective_of_isLocalization L X.obj Y.obj e.hom
  let : WeakEquivalence f := (weakEquivalence_iff_localization_isIso f).2 (hf ▸ inferInstance)
  let S : Span V :=
    ⟨⟨X.obj, X.property.1⟩, ⟨X.obj, X.property.1⟩, ⟨Y.obj, Y.property.1⟩, 𝟙 X.obj, f⟩
  let P := SimplicialChunk.pathProductFactorization T K
  let Z : Paths V :=
    ⟨P.replace.obj S, P.isPath_replace S X.property.2.1 X.property.2 Y.property.2
      (inferInstanceAs (WeakEquivalence (𝟙 X.obj))) inferInstance⟩
  let e₀ : (componentFunctor (leftEndpoint (U := V))).obj (of ((sectionFunctor P).obj X)) ≅
      (componentFunctor (leftEndpoint (U := V))).obj (of Z) := Iso.refl (of X)
  exact ⟨(componentFunctor rightEndpoint).mapIso ((leftComponentFullyFaithful T R hT).preimageIso e₀)⟩

include R hT in
/-- Enlarging a chunk with the same essential image in the model localization
gives a weak equivalence of the original bifibrant chunks on their small
presentations. -/
theorem smallBifibrantInclusion_bergnerWeakEquivalences
    [Small.{s} U.FullSubcategory] [Small.{s} V.FullSubcategory]
    (K : SimplicialChunk U) (K' : SimplicialChunk V) (h : U ≤ V)
    (hess : (V.ι ⋙ (L)).essImage = (U.ι ⋙ (L)).essImage) :
    JoyalBergner.bergnerWeakEquivalences
      (smallMap (fullInclusion (show bifibrantObjects U ≤ bifibrantObjects V from
        fun x hx ↦ ⟨h x hx.1, hx.2⟩))) := by
  let i := fullInclusion (show bifibrantObjects U ≤ bifibrantObjects V from
    fun x hx ↦ ⟨h x hx.1, hx.2⟩)
  change JoyalBergner.bergnerWeakEquivalences (smallMap i)
  refine ⟨?_, ⟨fun y ↦ ?_⟩⟩
  · intro x y
    change simplicialGeometricWeakEquivalences (𝟙 _ ≫ eqToHom _)
    exact simplicialGeometricWeakEquivalences.of_isIso _
  · let Y := originalObject (BifibrantChunk V) y
    have hy : (V.ι ⋙ (L)).essImage ((L).obj Y.obj) := ⟨⟨Y.obj, Y.property.1⟩, ⟨Iso.refl _⟩⟩
    rw [hess] at hy
    obtain ⟨X, ⟨e⟩⟩ := hy
    obtain ⟨Z, hz, hc, hf, ⟨e'⟩⟩ := K.exists_bifibrantRepresentative X.obj X.property
    let Z' : BifibrantChunk U := ⟨Z, hz, hc, hf⟩
    let x : smallModel (BifibrantChunk U) := equivShrink _ Z'
    refine ⟨of x, ⟨?_⟩⟩
    apply (original_fullyFaithful (BifibrantChunk V)).preimageIso
    let eZ := Classical.choice
      (nonempty_bifibrantComponentIso_of_localizedIso T R hT K' (i.obj Z') Y (e' ≪≫ e))
    have hx : originalObject (BifibrantChunk V) ((smallMap i).obj x) = i.obj Z' := by
      change (equivShrink (BifibrantChunk V)).symm
        (equivShrink _ (i.obj ((equivShrink (BifibrantChunk U)).symm (equivShrink _ Z')))) = _
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact eqToIso (congrArg of hx) ≪≫ eZ

end

end HigherToposTheory.StrictSimplicialDiagrams
