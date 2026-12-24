module

public import HigherToposTheory.Chapter6.ConstantConeShapes
public import HigherToposTheory.Chapter6.EtaleGeometricMorphisms
public import HigherToposTheory.Chapter6.GrothendieckTopologies
public import HigherToposTheory.Chapter6.OvercategoryMappingFibers
public import HigherToposTheory.Chapter6.UniversalArrows

import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.LeftAdjointSpaces
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter6.EtaleComposites
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import all HigherToposTheory.Chapter6.SliceProducts
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.SlicewiseEquivalences
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import all HigherToposTheory.Chapter6.UniversalArrows
import HigherToposTheory.Chapter7.GeometricMorphismHomotopyDimension
import LeanFormalizations.Quasicategories.CoherentSourceLeftAnodyne
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.KanHomotopyCategory
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import all LeanFormalizations.Quasicategories.RightMappingSpacePullbacks

/-!
# The direct image along an étale geometric morphism is given by sections

Let `U` be an object of an ∞-topos `X`. The slice `X_{/U}` is an ∞-topos, and there is a geometric
morphism `X_{/U} ⟶ X` whose inverse image is `Z ↦ (Z × U ⟶ U)`. Its direct image sends an object
`p : X' ⟶ U` of the slice to an object of `X` which represents the sections of `p`. This is
[HTT Remark 6.3.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=635). The proof uses only
the two adjunctions, so it applies to every ∞-category `C` with an object `U` such that the
projection `C_{/U} ⟶ C` has a right adjoint `g`, and `g` has a right adjoint `h`.

## Main statements

* `isUniversalArrowTo_projection_iff`: an arrow from the source of an object of `C_{/U}` to `Z` is
  universal if and only if it is the second projection of a product `U × Z`; so `g Z` is the
  projection of a product (`exists_isFinal_pair_of_rightAdjoint_projection`).
* `IsUniversalArrowTo.exists_equivalence_fiber`: if `s : g w ⟶ p` is universal, then `Map_C(Z, w)`
  is the homotopy fibre of `Map_C(g Z, X') ⟶ Map_C(g Z, U)` over the structure map of `g Z`.
* `IsUniversalArrowTo.exists_equivalence_sections`: for a final object `Z`, the space `Map_C(Z, w)`
  is the space of sections of `p`.
* `exists_universal_sections_of_adjoints`, `GeometricMorphism.exists_universal_sections`: the right
  adjoint of `g` gives the universal families of sections, and they are unique.
* `GeometricMorphism.isEtale_of_categoricalEquivalences`: equivalences are étale. With
  `GeometricMorphism.isEtale_comp_iff`, this shows that the étale geometric morphisms contain the
  equivalences and are stable under composition. The remark describes them as a subcategory of the
  ∞-category of ∞-topoi, which is not treated here.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (KanHomotopyCategory HasSimplicialHomotopyInverse IsFinal
  leftJoinExtensionsProjection toKanHomotopyCategory rightMappingSpaceVertexEquiv
  isIso_toKanHomotopyCategory_map_iff_of_kan)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.SliceClassification (homEdge)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}}

local notation "Map" => LeanFormalizations.Quasicategories.rightMappingSpace

/-! ### Fibres over equivalent objects -/

/-- The fibres of a right fibration over equivalent objects are homotopy equivalent. -/
private theorem exists_fiber_equivalence {E B : SSet.{u}} [B.Quasicategory] {q : E ⟶ B}
    (hq : LeanFormalizations.Quasicategories.rightFibrations q) {x y : B _⦋0⦌}
    (i : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    ∃ φ : pullback q (SSet.const x : (Δ[0] : SSet.{u}) ⟶ B) ⟶
        pullback q (SSet.const y : (Δ[0] : SSet.{u}) ⟶ B), HasSimplicialHomotopyInverse φ := by
  obtain ⟨a, hx, hy⟩ :=
    LeanFormalizations.Quasicategories.exists_coherentIso_of_isomorphic_vertices i
  have hJ : coherentIso.{u}.KanComplex := (SSet.modelCategoryQuillen.fibration_iff _).2
    (fun _ _ j hj ↦ coherentIso.rlp_terminal_from j
      (SSet.modelCategoryQuillen.J_le_monomorphisms _ hj))
  let p := pullback.snd q a
  have hp : Fibration p := fibration_of_isRightFibration_of_kanComplex _
    ((isRightFibration_iff_rightFibrations _).2 (MorphismProperty.pullback_snd _ _ hq))
  let e : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  have h₁ : (stdSimplex.δ (1 : Fin 2) ≫ e) ≫ a = SSet.const x := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq, SSet.yonedaEquiv_symm_zero,
      SSet.const_comp, hx]
  have h₀ : (stdSimplex.δ (0 : Fin 2) ≫ e) ≫ a = SSet.const y := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.tgt_eq, SSet.yonedaEquiv_symm_zero,
      SSet.const_comp, hy]
  have hl : LeanFormalizations.Quasicategories.leftFibrations p := by
    rintro _ _ _ ⟨j, -⟩
    exact (SSet.modelCategoryQuillen.fibration_iff p).1 hp _
      (SSet.modelCategoryQuillen.horn_ι_mem_J _ _)
  obtain ⟨s, -, hs⟩ := (KanHomotopyCategory.fibration_iff_isIso_edgeTransportClass
    p hl).1 hp e
  have hs' := (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
    _).1 hs
  have iso {b : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}} {c : (Δ[0] : SSet.{u}) ⟶ B} (h : b ≫ a = c) :
      Nonempty (pullback p b ≅ pullback q c) := by
    subst h
    exact ⟨((IsPullback.of_hasPullback p b).paste_horiz
      (IsPullback.of_hasPullback q a)).isoPullback⟩
  obtain ⟨i₁⟩ := iso h₁
  obtain ⟨i₀⟩ := iso h₀
  have hK (z : B _⦋0⦌) : (pullback q (SSet.const z : (Δ[0] : SSet.{u}) ⟶ B)).KanComplex :=
    (rightFibrationFiberToKan q hq z).isKan
  have := hK x
  have := hK y
  have : (pullback p (stdSimplex.δ (1 : Fin 2) ≫ e)).KanComplex :=
    (KanHomotopyCategory.vertexFiber p hl _).isKan
  have : (pullback p (stdSimplex.δ (0 : Fin 2) ≫ e)).KanComplex :=
    (KanHomotopyCategory.vertexFiber p hl _).isKan
  exact ⟨i₁.inv ≫ (s ≫ _) ≫ i₀.hom,
    LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_iso_square _ _ i₁.hom i₀.hom
      (Iso.hom_inv_id_assoc _ _).symm hs'⟩

/-! ### The right adjoint of the projection of a slice is given by products -/

section Products

variable [C.Quasicategory] {U Z : C _⦋0⦌}

/-- The functor `C_{/(U, Z)} ⟶ C_{/U}` from the slice over a pair of objects, which forgets the
arrow to `Z`. -/
@[expose] def overcategoryPairLeft (U Z : C _⦋0⦌) :
    simplicialOvercategory (coprod.desc (SSet.const U) (SSet.const Z) : twoPoints.{u} ⟶ C) ⟶
      simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u}) ⟶ C) :=
  simplicialOvercategoryRestrict (p := coprod.desc (SSet.const U) (SSet.const Z))
    (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints) (coprod.inl_desc _ _)

/-- The functor `C_{/(U, Z)} ⟶ C_{/Z}` from the slice over a pair of objects, which forgets the
arrow to `U`. -/
@[expose] def overcategoryPairRight (U Z : C _⦋0⦌) :
    simplicialOvercategory (coprod.desc (SSet.const U) (SSet.const Z) : twoPoints.{u} ⟶ C) ⟶
      simplicialOvercategory (SSet.const Z : (Δ[0] : SSet.{u}) ⟶ C) :=
  simplicialOvercategoryRestrict (p := coprod.desc (SSet.const U) (SSet.const Z))
    (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints) (coprod.inr_desc _ _)

/-- **Products as universal arrows.** Let `v` be an object of the slice over `U`, given by an arrow
`y ⟶ U`, and let `s : y ⟶ Z`. Then `s` is a universal arrow from the projection `C_{/U} ⟶ C` to `Z`
if and only if the two arrows `y ⟶ U` and `y ⟶ Z` form a limit cone, that is, `y = U × Z`. -/
theorem isUniversalArrowTo_projection_iff
    (v : (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (s : Edge ((simplicialOvercategoryProjection (SSet.const U)).app (op ⦋0⦌) v) Z) :
    IsUniversalArrowTo (simplicialOvercategoryProjection (SSet.const U)) s ↔
      ∃ c : (simplicialOvercategory
          (coprod.desc (SSet.const U) (SSet.const Z) : twoPoints.{u} ⟶ C)) _⦋0⦌, IsFinal _ c ∧
        (overcategoryPairLeft U Z).app (op ⦋0⦌) c = v ∧
        (overcategoryPairRight U Z).app (op ⦋0⦌) c =
          overcategoryVertex s := by
  have : (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let i := simplicialOvercategoryIsoShared (SSet.const Z : (Δ[0] : SSet.{u}) ⟶ C)
  let r₁ := overcategoryPairLeft U Z
  let r₂ := overcategoryPairRight U Z
  have pb : IsPullback (r₂ ≫ i.hom) r₁ (leftJoinExtensionsProjection (SSet.const Z))
      (simplicialOvercategoryProjection (SSet.const U)) := by
    refine (isPullback_restrict_pair U Z).flip.of_iso (Iso.refl _) i (Iso.refl _) (Iso.refl _)
      (by simp [r₂, overcategoryPairRight]) (by simp [r₁, overcategoryPairLeft]) ?_ (by simp)
    simpa using (simplicialOvercategoryIsoShared_projection _).symm
  let j : simplicialOvercategory (coprod.desc (SSet.const U) (SSet.const Z) : twoPoints.{u} ⟶ C) ≅
    arrowsInto (simplicialOvercategoryProjection (SSet.const U)) Z := pb.isoPullback
  have hj₁ (c) : (pullback.fst (leftJoinExtensionsProjection (SSet.const Z))
      (simplicialOvercategoryProjection (SSet.const U))).app (op ⦋0⦌) (j.hom.app (op ⦋0⦌) c) =
      i.hom.app (op ⦋0⦌) (r₂.app (op ⦋0⦌) c) :=
    ConcreteCategory.congr_hom (congr_app pb.isoPullback_hom_fst (op ⦋0⦌)) c
  have hj₂ (c) : (pullback.snd (leftJoinExtensionsProjection (SSet.const Z))
      (simplicialOvercategoryProjection (SSet.const U))).app (op ⦋0⦌) (j.hom.app (op ⦋0⦌) c) =
      r₁.app (op ⦋0⦌) c :=
    ConcreteCategory.congr_hom (congr_app pb.isoPullback_hom_snd (op ⦋0⦌)) c
  have hi (a) : i.inv.app (op ⦋0⦌) (i.hom.app (op ⦋0⦌) a) = a :=
    ConcreteCategory.congr_hom (congr_app i.hom_inv_id (op ⦋0⦌)) a
  rw [isUniversalArrowTo_iff_isFinal]
  constructor
  · intro h
    have hc : j.hom.app (op ⦋0⦌) (j.inv.app (op ⦋0⦌) (arrowsIntoVertex _ s)) =
        arrowsIntoVertex _ s :=
      ConcreteCategory.congr_hom (congr_app j.inv_hom_id (op ⦋0⦌)) _
    refine ⟨_, h.map_iso j.symm, ?_, ?_⟩
    · refine (hj₂ _).symm.trans ((congrArg _ hc).trans ?_)
      exact arrowsIntoVertex_projection _ s
    · refine (hi _).symm.trans (congrArg _ ((hj₁ _).symm.trans ((congrArg _ hc).trans ?_)))
      exact arrowsIntoVertex_fst _ s
  · rintro ⟨c, hc, h₁, h₂⟩
    have h := hc.map_iso j
    convert h using 1
    apply pullback_simplex_ext
    · refine (arrowsIntoVertex_fst _ s).trans ((hj₁ c).trans ?_).symm
      exact (congrArg _ h₂).trans (sharedVertex_eq s)
    · exact (arrowsIntoVertex_projection _ s).trans ((hj₂ c).trans h₁).symm

/-- Let `g` be right adjoint to the projection `C_{/U} ⟶ C`. Then `g Z` is the projection
`U × Z ⟶ U`: there is a natural transformation `ε` whose component at `Z`, together with the
structure map of `g Z`, is a limit cone over the two objects `U` and `Z`. -/
theorem exists_isFinal_pair_of_rightAdjoint_projection
    {g : C ⟶ simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u}) ⟶ C)}
    (hg : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) g) :
    ∃ ε : SSet.Homotopy (g ≫ simplicialOvercategoryProjection (SSet.const U)) (𝟙 C),
      ∀ Z : C _⦋0⦌, ∃ c : (simplicialOvercategory
          (coprod.desc (SSet.const U) (SSet.const Z) : twoPoints.{u} ⟶ C)) _⦋0⦌, IsFinal _ c ∧
        (overcategoryPairLeft U Z).app (op ⦋0⦌) c =
          g.app (op ⦋0⦌) Z ∧
        (overcategoryPairRight U Z).app (op ⦋0⦌) c =
          overcategoryVertex (homEdge ε Z) := by
  have : (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨ε, hε⟩ := hg.exists_isUniversalArrowTo
  exact ⟨ε, fun Z ↦ (isUniversalArrowTo_projection_iff _ _).1 (hε Z)⟩

end Products

/-! ### Spaces of sections -/

section Sections

variable [C.Quasicategory] {U X' w : C _⦋0⦌}
  {g : C ⟶ simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u}) ⟶ C)} {p : Edge X' U}
  {s : Edge (g.app (op ⦋0⦌) w) (overcategoryVertex p)}

private theorem hasSimplicialHomotopyInverse_comp {A B D : SSet.{u}}
    [A.KanComplex] [B.KanComplex] [D.KanComplex] {f : A ⟶ B} {k : B ⟶ D}
    (hf : HasSimplicialHomotopyInverse f) (hk : HasSimplicialHomotopyInverse k) :
    HasSimplicialHomotopyInverse (f ≫ k) := by
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan f).2 hf
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan k).2 hk
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 (by rw [Functor.map_comp]; infer_instance)

private theorem kanComplex_fiber {A B : SSet.{u}} [B.KanComplex] {f : A ⟶ B}
    (R : KanFibrationReplacement f) (b : B _⦋0⦌) :
    (pullback R.p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)).KanComplex := by
  have := LeanFormalizations.Quasicategories.kanFibration_pullback_snd R.p
    (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)
  have := LeanFormalizations.Quasicategories.kanComplex_standardPoint.{u}
  exact isFibrant_of_fibration (pullback.snd R.p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B))

/-- Let `g : C ⟶ C_{/U}` be a functor, for example `Z ↦ (Z × U ⟶ U)`, let `p : X' ⟶ U`, and let
`s : g w ⟶ p` be a universal arrow. Then `Map_C(Z, w)` is the homotopy fibre of the map
`Map_C(g Z, X') ⟶ Map_C(g Z, U)`, given by composition with `p`, over the structure map
`g Z ⟶ U`: it is equivalent to the strict fibre of every replacement `R` of this map by a Kan
fibration. In the homotopy category of spaces the inclusion of the fibre becomes the comparison map
`f ↦ s ∘ g f` of `s`, followed by the projection of the slice. -/
theorem IsUniversalArrowTo.exists_equivalence_fiber
    [(simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory]
    (hs : IsUniversalArrowTo g s) (Z : C _⦋0⦌)
    (R : KanFibrationReplacement (edgePostcompose
      ((simplicialOvercategoryProjection (SSet.const U)).app (op ⦋0⦌) (g.app (op ⦋0⦌) Z)) p)) :
    ∃ φ : Map Z w ⟶ pullback R.p (SSet.const ((rightMappingSpaceVertexEquiv _ _).symm
        (overVertexEdgeStruct U (g.app (op ⦋0⦌) Z))) : (Δ[0] : SSet.{u}) ⟶ _),
      HasSimplicialHomotopyInverse φ ∧
      toKanHomotopyCategory.map φ ≫ toKanHomotopyCategory.map (pullback.fst _ _) =
        toKanHomotopyCategory.map (universalArrowComparison g s Z) ≫
          toKanHomotopyCategory.map (sliceMappingSpaceProjection (g.app (op ⦋0⦌) Z) p rfl) ≫
            toKanHomotopyCategory.map R.i := by
  obtain ⟨φ, hφ, h⟩ := exists_sliceMappingSpace_equivalence_fiber
    (overcategoryVertex_overVertexEdgeStruct U (g.app (op ⦋0⦌) Z)) p R
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex Z w
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex (g.app (op ⦋0⦌) Z)
    (overcategoryVertex p)
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    ((simplicialOvercategoryProjection (SSet.const U)).app (op ⦋0⦌) (g.app (op ⦋0⦌) Z)) U
  have := kanComplex_fiber R ((rightMappingSpaceVertexEquiv _ _).symm
    (overVertexEdgeStruct U (g.app (op ⦋0⦌) Z)))
  exact ⟨universalArrowComparison g s Z ≫ φ, hasSimplicialHomotopyInverse_comp (hs Z) hφ, by
    rw [Functor.map_comp, Category.assoc, h]⟩

/-- **Global sections.** Let `s : g w ⟶ p` be a universal arrow to `p : X' ⟶ U`, and let `Z` be an
object such that `g Z` is final in the slice over `U`; for `g = (- × U)` this holds if `Z` is final.
Then `Map_C(Z, w)` is the space of sections of `p`, that is, the homotopy fibre of
`Map_C(U, X') ⟶ Map_C(U, U)` over the identity of `U`. -/
theorem IsUniversalArrowTo.exists_equivalence_sections
    [(simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory]
    (hs : IsUniversalArrowTo g s) {Z : C _⦋0⦌} (hZ : IsFinal _ (g.app (op ⦋0⦌) Z))
    (R : KanFibrationReplacement (edgePostcompose U p)) :
    ∃ φ : Map Z w ⟶ pullback R.p (SSet.const ((rightMappingSpaceVertexEquiv U U).symm
        (Edge.id U)) : (Δ[0] : SSet.{u}) ⟶ Map U U), HasSimplicialHomotopyInverse φ := by
  obtain ⟨φ, hφ, -⟩ := exists_sliceMappingSpace_equivalence_fiber
    (k := Edge.id U) rfl p R
  obtain ⟨t⟩ := nonempty_isTerminal_of_isFinal hZ
  obtain ⟨t'⟩ := nonempty_isTerminal_of_isFinal (isFinal_overcategoryVertex_id U)
  obtain ⟨ψ, hψ⟩ := exists_fiber_equivalence
    (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsProjection
      (SSet.const (overcategoryVertex p) : (Δ[0] : SSet.{u}) ⟶ _)) (t.uniqueUpToIso t')
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex Z w
  have h₁ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex (g.app (op ⦋0⦌) Z)
    (overcategoryVertex p)
  have h₂ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (overcategoryVertex (Edge.id U)) (overcategoryVertex p)
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex U U
  have := kanComplex_fiber R ((rightMappingSpaceVertexEquiv U U).symm (Edge.id U))
  let ψ' : Map (g.app (op ⦋0⦌) Z) (overcategoryVertex p) ⟶
    Map (overcategoryVertex (Edge.id U)) (overcategoryVertex p) := ψ
  exact ⟨universalArrowComparison g s Z ≫ ψ' ≫ φ, hasSimplicialHomotopyInverse_comp (hs Z)
    (hasSimplicialHomotopyInverse_comp (f := ψ') hψ hφ)⟩

/-- **Objects of sections.** Let `U` be an object of an ∞-category `C` such that the projection
`C_{/U} ⟶ C` has a right adjoint `g`, that is, `g Z = (Z × U ⟶ U)`, and suppose that `g` has a right
adjoint `h`. Then `h` sends `p : X' ⟶ U` to the object of sections of `p`: there is a natural
transformation `ε : g h ⟶ id` such that for every `p`

* the component `g (h p) ⟶ p` is a universal family of sections, that is, composition with it is
  an equivalence `Map_C(Z, h p) ⟶ Map_{C/U}(g Z, p)` for every `Z`;
* an object `w` with an arrow `s : g w ⟶ p` is a universal family of sections if and only if `s`
  is the composite of `g a` and the component of `ε`, for an equivalence `a : w ⟶ h p`;
* `Map_C(Z, h p)` is the homotopy fibre of `Map_C(Z × U, X') ⟶ Map_C(Z × U, U)` over the
  projection, where `Z × U` is the source of `g Z`;
* if `Z` is final, then `Map_C(Z, h p)` is the homotopy fibre of `Map_C(U, X') ⟶ Map_C(U, U)` over
  the identity, that is, the space of sections of `p`.

For the identification of the source of `g Z` with the product, see
`exists_isFinal_pair_of_rightAdjoint_projection`. The equivalences in the first item are natural in
`Z` by `IsUniversalArrowTo.exists_trivialKanFibrations_span`. -/
theorem exists_universal_sections_of_adjoints
    {h : simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u}) ⟶ C) ⟶ C}
    [(simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory]
    (hg : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) g)
    (hgh : IsQuasicategoryLeftAdjoint g h) :
    ∃ ε : SSet.Homotopy (h ≫ g) (𝟙 _),
      ∀ {X' : C _⦋0⦌} (p : Edge X' U),
        IsUniversalArrowTo (w := h.app (op ⦋0⦌) (overcategoryVertex p)) g
          (homEdge ε (overcategoryVertex p)) ∧
        (∀ {w : C _⦋0⦌} (s : Edge (g.app (op ⦋0⦌) w) (overcategoryVertex p)),
          IsUniversalArrowTo g s ↔
            ∃ a : Edge w (h.app (op ⦋0⦌) (overcategoryVertex p)), IsIso (homMk a) ∧
              homMk (a.map g) ≫ homMk (homEdge ε (overcategoryVertex p)) = homMk s) ∧
        (∀ (Z : C _⦋0⦌) (R : KanFibrationReplacement (edgePostcompose
            ((simplicialOvercategoryProjection (SSet.const U)).app (op ⦋0⦌)
              (g.app (op ⦋0⦌) Z)) p)),
          ∃ φ : Map Z (h.app (op ⦋0⦌) (overcategoryVertex p)) ⟶
              pullback R.p (SSet.const ((rightMappingSpaceVertexEquiv _ _).symm
                (overVertexEdgeStruct U (g.app (op ⦋0⦌) Z))) :
                  (Δ[0] : SSet.{u}) ⟶ _),
            HasSimplicialHomotopyInverse φ) ∧
        ∀ (Z : C _⦋0⦌), IsFinal C Z → ∀ R : KanFibrationReplacement (edgePostcompose U p),
          ∃ φ : Map Z (h.app (op ⦋0⦌) (overcategoryVertex p)) ⟶
              pullback R.p (SSet.const ((rightMappingSpaceVertexEquiv U U).symm (Edge.id U)) :
                (Δ[0] : SSet.{u}) ⟶ Map U U),
            HasSimplicialHomotopyInverse φ := by
  obtain ⟨ε, hε⟩ := hgh.exists_isUniversalArrowTo
  refine ⟨ε, fun {X'} p ↦ ⟨hε _, fun s ↦ (hε _).iff_exists_isIso s, fun Z R ↦ ?_,
    fun Z hZ R ↦ (hε _).exists_equivalence_sections (hg.isFinal_map hZ) R⟩⟩
  obtain ⟨φ, hφ, -⟩ := (hε (overcategoryVertex p)).exists_equivalence_fiber Z R
  exact ⟨φ, hφ⟩

end Sections

/-! ### The direct image of an étale geometric morphism -/

section Topoi

variable {X Y : SSet.{u + 1}}

/-- **[HTT Remark 6.3.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=635).** Let `X` be an
∞-topos, `U` an object of `X`, and `π` the étale geometric morphism from `X_{/U}` to `X`, so that
the inverse image `π^*` is right adjoint to the projection `X_{/U} ⟶ X`; it exists by
`IsInfinityTopos.exists_geometricMorphism_slice`. Then the direct image `π_*` sends `p : X' ⟶ U` to
the object of sections of `p`: the four statements of `exists_universal_sections_of_adjoints` hold
for `g = π^*` and `h = π_*`. In particular `Map_X(Z, π_* p)` is the space of maps `Z × U ⟶ X'` over
`U`, and the global sections of `π_* p` are the sections of `p`. -/
theorem GeometricMorphism.exists_universal_sections [X.Quasicategory] {U : X _⦋0⦌}
    (π : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    [(simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory]
    (hπ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) π.inverseImage) :
    ∃ ε : SSet.Homotopy (π.pushforward ≫ π.inverseImage) (𝟙 _),
      ∀ {X' : X _⦋0⦌} (p : Edge X' U),
        IsUniversalArrowTo (w := π.pushforward.app (op ⦋0⦌) (overcategoryVertex p)) π.inverseImage
          (homEdge ε (overcategoryVertex p)) ∧
        (∀ {w : X _⦋0⦌} (s : Edge (π.inverseImage.app (op ⦋0⦌) w) (overcategoryVertex p)),
          IsUniversalArrowTo π.inverseImage s ↔
            ∃ a : Edge w (π.pushforward.app (op ⦋0⦌) (overcategoryVertex p)), IsIso (homMk a) ∧
              homMk (a.map π.inverseImage) ≫ homMk (homEdge ε (overcategoryVertex p)) = homMk s) ∧
        (∀ (Z : X _⦋0⦌) (R : KanFibrationReplacement (edgePostcompose
            ((simplicialOvercategoryProjection (SSet.const U)).app (op ⦋0⦌)
              (π.inverseImage.app (op ⦋0⦌) Z)) p)),
          ∃ φ : Map Z (π.pushforward.app (op ⦋0⦌) (overcategoryVertex p)) ⟶
              pullback R.p (SSet.const ((rightMappingSpaceVertexEquiv _ _).symm
                (overVertexEdgeStruct U (π.inverseImage.app (op ⦋0⦌) Z))) :
                  (Δ[0] : SSet.{u + 1}) ⟶ _),
            HasSimplicialHomotopyInverse φ) ∧
        ∀ (Z : X _⦋0⦌), IsFinal X Z → ∀ R : KanFibrationReplacement (edgePostcompose U p),
          ∃ φ : Map Z (π.pushforward.app (op ⦋0⦌) (overcategoryVertex p)) ⟶
              pullback R.p (SSet.const ((rightMappingSpaceVertexEquiv U U).symm (Edge.id U)) :
                (Δ[0] : SSet.{u + 1}) ⟶ Map U U),
            HasSimplicialHomotopyInverse φ :=
  exists_universal_sections_of_adjoints hπ π.adjunction

/-- **HTT Remark 6.3.5.2, second part.** A geometric morphism whose direct image is an
equivalence of ∞-categories is étale. Composites of étale geometric morphisms are étale by
`GeometricMorphism.isEtale_comp_iff`. -/
theorem GeometricMorphism.isEtale_of_categoricalEquivalences
    (π : GeometricMorphism.{u, u + 1} X Y) (hπ : categoricalEquivalences π.pushforward) :
    π.IsEtale := by
  have := π.sourceTopos.quasicategory_ambient
  have := π.targetTopos.quasicategory_ambient
  obtain ⟨t, ht⟩ := π.sourceTopos.connectivityAmbient.exists_isFinal
  obtain ⟨e, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse π.pushforward).1 hπ
  have h₁ := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁
  have h₂ := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂
  exact ((IsSlicewiseEquivalence.of_categoricalEquivalences hπ).isEtaleInverseImage
    (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₁ h₂) ht).of_areHomotopic
      ((isQuasicategoryLeftAdjoint_of_areHomotopic_id h₂ h₁).areHomotopic_of_commonRightAdjoint
        π.adjunction)

end Topoi

end

end HigherToposTheory
