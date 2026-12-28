module

public import HigherToposTheory.Chapter7.HypercoverZeroTensorColimit
public import HigherToposTheory.Chapter7.LocalHornLifting
public import HigherToposTheory.Chapter7.VerdierRelativeLifting
import HigherToposTheory.Chapter6.LocalModelStructure.DiagonalFibration
import HigherToposTheory.Chapter1.SimplicialModelMappingComponents
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter7.VerdierLocalHornRefinement
import all HigherToposTheory.Chapter7.HypercoverZeroTensor
import all HigherToposTheory.Chapter7.HypercoverZeroTensorColimit
import all HigherToposTheory.Chapter7.CoveringNerveSheafCriterion
import all HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment
import Mathlib.CategoryTheory.Limits.Types.Colimits
import LeanFormalizations.Quasicategories.FinalObjects
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion

/-!
# Bijectivity of the original unpointed zero-tensor comparison

The empty boundary gives preimages, and the two labelled ends of the interval
give equality after refinement. Both stage arguments use strict local boundary
lifts for the actual mapping-path target projection. The interval argument
takes a cylinder as input. The chosen model-fibrant replacement yields that
cylinder from equality of components, as in
[DHI Theorem 8.6(b)](https://doi.org/10.1017/S0305004103007175) at the point.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HypercoverZeroTensor

open LocalModelStructure HypercoverFiniteRefinement HypercoverIndex VerdierRelativeLifting StrictLocalLifting

universe u

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {A : ObjectClass J X} {P F G : Cᵒᵖ ⥤ SSet.{u}}

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory
set_option backward.isDefEq.respectTransparency false

private abbrev family (P F : Cᵒᵖ ⥤ SSet.{u}) (L : SSet.{u}) :=
  simplicialPresheafMappingHomEquiv P F L

private theorem family_point (f : presheafTensor P Δ[0] ⟶ F) :
    family P F Δ[0] ((SSet.yonedaEquiv (X := simplicialPresheafMappingSpace P F) (n := ⦋0⦌)).symm f) = f := by
  apply (family P F Δ[0]).symm.injective
  rw [Equiv.symm_apply_apply]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change _ = presheafTensorMapRight P
    (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) ≫ f
  rw [Equiv.symm_apply_apply]
  change f = ((diagramTensorBifunctor Cᵒᵖ).obj P).map (𝟙 _) ≫ f
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

private theorem class_vertex (a : presheafTensor P Δ[0] ⟶ F) :
    zeroCotensorClassesEquiv P F (π₀.mk (X := simplicialPresheafMappingSpace P F) a) =
      zeroTensorClass a := by
  let i := tensorZeroIsoApp P
  have ha : presheafTensorFst P Δ[0] ≫ (i.inv ≫ a) = a := i.hom_inv_id_assoc a
  have hv : simplicialPresheafMappingVertexEquiv P F (i.inv ≫ a) = a :=
    (simplicialPresheafMappingVertexEquiv_apply P F _).trans ha
  conv_lhs => rw [← hv]
  rw [zeroCotensorClassesEquiv_mk, ha]

private theorem class_eq_of_cylinder {f g : presheafTensor P Δ[0] ⟶ F}
    (H : presheafTensor P Δ[1] ⟶ F)
    (h₀ : presheafTensorMapRight P (stdSimplex.δ (1 : Fin 2)) ≫ H = f)
    (h₁ : presheafTensorMapRight P (stdSimplex.δ (0 : Fin 2)) ≫ H = g) :
    zeroTensorClass f = zeroTensorClass g := by
  have hc : π₀.mk (X := simplicialPresheafMappingSpace P F) f = π₀.mk g := by
    let e := (family P F Δ[1]).symm H
    have face (i : Fin 2) (a : presheafTensor P Δ[0] ⟶ F)
        (ha : presheafTensorMapRight P (stdSimplex.δ i) ≫ H = a) :
        stdSimplex.δ i ≫ e = (SSet.yonedaEquiv (X := simplicialPresheafMappingSpace P F) (n := ⦋0⦌)).symm a := by
      apply (family P F Δ[0]).injective
      rw [simplicialPresheafMappingHomEquiv_parameter, Equiv.apply_symm_apply, family_point, ha]
    exact π₀.sound <| Edge.mk (SSet.yonedaEquiv e)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, face 1 f h₀, Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, face 0 g h₁, Equiv.apply_symm_apply])
  rw [← class_vertex f, ← class_vertex g, hc]

private theorem replacement_pointwiseKan
    (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMcof : let := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : let := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
    (hG : let := M; IsFibrant G) (T : Cᵒᵖ) : (G.obj T).KanComplex := by
  let : IsLocallyPresentable.{u} SSet.{u} := KanModelStructure.combinatorial.1
  let : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := KanModelStructure.combinatorial.2.1
  have hI : SSet.modelCategoryQuillen.I.rlp = trivialFibrations SSet.{u} := by
    rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
  obtain ⟨I, _, _, _, _, hIcof, hIw, _, _, _, _⟩ :=
    exists_injectiveDiagramModelCategory Cᵒᵖ SSet.{u} SSet.modelCategoryQuillen.I
      SSet.modelCategoryQuillen.J hI SSet.modelCategoryQuillen.fibrations_eq.symm
  have hCof : let := M; IsCofibrant G :=
    let := M; isCofibrant_of_injectiveCofibrations Cᵒᵖ hMcof G
  exact pointwise_kanComplex_of_bifibrantFor I hIcof hIw
    (bifibrantFor_injective_of_local J M I hMcof hMw hIcof hIw ⟨hCof, hG⟩) T

/-- The empty-boundary probe gives a preimage on a bounded split refinement
using strict local lifts for the actual mapping-path target. -/
theorem exists_bounded_zeroTensor_preimage_of_strictPathTarget (a : Index A) (η : F ⟶ G)
    (hη : StrictLocalAcyclic J (pathTarget η))
    (g : presheafTensor a.obj.left Δ[0] ⟶ G) :
    ∃ (j : BoundedSplitHypercover.Index J X) (r : decode A j ⟶ a)
      (f : presheafTensor (decode A j).obj.left Δ[0] ⟶ F),
      zeroTensorClass (f ≫ η) =
        zeroTensorClass (presheafTensorMapLeft r.hom.left Δ[0] ≫ g) := by
  let B : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
  let hB : IsInitial B := Subcomplex.isInitialBot
  let i := hB.to (Δ[0] : SSet.{u})
  let : Mono i := by
    have hi : i = (hB.uniqueUpToIso initialIsInitial).hom ≫ initial.to _ := hB.hom_ext _ _
    rw [hi]
    infer_instance
  let T := diagramSimplicialTensorCotensor Cᵒᵖ
  let hInit : IsInitial (presheafTensor a.obj.left B) :=
    hB.isInitialObj (T.tensor.obj a.obj.left)
  obtain ⟨W, q, r, f, H, hq, hr, _, h₀, h₁, _⟩ :=
    exists_split_refinement_relativeLift_of_strictPathTarget J a.obj.hom
      (A.isHypercover _ a.property).1 η hη i (hInit.to F) g (hInit.hom_ext _ _)
  let w := ofAugmentation A q (A.ofSplit _ hq)
  let r' : w ⟶ a := ObjectProperty.homMk (Over.homMk r hr)
  let ins : (Δ[1] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1] :=
    lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  let B := (diagramTensorBifunctor Cᵒᵖ).obj W
  let E := B.map (ins ≫ prism i) ≫ H
  have end₀ : stdSimplex.δ (1 : Fin 2) ≫ ins = SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp [ins, stdSimplex.δ_one_eq_const]
  have end₁ : stdSimplex.δ (0 : Fin 2) ≫ ins = SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp [ins, stdSimplex.δ_zero_eq_const]
  have he : zeroTensorClass (f ≫ η) = zeroTensorClass (presheafTensorMapLeft r Δ[0] ≫ g) := by
    apply class_eq_of_cylinder E
    · change B.map (stdSimplex.δ (1 : Fin 2)) ≫ B.map (ins ≫ prism i) ≫ H = _
      rw [← Category.assoc, ← B.map_comp, ← Category.assoc, end₀]
      exact h₀
    · change B.map (stdSimplex.δ (0 : Fin 2)) ≫ B.map (ins ≫ prism i) ≫ H = _
      rw [← Category.assoc, ← B.map_comp, ← Category.assoc, end₁]
      exact h₁
  obtain ⟨j, ⟨s⟩⟩ := exists_bounded_refinement w
  refine ⟨j, s ≫ r', presheafTensorMapLeft s.hom.left Δ[0] ≫ f, ?_⟩
  have hs := congrArg (restrict s.hom.left G) he
  rw [restrict_zeroTensorClass, restrict_zeroTensorClass] at hs
  let t : (decode A j).obj.left ⟶ W := s.hom.left
  let D := (diagramTensorBifunctor Cᵒᵖ).flip.obj (Δ[0] : SSet.{u})
  change zeroTensorClass (D.map t ≫ f ≫ η) = zeroTensorClass (D.map t ≫ D.map r ≫ g) at hs
  change zeroTensorClass ((D.map t ≫ f) ≫ η) = zeroTensorClass (D.map (t ≫ r) ≫ g)
  rw [Category.assoc, D.map_comp, Category.assoc]
  exact hs

/-- The empty-boundary probe for a local equivalence of pointwise Kan coefficients. -/
theorem exists_bounded_zeroTensor_preimage (a : Index A) (η : F ⟶ G)
    (hη : IsLocalEquivalence J η)
    (hF : ∀ T, (F.obj T).KanComplex) (hG : ∀ T, (G.obj T).KanComplex)
    (g : presheafTensor a.obj.left Δ[0] ⟶ G) :
    ∃ (j : BoundedSplitHypercover.Index J X) (r : decode A j ⟶ a)
      (f : presheafTensor (decode A j).obj.left Δ[0] ⟶ F),
      zeroTensorClass (f ≫ η) =
        zeroTensorClass (presheafTensorMapLeft r.hom.left Δ[0] ≫ g) :=
  exists_bounded_zeroTensor_preimage_of_strictPathTarget a η
    (strictLocalAcyclic_pathTarget J η hF hG hη) g

private theorem family_postcomp {L : SSet.{u}}
    (a : L ⟶ simplicialPresheafMappingSpace P F) (η : F ⟶ G) :
    family P G L (a ≫ simplicialPresheafMappingPostcomp P η) = family P F L a ≫ η := by
  rfl

private theorem edge_of_class_eq [(simplicialPresheafMappingSpace P G).KanComplex]
    {f g : presheafTensor P Δ[0] ⟶ G} (h : zeroTensorClass f = zeroTensorClass g) :
    Nonempty (SSet.Edge (X := simplicialPresheafMappingSpace P G) f g) := by
  let Y := simplicialPresheafMappingSpace P G
  have hπ : π₀.mk (X := Y) f = π₀.mk g :=
    (zeroCotensorClassesEquiv P G).injective ((class_vertex f).trans (h.trans (class_vertex g).symm))
  clear h
  let := homotopyCategory_isGroupoid_of_kanComplex (X := Y)
  have hIso : Nonempty (SSet.HomotopyCategory.mk (X := Y) f ≅ SSet.HomotopyCategory.mk g) := by
    rw [π₀.mk_eq_mk_iff] at hπ
    induction hπ with
    | rel a b h => exact h.map (fun e => asIso (SSet.HomotopyCategory.homMk e))
    | refl a => exact ⟨Iso.refl _⟩
    | symm a b _ h => exact h.map Iso.symm
    | trans a b c _ _ h₁ h₂ => exact ⟨h₁.some ≪≫ h₂.some⟩
  obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom hIso.some.hom
  exact ⟨e⟩

private theorem cylinder_of_class_eq [(simplicialPresheafMappingSpace P G).KanComplex]
    {f g : presheafTensor P Δ[0] ⟶ G} (h : zeroTensorClass f = zeroTensorClass g) :
    ∃ H : presheafTensor P Δ[1] ⟶ G,
      presheafTensorMapRight P (stdSimplex.δ (1 : Fin 2)) ≫ H = f ∧
      presheafTensorMapRight P (stdSimplex.δ (0 : Fin 2)) ≫ H = g := by
  obtain ⟨e⟩ := edge_of_class_eq h
  let b : (Δ[1] : SSet.{u}) ⟶ simplicialPresheafMappingSpace P G := SSet.yonedaEquiv.symm e.edge
  have end_eq (k : Fin 2) (m : presheafTensor P Δ[0] ⟶ G)
      (hm : stdSimplex.δ k ≫ b = SSet.yonedaEquiv.symm m) :
      presheafTensorMapRight P (stdSimplex.δ k) ≫ family P G Δ[1] b = m := by
    rw [← simplicialPresheafMappingHomEquiv_parameter, hm, family_point]
  exact ⟨family P G Δ[1] b, end_eq 1 f e.δ_one_yonedaEquiv_symm,
    end_eq 0 g e.δ_zero_yonedaEquiv_symm⟩

/-- A supplied cylinder lifts on a bounded split refinement with both original
endpoints, using strict local lifts for the actual mapping-path target. -/
theorem exists_bounded_zeroTensor_cylinder_of_strictPathTarget (a : Index A) (η : F ⟶ G)
    (hη : StrictLocalAcyclic J (pathTarget η))
    {f g : presheafTensor a.obj.left Δ[0] ⟶ F}
    (H : presheafTensor a.obj.left Δ[1] ⟶ G)
    (h₀ : presheafTensorMapRight a.obj.left (stdSimplex.δ (1 : Fin 2)) ≫ H = f ≫ η)
    (h₁ : presheafTensorMapRight a.obj.left (stdSimplex.δ (0 : Fin 2)) ≫ H = g ≫ η) :
    ∃ (j : BoundedSplitHypercover.Index J X) (r : decode A j ⟶ a)
      (E : presheafTensor (decode A j).obj.left Δ[1] ⟶ F),
      presheafTensorMapRight (decode A j).obj.left (stdSimplex.δ (1 : Fin 2)) ≫ E =
        presheafTensorMapLeft r.hom.left Δ[0] ≫ f ∧
      presheafTensorMapRight (decode A j).obj.left (stdSimplex.δ (0 : Fin 2)) ≫ E =
        presheafTensorMapLeft r.hom.left Δ[0] ≫ g := by
  let P := a.obj.left
  let i := (boundary.{u} 1).ι
  let pointMap {Z : Cᵒᵖ ⥤ SSet.{u}} (k : presheafTensor P Δ[0] ⟶ Z) :
      (Δ[0] : SSet.{u}) ⟶ simplicialPresheafMappingSpace P Z :=
    SSet.yonedaEquiv.symm k
  let b := (family P G Δ[1]).symm H
  let t := boundaryOneOfVertices (SSet.yonedaEquiv (pointMap f)) (SSet.yonedaEquiv (pointMap g))
  have face₀ : boundary.ι (1 : Fin 2) ≫ t = pointMap f := by
    rw [boundaryOneOfVertices_face]
    rfl
  have face₁ : boundary.ι (0 : Fin 2) ≫ t = pointMap g := by
    rw [boundaryOneOfVertices_face]
    rfl
  have end₀ : stdSimplex.δ (1 : Fin 2) ≫ b = pointMap (f ≫ η) := by
    apply (family P G Δ[0]).injective
    rw [simplicialPresheafMappingHomEquiv_parameter, Equiv.apply_symm_apply, family_point]
    exact h₀
  have end₁ : stdSimplex.δ (0 : Fin 2) ≫ b = pointMap (g ≫ η) := by
    apply (family P G Δ[0]).injective
    rw [simplicialPresheafMappingHomEquiv_parameter, Equiv.apply_symm_apply, family_point]
    exact h₁
  have post (k : presheafTensor P Δ[0] ⟶ F) :
      pointMap k ≫ simplicialPresheafMappingPostcomp P η = pointMap (k ≫ η) := by
    apply (family P G Δ[0]).injective
    rw [family_postcomp, family_point, family_point]
  have square : family P F (∂Δ[1]) t ≫ η = presheafTensorMapRight P i ≫ family P G Δ[1] b := by
    rw [← family_postcomp, ← simplicialPresheafMappingHomEquiv_parameter]
    apply congrArg (family P G (∂Δ[1]))
    apply boundary.hom_ext
    intro k
    rw [← Category.assoc, ← Category.assoc, boundary.ι_ι]
    fin_cases k
    · change (boundary.ι (0 : Fin 2) ≫ t) ≫ _ = stdSimplex.δ (0 : Fin 2) ≫ b
      rw [face₁, end₁, post]
    · change (boundary.ι (1 : Fin 2) ≫ t) ≫ _ = stdSimplex.δ (1 : Fin 2) ≫ b
      rw [face₀, end₀, post]
  obtain ⟨W, q, r, E, _, hq, hr, hE, _, _, _⟩ :=
    exists_split_refinement_relativeLift_of_strictPathTarget J a.obj.hom
      (A.isHypercover _ a.property).1 η hη i (family P F (∂Δ[1]) t) H
      (by simpa only [b, Equiv.apply_symm_apply] using square)
  let T := (diagramTensorBifunctor Cᵒᵖ).obj W
  have hEnd (k : Fin 2) (m : presheafTensor P Δ[0] ⟶ F)
      (hm : boundary.ι k ≫ t = pointMap m) :
      presheafTensorMapRight W (stdSimplex.δ k) ≫ E = presheafTensorMapLeft r Δ[0] ≫ m := by
    have hδ : boundary.ι k ≫ i = stdSimplex.δ k := boundary.ι_ι k
    change T.map (stdSimplex.δ k) ≫ E = _
    rw [← hδ, T.map_comp, Category.assoc, hE, ← Category.assoc]
    change (T.map (boundary.ι k) ≫ ((diagramTensorBifunctor Cᵒᵖ).map r).app (∂Δ[1])) ≫ _ = _
    have hn := ((diagramTensorBifunctor Cᵒᵖ).map r).naturality (boundary.ι k)
    rw [hn, Category.assoc]
    change presheafTensorMapLeft r Δ[0] ≫
      (presheafTensorMapRight P (boundary.ι k) ≫ family P F (∂Δ[1]) t) = _
    rw [← simplicialPresheafMappingHomEquiv_parameter, hm, family_point]
  let w := ofAugmentation A q (A.ofSplit _ hq)
  let r' : w ⟶ a := ObjectProperty.homMk (Over.homMk r hr)
  obtain ⟨j, ⟨s⟩⟩ := exists_bounded_refinement w
  let V := (decode A j).obj.left
  let t' : V ⟶ W := s.hom.left
  let D := (diagramTensorBifunctor Cᵒᵖ).flip.obj (Δ[0] : SSet.{u})
  have end_restrict (k : Fin 2) (m : presheafTensor P Δ[0] ⟶ F)
      (hm : boundary.ι k ≫ t = pointMap m) :
      presheafTensorMapRight V (stdSimplex.δ k) ≫
        (presheafTensorMapLeft t' Δ[1] ≫ E) = D.map (t' ≫ r) ≫ m := by
    rw [← Category.assoc]
    rw [((diagramTensorBifunctor Cᵒᵖ).map t').naturality (stdSimplex.δ k)]
    rw [Category.assoc, hEnd k m hm, D.map_comp, Category.assoc]
    rfl
  exact ⟨j, s ≫ r', presheafTensorMapLeft s.hom.left Δ[1] ≫ E,
    end_restrict 1 f face₀, end_restrict 0 g face₁⟩

/-- Equality of target classes yields an interval-boundary problem via the Kan
mapping space, and the lifted cylinder equalizes the original classes. -/
theorem exists_bounded_zeroTensor_equalizer (a : Index A) (η : F ⟶ G)
    (hη : IsLocalEquivalence J η)
    (hF : ∀ T, (F.obj T).KanComplex) (hG : ∀ T, (G.obj T).KanComplex)
    [(simplicialPresheafMappingSpace a.obj.left G).KanComplex]
    {f g : presheafTensor a.obj.left Δ[0] ⟶ F}
    (h : zeroTensorClass (f ≫ η) = zeroTensorClass (g ≫ η)) :
    ∃ (j : BoundedSplitHypercover.Index J X) (r : decode A j ⟶ a),
      restrict r.hom.left F (zeroTensorClass f) = restrict r.hom.left F (zeroTensorClass g) := by
  obtain ⟨H, hstart, hend⟩ := cylinder_of_class_eq h
  obtain ⟨j, r, E, h₀, h₁⟩ := exists_bounded_zeroTensor_cylinder_of_strictPathTarget a η
    (strictLocalAcyclic_pathTarget J η hF hG hη) H hstart hend
  exact ⟨j, r, by simpa only [restrict_zeroTensorClass] using class_eq_of_cylinder E h₀ h₁⟩

variable (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : let := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : let := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (dM : let := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u}))
    (fibrations (Cᵒᵖ ⥤ SSet.{u})))

include hMcof hMw in
/-- Mapping into the chosen model-fibrant replacement is Kan at the original
hypercover stage. Its cofibrancy follows from the injective cofibration class. -/
theorem coefficientReplacement_mappingKan (a : Index A) (F : Cᵒᵖ ⥤ SSet.{u}) :
    (simplicialPresheafMappingSpace a.obj.left (coefficientReplacement M dM F)).KanComplex := by
  let := M
  let : IsCofibrant a.obj.left := isCofibrant_of_injectiveCofibrations Cᵒᵖ hMcof _
  let := coefficientReplacement_fibrant M dM F
  exact (diagramSimplicialTensorCotensor Cᵒᵖ).mappingKanComplex
    (isModelCompatible_local J M hMcof hMw) a.obj.left (coefficientReplacement M dM F)

include hMcof hMw in
/-- Equality of classes after the chosen replacement yields an actual cylinder
there on the original stage, with the two postcomposed maps in the prescribed order. -/
theorem coefficientReplacement_cylinder_of_class_eq (a : Index A)
    {f g : presheafTensor a.obj.left Δ[0] ⟶ F}
    (h : zeroTensorClass (f ≫ coefficientUnit M dM F) =
      zeroTensorClass (g ≫ coefficientUnit M dM F)) :
    ∃ H : presheafTensor a.obj.left Δ[1] ⟶ coefficientReplacement M dM F,
      presheafTensorMapRight a.obj.left (stdSimplex.δ (1 : Fin 2)) ≫ H =
        f ≫ coefficientUnit M dM F ∧
      presheafTensorMapRight a.obj.left (stdSimplex.δ (0 : Fin 2)) ≫ H =
        g ≫ coefficientUnit M dM F := by
  let := coefficientReplacement_mappingKan M hMcof hMw dM a F
  exact cylinder_of_class_eq h

private theorem localHornLifts_of_pointwiseKan (hF : ∀ T, (F.obj T).KanComplex) :
    LocalHornLifts J (terminal.from F) := by
  intro n k
  rw [locallyLift_iff_exists]
  intro T a _ _
  refine ⟨⊤, J.top_mem T, ?_⟩
  intro V g _
  let := hF (op V)
  obtain ⟨l, hl⟩ := SSet.KanComplex.hornFilling (i := k) (a ≫ F.map g.op)
  let hterm := IsTerminal.isTerminalObj ((evaluation Cᵒᵖ SSet.{u}).obj (op V)) _
    (terminalIsTerminal (C := Cᵒᵖ ⥤ SSet.{u}))
  exact ⟨l, hl.symm, hterm.hom_ext _ _⟩

variable (F : Cᵒᵖ ⥤ SSet.{u}) (hF : LocalHornLifts J (terminal.from F))

include hMcof hMw hF in
private theorem coefficientUnit_strictPathTarget :
    StrictLocalAcyclic J (pathTarget (coefficientUnit M dM F)) :=
  strictLocalAcyclic_pathTarget_of_locallyFibrant J (coefficientUnit M dM F) hF
    (localHornLifts_of_pointwiseKan
      (replacement_pointwiseKan M hMcof hMw (coefficientReplacement_fibrant M dM F)))
    (coefficientUnit_isLocalEquivalence M dM hMw F)

include hF in
/-- Every localized morphism has a preimage on the original zero tensor of a
bounded split hypercover. -/
theorem coefficientZeroComparison_surjective (A : ObjectClass J X) :
    Function.Surjective (coefficientZeroComparison M hMcof hMw dM F A) := by
  intro y
  let Y := representableSSet X
  let R := coefficientReplacement M dM F
  let E := coefficientTargetChart M hMcof hMw dM F Y
  obtain ⟨g, hg⟩ := zeroTensorClass_surjective Y R (E.symm y)
  obtain ⟨k, _, _⟩ := BoundedSplitHypercover.exists_representative_refinement J X
    (𝟙 Y) StrictLocalAcyclic.id
  let a := decode A k
  obtain ⟨j, r, f, hf⟩ := exists_bounded_zeroTensor_preimage_of_strictPathTarget a
    (coefficientUnit M dM F) (coefficientUnit_strictPathTarget M hMcof hMw dM F hF)
    (presheafTensorMapLeft a.obj.hom Δ[0] ≫ g)
  let w := decode A j
  refine ⟨colimit.ι (zeroDiagram A F) (op (of.{u} w)) (zeroTensorClass f), ?_⟩
  apply E.symm.injective
  apply (restrict_bijective M hMcof hMw (A.isHypercover _ w.property)
    (coefficientReplacement_fibrant M dM F)).1
  rw [coefficientZeroComparison_readback M hMcof hMw dM F w f]
  change zeroTensorClass (f ≫ coefficientUnit M dM F) = restrict w.obj.hom R (E.symm y)
  rw [← hg, restrict_zeroTensorClass, hf]
  apply congrArg zeroTensorClass
  let D := (diagramTensorBifunctor Cᵒᵖ).flip.obj (Δ[0] : SSet.{u})
  change D.map r.hom.left ≫ D.map a.obj.hom ≫ g = D.map w.obj.hom ≫ g
  rw [← Category.assoc, ← D.map_comp, Over.w r.hom]

private theorem colimit_refine (F : Cᵒᵖ ⥤ SSet.{u}) {a b : Index A} (r : b ⟶ a)
    (f : presheafTensor a.obj.left Δ[0] ⟶ F) :
    colimit.ι (zeroDiagram A F) (op (of.{u} b))
      (zeroTensorClass (presheafTensorMapLeft r.hom.left Δ[0] ≫ f)) =
    colimit.ι (zeroDiagram A F) (op (of.{u} a)) (zeroTensorClass f) := by
  rw [← restrict_zeroTensorClass, ← zeroDiagram_map_refinement]
  exact ConcreteCategory.congr_hom (colimit.w (zeroDiagram A F) (componentRefinement r).op) _

include hF in
/-- Equality in the original localized Hom is detected by the two-endpoint probe
after a common bounded split refinement of the original stages. -/
theorem coefficientZeroComparison_injective (A : ObjectClass J X) :
    Function.Injective (coefficientZeroComparison M hMcof hMw dM F A) := by
  let R := coefficientReplacement M dM F
  let η := coefficientUnit M dM F
  let D := zeroDiagram A F
  let cmp := coefficientZeroComparison M hMcof hMw dM F A
  intro x y hxy
  obtain ⟨i, xi, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit D) x
  obtain ⟨j, yj, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit D) y
  let a : Index A := i.unop
  let b : Index A := j.unop
  obtain ⟨f, rfl⟩ := zeroTensorClass_surjective a.obj.left F xi
  obtain ⟨g, rfl⟩ := zeroTensorClass_surjective b.obj.left F yj
  obtain ⟨k, r₀, r₁, h₀, h₁⟩ :=
    BoundedSplitHypercover.exists_joint_representative_refinement J X a.obj.hom b.obj.hom
      (A.isHypercover _ a.property).1 (A.isHypercover _ b.property).1
  let w := decode A k
  let u₀ : w ⟶ a := ObjectProperty.homMk (Over.homMk r₀ h₀)
  let u₁ : w ⟶ b := ObjectProperty.homMk (Over.homMk r₁ h₁)
  let f' := presheafTensorMapLeft u₀.hom.left Δ[0] ≫ f
  let g' := presheafTensorMapLeft u₁.hom.left Δ[0] ≫ g
  have hf := colimit_refine F u₀ f
  have hg := colimit_refine F u₁ g
  have hw : cmp (colimit.ι D (op (of.{u} w)) (zeroTensorClass f')) =
      cmp (colimit.ι D (op (of.{u} w)) (zeroTensorClass g')) :=
    (congrArg cmp hf).trans (hxy.trans (congrArg cmp hg).symm)
  let E := coefficientTargetChart M hMcof hMw dM F (representableSSet X)
  have hfg := congrArg (restrict w.obj.hom R ∘ E.symm) hw
  change restrict w.obj.hom R (E.symm (cmp (colimit.ι D (op (of.{u} w)) (zeroTensorClass f')))) =
    restrict w.obj.hom R (E.symm (cmp (colimit.ι D (op (of.{u} w)) (zeroTensorClass g')))) at hfg
  rw [coefficientZeroComparison_readback M hMcof hMw dM F w f',
    coefficientZeroComparison_readback M hMcof hMw dM F w g'] at hfg
  obtain ⟨H, hstart, hend⟩ := coefficientReplacement_cylinder_of_class_eq M hMcof hMw dM w hfg
  obtain ⟨l, s, E', e₀, e₁⟩ := exists_bounded_zeroTensor_cylinder_of_strictPathTarget w η
    (coefficientUnit_strictPathTarget M hMcof hMw dM F hF) H hstart hend
  have hcol := congrArg (colimit.ι (zeroDiagram A F) (op (of.{u} (decode A l))))
    (class_eq_of_cylinder E' e₀ e₁)
  rw [colimit_refine F s f', colimit_refine F s g'] at hcol
  exact hf.symm.trans (hcol.trans hg)

include hF in
/-- DHI Theorem 8.6(b) at the point for a locally fibrant coefficient. The colimit
uses the original zero tensors and the local Hom uses the chosen replacement chart. -/
theorem coefficientZeroComparison_bijective (A : ObjectClass J X) :
    Function.Bijective (coefficientZeroComparison M hMcof hMw dM F A) :=
  ⟨coefficientZeroComparison_injective M hMcof hMw dM F hF A,
    coefficientZeroComparison_surjective M hMcof hMw dM F hF A⟩

variable (K : SSet.{u}) [K.KanComplex]

/-- Every localized morphism has a preimage for the original constant Kan coefficient. -/
theorem originalZeroComparison_surjective (A : ObjectClass J X) :
    Function.Surjective (originalZeroComparison M hMcof hMw dM K A) :=
  coefficientZeroComparison_surjective M hMcof hMw dM (originalCoefficient K)
    (localHornLifts_of_pointwiseKan (fun _ => ‹K.KanComplex›)) A

/-- The comparison for the original constant Kan coefficient is injective. -/
theorem originalZeroComparison_injective (A : ObjectClass J X) :
    Function.Injective (originalZeroComparison M hMcof hMw dM K A) :=
  coefficientZeroComparison_injective M hMcof hMw dM (originalCoefficient K)
    (localHornLifts_of_pointwiseKan (fun _ => ‹K.KanComplex›)) A

/-- The existing DHI zero-tensor comparison is bijective for a Kan coefficient. -/
theorem originalZeroComparison_bijective (A : ObjectClass J X) :
    Function.Bijective (originalZeroComparison M hMcof hMw dM K A) :=
  ⟨originalZeroComparison_injective M hMcof hMw dM K A,
    originalZeroComparison_surjective M hMcof hMw dM K A⟩

/-- The equivalence whose forward map is the original unpointed comparison. -/
def originalZeroComparisonEquiv (A : ObjectClass J X) :
    OriginalZeroSource A K ≃ OriginalZeroTarget M K (representableSSet X) :=
  Equiv.ofBijective _ (originalZeroComparison_bijective M hMcof hMw dM K A)

/-- Along the actual stage augmentation, the equivalence recovers the strict
tensor map postcomposed with the original replacement unit. -/
theorem originalZeroComparisonEquiv_readback (a : Index A)
    (f : presheafTensor a.obj.left Δ[0] ⟶ originalCoefficient K) :
    restrict a.obj.hom (originalReplacement M dM K)
      ((targetChart M hMcof hMw dM K (representableSSet X)).symm
        (originalZeroComparisonEquiv M hMcof hMw dM K A
          (colimit.ι (zeroDiagram A (originalCoefficient K)) (op (of.{u} a)) (zeroTensorClass f)))) =
      zeroTensorClass (f ≫ originalUnit M dM K) :=
  originalZeroComparison_readback M hMcof hMw dM K a f

end

end HigherToposTheory.HypercoverZeroTensor
